"""Siege queue watcher: a small password-protected website (no Discord).

Shows your tracked players' Rainbow Six Siege status, a SAFE / NOT SAFE TO QUEUE banner, and
plays a sound / shows a notification when someone starts queuing. It asks Ubisoft for updates
ONLY while at least one page is open (and one request covers every player).

It uses the same unofficial Ubisoft route as the Discord bot, with the owner's OWN login ticket
copied from their own browser. UNTESTED against the real service when this was written.

Railway variables:
  WEB_PASSWORD         the password for the page (required)
  SECRET_KEY           a long random text, so logins survive restarts (recommended)
  UBI_AUTHORIZATION    a first ticket, Ubi_v1 t=...  (optional; you can paste one on the page)
  UBI_REMEMBER_TICKET  remember-me ticket for automatic renewal (optional, untested)
  DATA_DIR             a Railway volume path such as /data (so players and tickets are kept)
  POLL_SECONDS         seconds between Ubisoft checks while a page is open (default 10, min 5)
  UBI_PLATFORM_APP_ID  optional extra header some routes need
"""

import base64
import hmac
import json
import os
import re
import secrets
import threading
import time
import uuid
from datetime import datetime

import requests
from flask import Flask, jsonify, redirect, render_template_string, request, session
from werkzeug.middleware.proxy_fix import ProxyFix

import siege_presence as sp

HERE = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or HERE
PLAYERS_FILE = os.path.join(DATA_DIR, "players.json")
TICKET_FILE = os.path.join(DATA_DIR, "ticket.txt")
REMEMBER_FILE = os.path.join(DATA_DIR, "remember.txt")
try:
    POLL_SECONDS = max(5.0, float(os.environ.get("POLL_SECONDS", "10")))
except ValueError:
    POLL_SECONDS = 10.0
VIEWER_TIMEOUT = 45          # seconds: Ubisoft is asked only if a page was open this recently
BATCH = 10                   # players per Ubisoft request
MAX_PLAYERS = 40
RENEW_EVERY = 5400           # seconds (90 minutes)
MAIN_APP_ID = sp.SIEGE_PC_APP_ID
NAME_LOOKUP_URL = "https://public-ubiservices.ubi.com/v3/profiles"


def now():
    return time.time()


def stamp():
    return datetime.now().strftime("%H:%M:%S")


# ---------- classifying the status text (the same rules as the Discord bot) ----------
def classify(status):
    low = (status or "").lower()
    if not low or low.startswith("waiting"):
        return "wait"
    if low.startswith("unknown"):
        return "unknown"
    if any(w in low for w in ("queu", "looking for", "searching", "matchmaking",
                              "finding", "find match", "in search")):
        return "queue"
    if low.startswith("in lobby") or "menu" in low:
        return "lobby"
    return "match"


LABELS = {"match": "In match", "queue": "Queuing", "lobby": "In lobby",
          "unknown": "Offline / unknown", "wait": "Waiting for first check"}


# ---------- tickets ----------
def normalize_ticket(raw):
    text = "".join(str(raw).split()).strip("\"'")
    if text.lower().startswith("ubi_v1t="):
        text = "Ubi_v1 t=" + text[8:]
    elif text.startswith("t="):
        text = "Ubi_v1 " + text
    if not text.startswith("Ubi_v1 t="):
        return "", "That does not look like a ticket. It should start with Ubi_v1 t="
    info = sp.ticket_info(text)
    if not info.get("sid") or not info.get("aid"):
        return "", "I could not read a session out of that. Copy the WHOLE Authorization value."
    return text, ""


def read_file(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return f.read().strip()
    except OSError:
        return ""


def write_file(path, text):
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        temp = path + ".new"
        with open(temp, "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(temp, path)
        return True
    except OSError:
        return False


class RenewProblem(Exception):
    def __init__(self, message, blocked=False):
        super().__init__(message)
        self.message, self.blocked = message, blocked


def renew(remember, app_id):
    """UNTESTED remember-me renewal. The docs say a rememberMeTicket is used "the same way you
    would a normal ticket exchange", so the first try is "Ubi_v1 t=<remember>"; only if Ubisoft
    answers 401 is "rm_v1 t=" tried, once. Both refused = the ticket is dead: renewal stops until
    you give a new one (blocked=True). A 403 web page from Ubisoft's filter also stops it for
    good. Returns (ticket, new remember ticket)."""
    last = 0
    for scheme in ("Ubi_v1 t=", "rm_v1 t="):
        headers = {"Authorization": scheme + remember, "Ubi-AppId": app_id,
                   "Ubi-RequestedPlatformType": "uplay", "Ubi-LocaleCode": "en-US",
                   "User-Agent": "Mozilla/5.0", "Content-Type": "application/json"}
        try:
            r = requests.post(sp.SESSIONS_URL, json={"rememberMe": True}, headers=headers, timeout=20)
        except requests.RequestException:
            raise RenewProblem("Could not reach Ubisoft to renew the ticket.")
        if r.status_code == 403 and "json" not in r.headers.get("Content-Type", "").lower():
            raise RenewProblem("Ubisoft's filter blocked the renewal. Automatic renewal is off.", True)
        last = r.status_code
        if r.status_code == 401:
            continue
        if r.status_code != 200:
            raise RenewProblem("Ubisoft refused the renewal (HTTP " + str(r.status_code) + ").")
        try:
            data = r.json()
        except ValueError:
            raise RenewProblem("Ubisoft's renewal answer could not be read.")
        if not isinstance(data, dict) or not data.get("ticket"):
            raise RenewProblem("Ubisoft's renewal answer had no ticket.")
        return "Ubi_v1 t=" + str(data["ticket"]), str(data.get("rememberMeTicket") or remember)
    raise RenewProblem("Ubisoft rejected the remember-me ticket in both formats (HTTP " + str(last)
                       + "). It is probably expired or already replaced, so renewal is off until "
                       "you give it a new one.", True)


# ---------- the shared state ----------
class State:
    def __init__(self):
        self.lock = threading.RLock()
        self.players = []            # [{"pid", "name"}]
        self.me = ""                 # pid of "me" (not counted as someone else queuing)
        self.status = {}             # pid -> {"text", "since", "checked"}
        self.ticket = ""
        self.ticket_since = now()
        self.remember = ""
        self.renew_off = False
        self.problem = ""            # why polling is paused ("" = fine)
        self.pause_until = 0.0
        self.last_viewer = 0.0
        self.last_poll = 0.0
        self.last_ok = 0.0
        self.fail_streak = 0
        self.busy_reason = ""
        self.load()

    def load(self):
        try:
            with open(PLAYERS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            self.players = [{"pid": str(uuid.UUID(p["pid"])), "name": str(p["name"])[:40]}
                            for p in data.get("players", [])][:MAX_PLAYERS]
            self.me = str(data.get("me") or "")
        except (OSError, ValueError, KeyError, TypeError):
            pass
        ticket, problem = normalize_ticket(read_file(TICKET_FILE) or os.environ.get("UBI_AUTHORIZATION", ""))
        self.ticket = "" if problem else ticket
        self.remember = read_file(REMEMBER_FILE) or os.environ.get("UBI_REMEMBER_TICKET", "").strip()

    def save(self):
        write_file(PLAYERS_FILE, json.dumps({"players": self.players, "me": self.me}))

    def can_renew(self):
        return bool(self.remember) and not self.renew_off

    def set_ticket(self, ticket):
        self.ticket, self.ticket_since = ticket, now()
        self.problem, self.pause_until, self.fail_streak = "", 0.0, 0
        write_file(TICKET_FILE, ticket)

    def try_renew(self):
        """One renewal attempt. Returns True if there is a fresh ticket."""
        if not self.can_renew():
            return False
        app_id = str(sp.ticket_info(self.ticket).get("aid") or "") or MAIN_APP_ID
        try:
            ticket, remember = renew(self.remember, app_id)
        except RenewProblem as e:
            print(stamp() + "  Renewal failed: " + e.message)
            if e.blocked:
                self.renew_off = True
            return False
        _, problem = normalize_ticket(ticket)
        if problem:
            return False
        self.set_ticket(ticket)
        if remember and remember != self.remember:
            self.remember = remember
            write_file(REMEMBER_FILE, remember)
        print(stamp() + "  Renewed the ticket.")
        return True


S = State()


# ---------- asking Ubisoft (a background thread; only while a page is open) ----------
class Busy(Exception):
    """Ubisoft did not give a usable answer. .reason says why, in plain words."""

    def __init__(self, reason, wait=None):
        super().__init__(reason)
        self.reason, self.wait = reason, wait


class Blocked(Exception):
    pass


def ubi_query(ids, auth, sid, aid):
    """The presence request (same route and query as the Discord bot), but it reports WHY it
    failed instead of just "busy". Returns the parsed JSON reply."""
    headers = {"Authorization": auth, "Ubi-SessionId": sid, "Ubi-AppId": aid,
               "Ubi-RequestedPlatformType": "uplay", "Ubi-LocaleCode": "en-US",
               "User-Agent": "Mozilla/5.0", "Content-Type": "application/json"}
    extra = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
    if extra:
        headers["x-platform-appid"] = extra
    body = {"query": sp.GUESSED_QUERY, "operationName": "GetUserProfilesWithOnlyCurrentGames",
            "variables": {"userIds": ids}}
    try:
        r = requests.post(sp.URL, json=body, headers={k: v for k, v in headers.items() if v},
                          timeout=20)
    except requests.exceptions.Timeout:
        raise Busy("Ubisoft took too long to answer (timeout)")
    except requests.RequestException as e:
        raise Busy("could not connect to Ubisoft (" + type(e).__name__ + ")")
    kind = str(r.headers.get("Content-Type", "unknown")).split(";")[0][:40]
    print(stamp() + "  Ubisoft answered HTTP " + str(r.status_code) + " (" + kind + ").")
    if r.status_code in (401, 403):
        if "json" not in kind.lower():
            raise Blocked("Ubisoft's filter answered HTTP " + str(r.status_code) + " with a web page, "
                          "not data. Trying again will not help; paste a fresh ticket.")
        raise sp.AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise Busy("Ubisoft is limiting requests (HTTP 429)", wait)
    if r.status_code >= 500:
        raise Busy("Ubisoft had an error (HTTP " + str(r.status_code) + ")")
    if r.status_code not in (200, 400):
        raise Busy("Ubisoft answered an unexpected HTTP " + str(r.status_code) + sp.reply_hint(r))
    try:
        return r.json()
    except ValueError:
        raise Busy("Ubisoft's answer (HTTP " + str(r.status_code) + ", " + kind + ") was not data")


def poll_once():
    with S.lock:
        ids = [p["pid"] for p in S.players]
        ticket = S.ticket
    info = sp.ticket_info(ticket)
    auth, sid, aid = ticket, str(info.get("sid") or ""), str(info.get("aid") or "")
    users = []
    for i in range(0, len(ids), BATCH):
        payload = ubi_query(ids[i:i + BATCH], auth, sid, aid)
        error = sp.graphql_error(payload)
        if error:
            raise RuntimeError("Ubisoft said: " + error)
        users.extend((sp.first_operation(payload).get("data") or {}).get("users") or [])
        if i + BATCH < len(ids):
            time.sleep(1)
    combined = {"data": {"users": users}}
    t = now()
    with S.lock:
        for pid in ids:
            text = sp.pick_status(combined, pid, sp.SIEGE_SPACE_IDS)
            old = S.status.get(pid)
            if old is None or old["text"] != text:
                S.status[pid] = {"text": text, "since": t, "checked": t}
            else:
                old["checked"] = t
        S.last_ok, S.fail_streak, S.busy_reason = t, 0, ""


def poll_loop():
    while True:
        time.sleep(1)
        try:
            with S.lock:
                watching = now() - S.last_viewer < VIEWER_TIMEOUT
                due = now() - S.last_poll >= POLL_SECONDS and now() >= S.pause_until
                ready = bool(S.players) and bool(S.ticket) and not S.problem
                renew_due = (S.can_renew() and S.ticket and now() - S.ticket_since > RENEW_EVERY)
            if not (watching and due and ready):
                continue
            if renew_due:
                with S.lock:
                    S.ticket_since = now()      # one try per interval, pass or fail
                    S.try_renew()
            with S.lock:
                S.last_poll = now()
            try:
                poll_once()
            except sp.AuthError:
                with S.lock:
                    if not S.try_renew():
                        S.problem = ("Ubisoft refused the ticket (401/403). It has probably "
                                     "expired: paste a fresh one below.")
            except Busy as e:
                with S.lock:
                    S.fail_streak += 1
                    wait = e.wait or min(300, 15 * 2 ** min(S.fail_streak, 5))
                    S.pause_until = now() + wait
                    S.busy_reason = e.reason
                print(stamp() + "  Not usable: " + e.reason + ". Pausing " + str(int(wait)) + "s.")
            except Blocked as e:
                with S.lock:
                    S.problem = str(e)
                print(stamp() + "  " + S.problem)
            except Exception as e:
                with S.lock:
                    S.fail_streak += 1
                    S.pause_until = now() + min(300, 15 * 2 ** min(S.fail_streak, 5))
                print(stamp() + "  Poll failed: " + type(e).__name__ + ": " + str(e)[:200])
        except Exception as e:                    # never let the thread die
            print(stamp() + "  Poll loop error: " + type(e).__name__)
            time.sleep(5)


# ---------- the website ----------
app = Flask(__name__)
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1)
PASSWORD = os.environ.get("WEB_PASSWORD", "")
app.secret_key = os.environ.get("SECRET_KEY") or (
    "derived-" + base64.b64encode(PASSWORD.encode()).decode() if PASSWORD else secrets.token_hex(32))
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Strict",
                  SESSION_COOKIE_SECURE=not os.environ.get("WEB_INSECURE_COOKIES"),
                  PERMANENT_SESSION_LIFETIME=60 * 60 * 24 * 30)
FAILS = {}      # ip -> [times of wrong passwords]


def logged_in():
    return bool(PASSWORD) and session.get("ok") is True


def csrf_ok():
    token = request.headers.get("X-CSRF", "")
    return bool(token) and hmac.compare_digest(token, session.get("csrf", ""))


@app.after_request
def headers(resp):
    resp.headers["Cache-Control"] = "no-store"
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "DENY"
    resp.headers["Referrer-Policy"] = "no-referrer"
    return resp


LOGIN_HTML = """<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Queue Watcher</title>
<style>:root{color-scheme:dark}body{margin:0;min-height:100vh;display:grid;place-items:center;
background:#0b0b0e;color:#f3ecec;font:16px system-ui,sans-serif}form{width:min(340px,86vw);
display:grid;gap:12px}h1{font-size:22px;margin:0 0 6px}input,button{font:inherit;padding:12px;
border-radius:10px;border:1px solid #3a2a2e;background:#17151a;color:inherit}
button{background:#3b82f6;border:0;font-weight:600;cursor:pointer}.e{color:#ff6b6b;min-height:1.2em}
</style></head><body><form method="post"><h1>Queue Watcher</h1>
<input type="password" name="password" placeholder="Password" autofocus required>
<button>Log in</button><div class="e">{{ error }}</div></form></body></html>"""


@app.route("/login", methods=["GET", "POST"])
def login():
    if not PASSWORD:
        return "Set WEB_PASSWORD in the Railway variables first.", 503
    error = ""
    if request.method == "POST":
        ip = request.remote_addr or "?"
        recent = [t for t in FAILS.get(ip, []) if now() - t < 600]
        if len(recent) >= 8:
            error = "Too many wrong tries. Wait 10 minutes."
        elif hmac.compare_digest(request.form.get("password", "").encode(), PASSWORD.encode()):
            session.clear()
            session.permanent = True
            session["ok"], session["csrf"] = True, secrets.token_urlsafe(24)
            return redirect("/")
        else:
            recent.append(now())
            error = "Wrong password."
        FAILS[ip] = recent
    return render_template_string(LOGIN_HTML, error=error)


@app.route("/logout")
def logout():
    session.clear()
    return redirect("/login")


def api_guard():
    """Returns an error response, or None if the request may go on."""
    if not logged_in():
        return jsonify(error="Please log in again."), 401
    if request.method == "POST" and not csrf_ok():
        return jsonify(error="Bad request token. Reload the page."), 403
    return None


@app.route("/api/status")
def api_status():
    bad = api_guard()
    if bad:
        return bad
    with S.lock:
        S.last_viewer = now()
        rows, queuing, me_queuing = [], [], False
        for p in S.players:
            st = S.status.get(p["pid"]) or {"text": None, "since": now(), "checked": None}
            kind = classify(st["text"])
            is_me = p["pid"] == S.me
            if kind == "queue":
                if is_me:
                    me_queuing = True
                else:
                    queuing.append(p["name"])
            rows.append({"pid": p["pid"], "name": p["name"], "me": is_me, "kind": kind,
                         "label": LABELS[kind],
                         "text": (st["text"] or "") if kind not in ("unknown", "wait") else "",
                         "for": int(now() - st["since"]) if st["checked"] else 0})
        return jsonify(
            players=rows, queuing=queuing, me_queuing=me_queuing, problem=S.problem,
            has_ticket=bool(S.ticket), ticket_minutes=int((now() - S.ticket_since) / 60),
            auto_renew=S.can_renew(), poll=POLL_SECONDS,
            age=int(now() - S.last_ok) if S.last_ok else None,
            paused=int(max(0, S.pause_until - now())), busy_reason=S.busy_reason)


@app.route("/api/add", methods=["POST"])
def api_add():
    bad = api_guard()
    if bad:
        return bad
    data = request.get_json(silent=True) or {}
    text = str(data.get("player", "")).strip()
    custom = str(data.get("name", "")).strip()[:40]
    if not text:
        return jsonify(error="Type a username or a profile ID."), 400
    found_name = ""
    try:
        pid = str(uuid.UUID(text))
    except ValueError:
        pid = ""
        if not re.fullmatch(r"[A-Za-z0-9._-]{3,15}", text):
            return jsonify(error="That is not a valid username or profile ID."), 400
        with S.lock:
            ticket = S.ticket
        if not ticket:
            return jsonify(error="Paste a ticket first, or use the profile ID."), 400
        info = sp.ticket_info(ticket)
        headers = {"Authorization": ticket, "Ubi-SessionId": str(info.get("sid") or ""),
                   "Ubi-AppId": str(info.get("aid") or ""), "Ubi-RequestedPlatformType": "uplay",
                   "Ubi-LocaleCode": "en-US", "User-Agent": "Mozilla/5.0"}
        extra = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
        if extra:
            headers["x-platform-appid"] = extra
        try:
            r = requests.get(NAME_LOOKUP_URL, params={"nameOnPlatform": text, "platformType": "uplay"},
                             headers={k: v for k, v in headers.items() if v}, timeout=15)
            profiles = (r.json() or {}).get("profiles") if r.status_code == 200 else None
        except (requests.RequestException, ValueError):
            profiles = None
        for item in profiles or []:
            if isinstance(item, dict) and str(item.get("nameOnPlatform", "")).lower() == text.lower():
                try:
                    pid = str(uuid.UUID(str(item.get("profileId") or item.get("userId"))))
                    found_name = str(item.get("nameOnPlatform") or text)
                except ValueError:
                    pass
                break
        if not pid:
            return jsonify(error="I could not find that username (the name lookup is untested). "
                                 "Use the profile ID instead."), 404
    with S.lock:
        if any(p["pid"] == pid for p in S.players):
            return jsonify(error="That player is already on the list."), 409
        if len(S.players) >= MAX_PLAYERS:
            return jsonify(error="The list is full (" + str(MAX_PLAYERS) + ")."), 400
        S.players.append({"pid": pid, "name": (custom or found_name or text)[:40]})
        S.last_poll = 0.0                      # check right away
        S.save()
    return jsonify(ok=True)


@app.route("/api/remove", methods=["POST"])
def api_remove():
    bad = api_guard()
    if bad:
        return bad
    pid = str((request.get_json(silent=True) or {}).get("pid", ""))
    with S.lock:
        S.players = [p for p in S.players if p["pid"] != pid]
        S.status.pop(pid, None)
        if S.me == pid:
            S.me = ""
        S.save()
    return jsonify(ok=True)


@app.route("/api/me", methods=["POST"])
def api_me():
    bad = api_guard()
    if bad:
        return bad
    pid = str((request.get_json(silent=True) or {}).get("pid", ""))
    with S.lock:
        S.me = pid if any(p["pid"] == pid for p in S.players) else ""
        S.save()
    return jsonify(ok=True)


@app.route("/api/ticket", methods=["POST"])
def api_ticket():
    bad = api_guard()
    if bad:
        return bad
    ticket, problem = normalize_ticket((request.get_json(silent=True) or {}).get("ticket", ""))
    if problem:
        return jsonify(error=problem), 400
    with S.lock:
        S.set_ticket(ticket)
        S.last_poll = 0.0
    return jsonify(ok=True)


@app.route("/")
def index():
    if not logged_in():
        return redirect("/login")
    return render_template_string(PAGE_HTML, csrf=session.get("csrf", ""))


# the page is defined in a separate file so this one stays readable
with open(os.path.join(HERE, "page.html"), "r", encoding="utf-8") as _f:
    PAGE_HTML = _f.read()

threading.Thread(target=poll_loop, daemon=True).start()
print(stamp() + "  Queue watcher site started. Players: " + str(len(S.players))
      + ". Ticket: " + ("yes" if S.ticket else "no") + ". Password set: " + ("yes" if PASSWORD else "NO"))
