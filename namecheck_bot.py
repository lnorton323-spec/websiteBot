"""Personal Siege bot: tracks your friends' queue status AND checks Ubisoft usernames.

It is a one-person bot: only the owner (OWNER_ID or ALERT_USER_ID) can use any command. There are
no slot limits, roles or server approvals. It uses the SAME ticket system as the big bot: it
extends the current ticket by itself every 90 minutes, falls back to the remember-me ticket or an
email/password login if those are set, and /ticket pastes a fresh one.

Commands (all owner only):
    /track player [name]   track a player (Ubisoft username or profile ID) in this channel
    /trackall players      track many at once (commas between the names)
    /untrack player        stop tracking one player here
    /untrackall            stop tracking everyone in this channel
    /tracking              list who is tracked here
    /queue                 toggle queue alerts for this channel
    /queueall              toggle queue alerts for every channel (only QUEUE_MODES count)
    /myplayer name         automatic alert when YOU queue and someone else queues the same mode
    /checkname             paste a list of usernames; the bot checks them all (progress + results by DM)
    /stop                  stop a running name check
    /ticket                paste a fresh Ubisoft ticket
    /slotrefresh, /slotrefreshall   redraw the boards
    /statscc player        TEST: look one player up through the stats.cc API (needs STATSCC_API_KEY)
    /help

Railway variables: DISCORD_BOT_TOKEN, OWNER_ID (your Discord user ID), DATA_DIR (volume path, e.g.
/data), UBI_AUTHORIZATION / UBI_REMEMBER_TICKET / UBI_EMAIL / UBI_PASSWORD (any, for the ticket),
POLL_SECONDS (default 5), MAX_PAGES (messages per channel, default 20 = 100 players), RENDER_GAP (default 30), EDIT_TIMEOUT (default 6), BOARD_STYLE ("text" = no picture, plain text lines; default "picture"), QUEUE_MODES (default ranked flex; "all" for
every mode), NAME_GAP_SECONDS (name check pause, default 3), UBI_PLATFORM_APP_ID (optional),
STATSCC_API_KEY (your stats.cc key, only for /statscc), STATSCC_DAILY_MAX (default 80).
This file needs siege_presence.py next to it.
"""
import asyncio
import base64
import hashlib
import io
import json
import os
import random
import re
import secrets
import shutil
import sys
import time
import uuid
from datetime import datetime
from urllib.parse import quote
from typing import Optional

import discord
import requests
from aiohttp import web
from discord import app_commands
from PIL import Image, ImageDraw, ImageFont

import siege_presence as sp

VERSION = "personal-v1"
PAGE_SIZE = 5     # players per picture / message (more players go onto a second message)
try:
    MAX_PAGES = max(1, int(os.environ.get("MAX_PAGES", "20")))   # messages per channel (20 x 5 = 100 players)
except ValueError:
    MAX_PAGES = 20
MAX_PLAYERS = PAGE_SIZE * MAX_PAGES   # players per channel (each message holds 5, Discord allows 25 buttons)
# UNTESTED guess: Ubisoft's public profile picture address. If it is wrong, Discord simply shows no picture.
AVATAR_URL = "https://ubisoft-avatars.akamaized.net/{pid}/default_146_146.png"
NOTIFY_DELETE_AFTER = 30   # seconds before a queue ping deletes itself
MAX_NOTIFY = 20           # people who can subscribe to one player
MIN_GAP = 5       # seconds between Ubisoft requests, never lower
QUERY_BATCH = 50  # Ubisoft refuses a query with more than 50 players, so bigger lists are split up
FOLDER = os.path.dirname(os.path.abspath(__file__))
# DATA_DIR is where ticket.txt and tracked.json live. Locally this is just the script's own
# folder. On a host like Railway, set DATA_DIR to a mounted volume's path so both files survive
# a restart or redeploy; otherwise a redeploy wipes the ticket and the /track list.
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or FOLDER
DATA_FILE = os.path.join(DATA_DIR, "tracked.json")
TICKET_FILE = os.path.join(DATA_DIR, "ticket.txt")
MYPLAYER_FILE = os.path.join(DATA_DIR, "myplayer.json")   # which player is "me" (see /myplayer)
ME_PID = None    # the owner's own player (/myplayer): free (uses no slot) and shown as "(you)"
SEED_FILE = os.path.join(DATA_DIR, "ticket_seed.txt")  # fingerprint (not the ticket) of the last UBI_AUTHORIZATION used
REMEMBER_FILE = os.path.join(DATA_DIR, "remember.txt")  # the long-lived "remember me" ticket
TICKET_CHECK_GAP = 10  # seconds between checks of ticket.txt while waiting for a fresh one

BACKUP_DIR = os.path.join(DATA_DIR, "backups")   # rotating copies of tracked.json
BACKUP_EVERY = 3 * 3600   # seconds between backups
BACKUP_KEEP = 20          # how many backups are kept
NAME_LOOKUP_URL = "https://public-ubiservices.ubi.com/v3/profiles"

RELOGIN_GAP = 600         # seconds; the bot never starts a login more often than this
NETWORK_RETRY_GAP = 60    # after a login that failed only for network/Ubisoft-busy reasons
MAX_LOGIN_FAILURES = 3    # failed logins in a row, then automatic login is switched off
EARLY_REFUSAL = 300       # a ticket from a login that is refused within this many seconds counts as a failed login
RENEW_EVERY = 3000        # seconds; renew the ticket proactively (every 50 minutes)
NAME_CHECK_GAP = 30       # seconds between name checks (one player per check, rotating)
try:
    RENDER_GAP = max(5, int(os.environ.get("RENDER_GAP", "30")))
except ValueError:
    RENDER_GAP = 30
_OLD_RENDER_GAP = 60      # seconds: a board gets normal redraws at most this often (Discord rate limits).
                          # A queue change (someone starts or stops queuing) ignores this and redraws at once.
try:
    EDIT_TIMEOUT = max(3, int(os.environ.get("EDIT_TIMEOUT", "6")))
except ValueError:
    EDIT_TIMEOUT = 6
BOARD_STYLE = os.environ.get("BOARD_STYLE", "picture").strip().lower()   # "picture" or "text"
REPOST_GAP = 45           # seconds: a board held back by Discord is re-posted at most this often...
URGENT_REPOST_GAP = 10    # ...or this often when the board is waiting to show a queue change
SAFETY_REPOST_GAP = 15    # seconds; the safe/not safe message moves back to the bottom at most this often

# ---------- slot limits ----------
LIMIT_CHECK_GAP = 300     # seconds between re-checks of channel owners' roles
UPGRADE_CONTACT_DEFAULT = "1272769584633610273"   # shown in "message ... to upgrade"
SLOT_ROLE_VARS = (("SLOT_ROLE_5", 5), ("SLOT_ROLE_10", 10),
                  ("SLOT_ROLE_15", 15), ("SLOT_ROLE_20", 20))


SAVED_SLOT_ROLES = {}     # role id -> slots, made by /setup and kept in tracked.json


def slot_role_map():
    """Role ID -> number of slots, from /setup (saved in tracked.json) plus any SLOT_ROLE_*
    settings that are filled in (those win if both name the same role)."""
    mapping = dict(SAVED_SLOT_ROLES)
    for var, slots in SLOT_ROLE_VARS:
        value = os.environ.get(var, "").strip()
        if value.isdigit():
            mapping[int(value)] = slots
    return mapping


def limits_enabled():
    """This is a personal bot: there are NO slot limits, whatever settings or saved data exist."""
    return False


def default_slots():
    try:
        return max(0, int(os.environ.get("DEFAULT_SLOTS", "5")))
    except ValueError:
        return 5


BYPASS_ROLE_DEFAULT = "1571677411232194641"    # the "Slot Bypass" role: no slot limit at all


def bypass_role_id():
    """The Slot Bypass role ID (change it with SLOT_BYPASS_ROLE if the role is ever replaced)."""
    value = os.environ.get("SLOT_BYPASS_ROLE", "").strip()
    return int(value) if value.isdigit() else int(BYPASS_ROLE_DEFAULT)


def limit_from_roles(role_ids):
    """The slots for a set of role IDs: None (no limit) with the Slot Bypass role, else the
    highest matching slot role, else DEFAULT_SLOTS."""
    if bypass_role_id() in role_ids:
        return None
    best = [slots for role, slots in slot_role_map().items() if role in role_ids]
    return max(best) if best else default_slots()


def upgrade_text():
    value = os.environ.get("UPGRADE_CONTACT_ID", "").strip()
    contact = value if value.isdigit() else UPGRADE_CONTACT_DEFAULT
    return "make a ticket or message <@" + contact + "> to upgrade or gain more slots."


def slot_notice(count, limit):
    """The friendly 'you are full / capped' text, or "" when there is still room."""
    if limit is None or count < limit:
        return ""
    how = ("To free up a slot, type **/untrack** in this channel and pick the player you want "
           "to remove. ")
    if count > limit:
        return ("You're capped to " + str(limit) + " slots, so " + str(count - limit)
                + " player(s) are locked. " + how + "Or " + upgrade_text())
    return ("You've used " + str(count) + "/" + str(limit) + " slots. " + how
            + "Or " + upgrade_text())


def normalize_ticket(raw):
    """Cleans up a pasted ticket. Returns (auth, session_id, app_id, problem). When problem is
    not empty the other three are empty. The problem text never contains any of the ticket."""
    text = "".join(str(raw).split()).strip("\"'")      # drop line breaks, spaces and quotes
    if text.lower().startswith("ubi_v1t="):            # the space after Ubi_v1 was removed above
        text = "Ubi_v1 t=" + text[8:]
    elif text.startswith("t="):                         # pasted without the "Ubi_v1 " part
        text = "Ubi_v1 " + text
    if not text.startswith("Ubi_v1 t=") or "PASTE_TICKET_HERE" in text:
        return "", "", "", "That does not look like a ticket. It should start with Ubi_v1 t="
    info = sp.ticket_info(text)
    session_id, app_id = str(info.get("sid") or ""), str(info.get("aid") or "")
    if not session_id or not app_id:
        return "", "", "", ("I could not read a session out of that. Copy the WHOLE "
                            "Authorization value from your browser, including the dots.")
    return text, session_id, app_id, ""


class LoginProblem(Exception):
    """A failed email/password login. refused=True means Ubisoft answered but would not give a
    ticket (wrong password, captcha, 2-step verification...); refused=False means a temporary
    problem such as no connection or a Ubisoft error. The message never contains the password."""

    def __init__(self, message, refused=True):
        super().__init__(message)
        self.message = message
        self.refused = refused


def ubi_login(email, password, app_id):
    """Logs in with email + password and returns (authorization header value, session id,
    remember-me ticket or "").

    Same request as sp.login, but it never waits for typed input (a server has nobody to type a
    2-step code), so a 2-step prompt becomes a LoginProblem instead. Asks for a remember-me
    ticket too (UNTESTED against the real Ubisoft service). Runs in a worker thread."""
    token = base64.b64encode((email + ":" + password).encode("utf-8")).decode("ascii")
    headers = {
        "Authorization": "Basic " + token,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.post(sp.SESSIONS_URL, json={"rememberMe": True}, headers=sp.clean(headers),
                          timeout=20)
    except requests.RequestException:
        raise LoginProblem("Could not reach Ubisoft to log in.", refused=False)
    if r.status_code == 429 or r.status_code >= 500:
        raise LoginProblem("Ubisoft is busy (HTTP " + str(r.status_code) + ").", refused=False)
    if r.status_code != 200:
        raise LoginProblem("Ubisoft did not accept the login (HTTP " + str(r.status_code) + ")."
                           + sp.reply_hint(r) + " Check UBI_EMAIL, UBI_PASSWORD and UBI_APP_ID.")
    try:
        data = r.json()
    except ValueError:
        raise LoginProblem("Ubisoft sent a login reply the bot could not read.", refused=False)
    if not isinstance(data, dict):
        raise LoginProblem("Ubisoft sent a login reply the bot could not read.", refused=False)
    ticket = data.get("ticket")
    if not ticket:
        if data.get("twoFactorAuthenticationTicket"):
            raise LoginProblem("Ubisoft wants a 2-step verification code, which the bot cannot "
                               "enter. Turn 2-step verification off for this account.")
        raise LoginProblem("Ubisoft did not return a ticket.")
    session_id = data.get("sessionId")
    if not session_id:
        raise LoginProblem("Ubisoft did not return a session ID.")
    return ("Ubi_v1 t=" + str(ticket), str(session_id),
            str(data.get("rememberMeTicket") or ""))


# ---------- remember-me ticket (UNTESTED) ----------
def read_remember():
    """Reads remember.txt. Returns "" when it is missing or empty. Never prints it."""
    try:
        with open(REMEMBER_FILE, "r", encoding="utf-8") as f:
            return f.read().strip()
    except OSError:
        return ""


def save_remember(value):
    """Saves the remember-me ticket to remember.txt (replacing the old one)."""
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        temp = REMEMBER_FILE + ".new"
        with open(temp, "w", encoding="utf-8") as f:
            f.write(value)
        os.replace(temp, REMEMBER_FILE)
    except OSError:
        print(sp.stamp() + "  Could not save remember.txt (check DATA_DIR).")


def ubi_extend(auth, session_id, app_id):
    """UNTESTED: asks Ubisoft to extend the CURRENT session, using the ticket we already have.
    No password is sent, so Ubisoft's login firewall is not involved.

    Returns (authorization header value, session id). The PUT on the sessions route comes from
    community knowledge, not from Ubisoft's published docs. Raises LoginProblem (refused=True when
    Ubisoft answered but said no). The ticket is never printed. Runs in a worker thread."""
    headers = {
        "Authorization": auth,
        "Ubi-AppId": app_id,
        "Ubi-SessionId": session_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.put(sp.SESSIONS_URL, headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise LoginProblem("Could not reach Ubisoft to extend the ticket.", refused=False)
    if r.status_code == 429 or r.status_code >= 500:
        raise LoginProblem("Ubisoft is busy (HTTP " + str(r.status_code) + ").", refused=False)
    if r.status_code != 200:
        raise LoginProblem("Ubisoft would not extend the ticket (HTTP " + str(r.status_code) + ")."
                           + sp.reply_hint(r))
    try:
        data = r.json()
    except ValueError:
        raise LoginProblem("Ubisoft sent an extension reply the bot could not read.", refused=False)
    if not isinstance(data, dict) or not data.get("ticket"):
        raise LoginProblem("Ubisoft's extension reply had no ticket.")
    return "Ubi_v1 t=" + str(data["ticket"]), str(data.get("sessionId") or session_id)


def ubi_renew(remember, app_id):
    """UNTESTED: swaps a remember-me ticket for a fresh ticket, without a password.

    Returns (authorization header value, session id, new remember-me ticket). The header format
    ("rm_v1 t=...") and the "rememberMeTicket" field name come from community knowledge, not
    from Ubisoft's published docs. Raises LoginProblem. Runs in a worker thread."""
    headers = {
        "Authorization": "rm_v1 t=" + remember,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.post(sp.SESSIONS_URL, json={"rememberMe": True},
                          headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise LoginProblem("Could not reach Ubisoft to renew the ticket.", refused=False)
    if r.status_code == 429 or r.status_code >= 500:
        raise LoginProblem("Ubisoft is busy (HTTP " + str(r.status_code) + ").", refused=False)
    if r.status_code != 200:
        raise LoginProblem("Ubisoft refused the remember-me ticket (HTTP "
                           + str(r.status_code) + ")." + sp.reply_hint(r))
    try:
        data = r.json()
    except ValueError:
        raise LoginProblem("Ubisoft sent a renewal reply the bot could not read.", refused=False)
    if not isinstance(data, dict) or not data.get("ticket") or not data.get("sessionId"):
        raise LoginProblem("Ubisoft's renewal reply had no ticket.")
    return ("Ubi_v1 t=" + str(data["ticket"]), str(data["sessionId"]),
            str(data.get("rememberMeTicket") or remember))


MAIN_AUTH_APP_ID = "4391c956-8943-48eb-8859-07b0778f47b9"


def exchange_ticket(auth, session_id, target_app_id):
    """Swaps the ticket for one valid for another app ID (used for the username lookup).
    Returns (auth, session_id) or None."""
    headers = {
        "Authorization": auth,
        "Ubi-AppId": target_app_id,
        "Ubi-SessionId": session_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.post(sp.SESSIONS_URL, json={}, headers=sp.clean(headers), timeout=20)
        if r.status_code != 200:
            return None
        data = r.json()
    except (requests.RequestException, ValueError):
        return None
    if not isinstance(data, dict) or not data.get("ticket") or not data.get("sessionId"):
        return None
    return "Ubi_v1 t=" + str(data["ticket"]), str(data["sessionId"])


# What the last name lookup learned: "found", "empty" (Ubisoft answered, nobody has that name)
# or "error" (no usable answer). Used by /checkname to tell "not found" from "could not check".
LAST_NAME_LOOKUP = {"state": "error"}


def lookup_profile_state(name, auth, session_id, app_id):
    """Looks up a Ubisoft username. Returns (result, state): result is (profile_id, exact_name) or
    None; state is "found", "empty" (Ubisoft answered and nobody has that name) or "error" (no
    usable answer). Raises sp.AuthError / sp.RetryLater. Runs in a worker thread."""
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    platform_app_id = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
    if platform_app_id:
        headers["x-platform-appid"] = platform_app_id
    try:
        r = requests.get(NAME_LOOKUP_URL,
                         params={"nameOnPlatform": name, "platformType": "uplay"},
                         headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise sp.RetryLater()
    print(sp.stamp() + "  Name lookup answered HTTP " + str(r.status_code)
          + " (app " + app_id[:8] + ")." + (sp.reply_hint(r) if r.status_code != 200 else ""))
    if r.status_code in (401, 403):
        raise sp.AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise sp.RetryLater(wait)
    if r.status_code >= 500:
        raise sp.RetryLater()
    if r.status_code != 200:
        return None, "error"
    try:
        data = r.json()
    except ValueError:
        return None, "error"
    profiles = data.get("profiles") if isinstance(data, dict) else None
    if not isinstance(profiles, list):
        return None, "error"
    wanted = name.strip().lower()
    chosen = None
    for item in profiles:
        if isinstance(item, dict) and str(item.get("nameOnPlatform") or "").lower() == wanted:
            chosen = item
            break
    if chosen is None:
        return None, "empty"
    raw_id = chosen.get("profileId") or chosen.get("userId")
    try:
        pid = str(uuid.UUID(str(raw_id)))
    except ValueError:
        return None, "found"        # the name exists, even if its ID could not be read
    return (pid, str(chosen.get("nameOnPlatform") or name).strip()), "found"


def lookup_profile_by_name(name, auth, session_id, app_id):
    """Returns (profile_id, exact_name) or None. Only raises sp.AuthError / sp.RetryLater."""
    result, state = lookup_profile_state(name, auth, session_id, app_id)
    LAST_NAME_LOOKUP["state"] = state
    return result


def lookup_name_any_ticket(name, ubi):
    """Tries the name lookup with a swapped ticket first, then with the plain ticket."""
    auth, session_id, app_id = ubi
    tries = []
    swapped = exchange_ticket(auth, session_id, MAIN_AUTH_APP_ID)
    print(sp.stamp() + "  Ticket swap for the name lookup: " + ("worked" if swapped else "failed"))
    if swapped:
        tries.append((swapped[0], swapped[1], MAIN_AUTH_APP_ID))
    tries.append((auth, session_id, app_id))
    refused = False
    for a, s, app in tries:
        try:
            found = lookup_profile_by_name(name, a, s, app)
        except sp.AuthError:
            refused = True
            continue
        if found:
            return found
    if refused:
        raise sp.AuthError()
    return None


def classify(status):
    """Sorts Ubisoft's activity text into match / queue / lobby / unknown / wait."""
    low = (status or "").lower()
    if not low or low.startswith("waiting"):
        return "wait"
    if low.startswith("unknown"):
        return "unknown"
    # Check queue FIRST: queue text can also contain "menu" or "lobby".
    if any(w in low for w in ("queu", "looking for", "searching", "matchmaking",
                              "finding", "find match", "in search")):
        return "queue"
    if low.startswith("in lobby") or "menu" in low:
        return "lobby"
    return "match"


QUEUE_PREFIXES = ("looking for", "searching for", "searching", "queuing for", "queueing for",
                  "queuing", "queueing", "in queue for", "in queue", "finding a", "finding",
                  "find match", "matchmaking")


def queue_mode(status):
    """The game mode inside a queue text ('LOOKING FOR RANKED' -> 'ranked'). Returns '' when the
    mode can't be told, and then the bot treats it as the same mode (warns, to be safe)."""
    low = " ".join((status or "").lower().replace("-", " ").replace(":", " ").split())
    for word in QUEUE_PREFIXES:
        if low.startswith(word):
            low = low[len(word):].strip()
            break
    for junk in ("match", "game", "playlist", "mode"):
        if low.endswith(" " + junk):
            low = low[: -len(junk)].strip()
    return low


def owner_modes():
    """The game modes the OWNER's own alerts (/queue, /queueall by the owner) care about, from the
    QUEUE_MODES setting (default: ranked flex). Returns None for 'every mode' (QUEUE_MODES=all)."""
    raw = os.environ.get("QUEUE_MODES")
    raw = "ranked flex" if raw is None else raw
    modes = [m.strip().lower() for m in raw.split(",") if m.strip()]
    if not modes or "all" in modes:
        return None
    return modes


def mode_ok(status):
    """True when this queue text is a mode the owner wants alerts for. If the mode can't be
    read out of the text at all, it counts (better a false alarm than a missed one)."""
    modes = owner_modes()
    if modes is None:
        return True
    mode = queue_mode(status)
    return not mode or any(m in mode for m in modes)


def same_mode(mine, other):
    a, b = queue_mode(mine), queue_mode(other)
    return not a or not b or a == b


# ---------- K/D (ranked season stats) ----------
STATS_EVERY = 600         # seconds before a player's K/D is looked up again
STATS_BATCH = 10          # players per stats request
STATS_URL = "https://public-ubiservices.ubi.com/v2/spaces/{space}/title/r6s/skill/full_profiles"


class StatsRefused(Exception):
    def __init__(self, text, permanent=False):
        super().__init__(text)
        self.permanent = permanent


def fetch_stats(pids, auth, session_id, app_id, profile_id=""):
    """One request for the ranked season stats of up to STATS_BATCH players. Returns the reply
    (None = try later). Raises StatsRefused when Ubisoft says no."""
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    own = os.environ.get("UBI_OWN_PROFILE_ID", "").strip() or profile_id
    if own:
        headers["ubi-profileid"] = own
    platform_app_id = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
    if platform_app_id:
        headers["x-platform-appid"] = platform_app_id
    try:
        r = requests.get(STATS_URL.format(space=sp.SIEGE_PRIMARY_SPACE_ID),
                         params={"platform_families": "pc", "profile_ids": ",".join(pids)},
                         headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        return None
    if r.status_code in (401, 403):
        ctype = str(r.headers.get("Content-Type", "")).lower()
        # Only a 403 with a web page (HTML) is Ubisoft's bot filter. A plain 401 just means this
        # route did not accept the ticket as sent.
        raise StatsRefused("HTTP " + str(r.status_code) + sp.reply_hint(r),
                           permanent=(r.status_code == 403 and "html" in ctype))
    if r.status_code == 429 or r.status_code >= 500:
        return None
    if r.status_code != 200:
        raise StatsRefused("HTTP " + str(r.status_code) + sp.reply_hint(r))
    try:
        return r.json()
    except ValueError:
        return None


def parse_kd(payload, pids):
    """pid -> {'kd': '1.12' or '', 'record': '65W-55L'} for players found in the reply.
    Takes the ranked board for PC when there is one. Never raises."""
    out = {}
    try:
        blocks = sp.find_skill_profiles(payload)
        for pid in pids:
            mine = [b for b in blocks if str((b.get("profile") or {}).get("id") or "").lower() == pid.lower()]
            if not mine and len(pids) == 1:
                mine = blocks
            if not mine:
                continue
            pc = [b for b in mine if str((b["profile"]).get("platform_family") or "pc").lower() == "pc"] or mine
            ranked = ([b for b in pc if str(b["profile"].get("board_id") or "").lower() == "ranked"]
                      or [b for b in pc if "ranked" in str(b["profile"].get("board_id") or "").lower()]
                      or pc)
            stats = ranked[0].get("season_statistics") or {}
            kills, deaths = sp.to_int(stats.get("kills")), sp.to_int(stats.get("deaths"))
            outcomes = stats.get("match_outcomes") or {}
            wins, losses = sp.to_int(outcomes.get("wins")), sp.to_int(outcomes.get("losses"))
            out[pid] = {"kd": ("%.2f" % (kills / deaths)) if deaths else "",
                        "record": ("%dW-%dL" % (wins, losses)) if wins + losses else ""}
    except Exception:
        return {}
    return out


# ---------- stats.cc API (TEST ONLY: not connected to the boards) ----------
# The key is read from the STATSCC_API_KEY variable and is never printed, saved or sent anywhere
# except to api.stats.cc in the x-api-key header. A sandbox key allows about 100 requests a day,
# so the bot counts its own requests and stops at STATSCC_DAILY_MAX (default 80).
STATSCC_BASE = "https://api.stats.cc/siege"
STATSCC_USAGE_FILE = os.path.join(DATA_DIR, "statscc_usage.json")
STATSCC_MIN_GAP = 1.5       # seconds between requests (the sandbox allows 1 per second)
STATSCC_LAST = {"at": 0.0}


def statscc_key():
    return os.environ.get("STATSCC_API_KEY", "").strip()


def statscc_daily_max():
    try:
        return max(1, int(os.environ.get("STATSCC_DAILY_MAX", "80")))
    except ValueError:
        return 80


def statscc_count_today():
    """How many stats.cc requests the bot has made today (UTC day). Returns (date text, count)."""
    today = datetime.utcnow().strftime("%Y-%m-%d")
    try:
        with open(STATSCC_USAGE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if data.get("date") == today:
            return today, int(data.get("count") or 0)
    except (OSError, ValueError, TypeError):
        pass
    return today, 0


def statscc_count_add():
    today, count = statscc_count_today()
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        with open(STATSCC_USAGE_FILE, "w", encoding="utf-8") as f:
            json.dump({"date": today, "count": count + 1}, f)
    except OSError:
        pass
    return count + 1


def statscc_hide(text, key):
    """Removes the key from any text before it is shown or printed."""
    text = str(text)
    return text.replace(key, "[key hidden]") if key else text


def statscc_lookup(username, platform, key):
    """One stats.cc profile request (GET /v2/profiles/{platform}/{username}). Returns
    (status code or 0, text lines to show). The key is never part of the lines. Runs in a worker
    thread."""
    url = STATSCC_BASE + "/v2/profiles/" + quote(platform, safe="") + "/" + quote(username, safe="")
    headers = {"x-api-key": key, "Accept": "application/json", "User-Agent": "siege-personal-bot"}
    try:
        r = requests.get(url, headers=headers, timeout=15)
    except requests.RequestException as e:
        return 0, ["Could not reach stats.cc (" + type(e).__name__ + ")."]
    lines = ["HTTP " + str(r.status_code)]
    for name, value in r.headers.items():
        low = name.lower()
        if low.startswith(("x-ratelimit", "ratelimit", "x-quota", "retry-after", "x-request-id")):
            lines.append(name + ": " + str(value)[:80])
    if r.status_code == 401:
        lines.append("stats.cc does not know this key (wrong, revoked or expired). Check STATSCC_API_KEY.")
        return r.status_code, lines
    if r.status_code == 403:
        lines.append("The key is not allowed to read profiles (missing scope). In the stats.cc "
                     "dashboard, give the application the 'profiles' scope.")
    elif r.status_code == 404:
        lines.append("stats.cc has no such player. On a sandbox key only test profiles may work.")
    elif r.status_code == 429:
        lines.append("Too many requests or the daily limit is used up. Wait and try later.")
    elif r.status_code != 200:
        lines.append("Unexpected answer: " + statscc_hide(r.text[:200], key))
    if r.status_code != 200:
        return r.status_code, lines
    try:
        data = r.json()
    except ValueError:
        lines.append("The reply was not JSON: " + statscc_hide(r.text[:200], key))
        return r.status_code, lines
    if not isinstance(data, dict):
        lines.append("Unexpected reply shape: " + type(data).__name__)
        return r.status_code, lines
    for field in ("username", "id", "level"):
        if field in data:
            lines.append(field + ": " + str(data[field])[:60])
    records = data.get("ranked_season_records")
    if isinstance(records, dict) and records:
        lines.append("ranked seasons: " + str(len(records)))
        for slug in list(records)[-3:]:
            rec = records[slug]
            if isinstance(rec, dict):
                bits = [k + "=" + str(v)[:20] for k, v in rec.items()
                        if isinstance(v, (str, int, float, bool))][:8]
                lines.append("  " + str(slug)[:30] + ": " + ", ".join(bits))
            else:
                lines.append("  " + str(slug)[:30] + ": " + str(rec)[:60])
    lines.append("fields in the reply: " + ", ".join(list(data)[:30]))
    return r.status_code, [statscc_hide(x, key) for x in lines]


# ---------- the status picture ----------
IMG_W = 820
HEAD_H = 60
ROW_H = 134
AVATAR_SIZE = 84
ACT_X = 410
BG = (10, 10, 12)             # near-black
ROW_BG = (26, 18, 21)         # dark tile with a slight red tint
HEAD_COLOUR = (255, 59, 59)   # red
WHITE = (250, 244, 244)
SOFT = (210, 188, 188)
GREY = (128, 110, 112)
ACCENT = (64, 140, 255)       # default board colour (blue)
TILE_BG = (64, 24, 30)        # letter tile when there is no profile picture
STATE_COLOUR = {"match": (176, 124, 255), "queue": (255, 184, 0), "lobby": (60, 220, 130),
                "unknown": (128, 110, 112), "wait": (128, 110, 112), "locked": (96, 92, 94)}
STATE_LABEL = {"match": "in match", "queue": "queuing", "lobby": "in lobby",
               "unknown": "offline", "wait": "waiting", "locked": "locked"}
FONT_FILES = {
    False: ("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/dejavu/DejaVuSans.ttf", "DejaVuSans.ttf", "arial.ttf"),
    True: ("/usr/share/fonts/truetype/dejavu/DejaVuSansCondensed-Bold.ttf",
           "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
           "/usr/share/fonts/dejavu/DejaVuSans-Bold.ttf", "DejaVuSans-Bold.ttf", "arialbd.ttf"),
}


THEME_EVERY = 86400   # seconds: the board colour changes every 24 hours
THEME_PALETTE = [(255, 122, 24), (255, 64, 160), (155, 89, 255), (64, 140, 255),
                 (0, 200, 220), (20, 200, 160), (130, 220, 40), (220, 50, 220), (100, 100, 255)]
THEME = {"accent": ACCENT, "since": 0.0}    # today's board colour and when it was picked


def pick_new_accent(current):
    """A random colour from the palette that is different from the current one."""
    choices = [c for c in THEME_PALETTE if c != tuple(current)]
    return random.choice(choices)


def get_font(size, bold=False):
    for path in FONT_FILES[bold]:
        try:
            return ImageFont.truetype(path, size)
        except OSError:
            continue
    try:
        return ImageFont.load_default(size=size)   # built in to Pillow 10.1 and newer
    except TypeError:
        return ImageFont.load_default()


def fit_font(draw, text, size, max_width, bold=False):
    """Shrinks the text size until the text fits in max_width."""
    while size > 14:
        font = get_font(size, bold)
        if draw.textlength(text, font=font) <= max_width:
            return font
        size -= 2
    return get_font(14, bold)


def get_avatar(pid, cache):
    """Downloads a player's profile picture (kept for later; a miss is retried after 10 minutes)."""
    item = cache.get(pid)
    if item and (item[0] is not None or time.time() - item[1] < 600):
        return item[0]
    data = None
    try:
        r = requests.get(AVATAR_URL.format(pid=pid), timeout=10, headers={"User-Agent": "Mozilla/5.0"})
        if r.status_code == 200 and r.content:
            data = r.content
    except requests.RequestException:
        pass
    cache[pid] = (data, time.time())
    return data


def activity_lines(status, kind):
    """Activity text -> (big line, smaller line), like 'LEGEND DIVISION' and 'ROUND 4/12'."""
    if kind == "unknown":
        return "Activity temporarily unavailable", ""
    if kind == "wait":
        return "Waiting for the first check", ""
    parts = [p.strip() for p in str(status).split(" - ") if p.strip()]
    if not parts:
        return str(status).upper(), ""
    return parts[0].upper(), " \u00B7 ".join(parts[1:]).upper()


LAST_SEEN_LABEL = {"match": "in match", "queue": "queuing", "lobby": "in menu"}


def short_age(seconds):
    """Seconds -> 'just now', '12m ago', '3h ago' or '2d ago'."""
    secs = int(max(0, seconds))
    if secs < 60:
        return "just now"
    minutes = secs // 60
    if minutes < 60:
        return str(minutes) + "m ago"
    hours = minutes // 60
    if hours < 24:
        return str(hours) + "h ago"
    return str(hours // 24) + "d ago"


def coarse_age(seconds):
    """Seconds -> '<10m ago', '20m ago', '3h ago' or '2d ago'. Under an hour it only changes every
    10 minutes, so a board is not redrawn every minute just to update this text."""
    minutes = int(max(0, seconds)) // 60
    if minutes < 10:
        return "<10m ago"
    if minutes < 60:
        return str(minutes // 10 * 10) + "m ago"
    hours = minutes // 60
    if hours < 24:
        return str(hours) + "h ago"
    return str(hours // 24) + "d ago"


def last_seen_text(st):
    """'Last seen in menu 20m ago' for a player whose status is unknown right now."""
    kind, at = st.get("seen_kind"), st.get("seen_at")
    if kind not in LAST_SEEN_LABEL or not at:
        return "Not seen yet"
    return "Last seen " + LAST_SEEN_LABEL[kind] + " " + coarse_age(time.time() - at)


STATE_ORDER = {"queue": 0, "lobby": 1, "match": 2}   # queuing players are listed first
OFFLINE_DELAY = 90    # seconds an 'unknown' status must last before a player counts as offline


def display_kind(st):
    """The state used for sorting and counting: queue / lobby / match / unknown (= offline).
    A brief 'unknown' (for example between a match and the menu) keeps the previous state, so
    a player does not jump to the bottom and back."""
    kind = classify(st["status"])
    if kind in ("unknown", "wait"):
        last = st.get("last_kind")
        if last and time.time() - st["since"] < OFFLINE_DELAY:
            return last
        return "unknown"
    return kind


def sort_key(pid, is_locked):
    """Queuing first, then lobby, then in match, then offline (most recently seen first),
    then locked slots. Players in the same group keep the order they were added."""
    if is_locked:
        return (2, 0, 0)
    st = client.status_for(pid)
    kind = display_kind(st)
    if kind == "unknown":
        return (1, 0, -(st.get("seen_at") or 0))
    return (0, STATE_ORDER[kind], 0)


def kind_age(st):
    """How long a player has been in their current state, like '<5m', '25m' or '1h 15m'. It is
    kept coarse (5-minute steps) so the picture is not redrawn all the time. '' when offline."""
    if classify(st["status"]) in ("unknown", "wait"):
        return ""
    exact = st.get("age_exact", True)
    mins = int(max(0, time.time() - st.get("kind_since", st["since"])) // 60)
    if mins < 5:
        return "<5m" if exact else ""
    if mins < 60:
        text = str(mins // 5 * 5) + "m"
    else:
        hours, rest = divmod(mins, 60)
        rest = rest // 15 * 15
        text = str(hours) + "h" + ((" " + str(rest) + "m") if rest else "")
    return text if exact else text + "+"


def board_summary(board):
    """'2 queuing \u00B7 3 lobby \u00B7 4 match \u00B7 1 offline' for a board's active players."""
    counts = {"queue": 0, "lobby": 0, "match": 0, "unknown": 0}
    for pid in board.active_pids():
        counts[display_kind(client.status_for(pid))] += 1
    words = (("queue", "queuing"), ("lobby", "lobby"), ("match", "match"), ("unknown", "offline"))
    return " \u00B7 ".join(str(counts[k]) + " " + w for k, w in words if counts[k])


def paste_avatar(img, x, y, size, row, avatar_cache, radius):
    """Puts a player's rounded profile picture (or a letter tile if there is none) on the image."""
    data = get_avatar(row["pid"], avatar_cache)
    tile = None
    if data:
        try:
            tile = Image.open(io.BytesIO(data)).convert("RGB").resize((size, size))
        except Exception:
            tile = None
    if tile is None:
        tile = Image.new("RGB", (size, size), blend(THEME["accent"], BG, 0.25))
        ImageDraw.Draw(tile).text((size // 2, size // 2), row["name"][:1].upper(),
                                  fill=WHITE, font=get_font(int(size * 0.48), True), anchor="mm")
    if row["kind"] in ("locked", "unknown", "wait"):
        tile = tile.convert("L").convert("RGB")      # greyed-out picture for locked / offline players
    mask = Image.new("L", (size, size), 0)
    ImageDraw.Draw(mask).rounded_rectangle([0, 0, size - 1, size - 1], radius=radius, fill=255)
    img.paste(tile, (x, y), mask)


TILE_W = 340         # one player tile
TILE_H = 116
PAD = 6              # edge of the picture
GAP = 8              # space between tiles


def blend(colour, base, amount):
    """Mixes a colour into a base colour (amount 0..1) for soft chip backgrounds."""
    return tuple(int(base[i] * (1 - amount) + colour[i] * amount) for i in range(3))


def draw_tile(img, d, x0, y0, row, avatar_cache):
    """One player tile: round picture with a coloured ring, name, state chip, activity line."""
    accent = THEME["accent"]
    row_bg = blend(accent, (12, 12, 14), 0.09)
    colour = STATE_COLOUR[row["kind"]]
    locked = row["kind"] == "locked"
    d.rounded_rectangle([x0, y0, x0 + TILE_W - 1, y0 + TILE_H - 1], radius=20, fill=row_bg,
                        outline=blend(accent, row_bg, 0.40), width=2)
    # red stripe down the left edge
    d.rounded_rectangle([x0 + 2, y0 + 20, x0 + 6, y0 + TILE_H - 21], radius=2,
                        fill=GREY if locked else accent)

    av = 60
    ax, ay = x0 + 20, y0 + 18
    d.ellipse([ax - 5, ay - 5, ax + av + 4, ay + av + 4], outline=colour, width=3)
    paste_avatar(img, ax, ay, av, row, avatar_cache, av // 2)

    tx = x0 + 100
    name_font = fit_font(d, row["name"], 22, TILE_W - 100 - 16, bold=True)
    offline = row["kind"] in ("unknown", "wait")
    d.text((tx, y0 + 16), row["name"],
           fill=GREY if locked else ((160, 142, 144) if offline else WHITE), font=name_font)

    label = STATE_LABEL[row["kind"]].upper()
    chip_font = get_font(13, True)
    chip_w = int(d.textlength(label, font=chip_font)) + 22
    d.rounded_rectangle([tx, y0 + 50, tx + chip_w, y0 + 72], radius=11,
                        fill=blend(colour, row_bg, 0.28))
    d.text((tx + chip_w // 2, y0 + 61), label, fill=colour, font=chip_font, anchor="mm")
    if row.get("kd") and not locked:
        d.text((x0 + TILE_W - 18, y0 + 61), "K/D " + row["kd"], fill=WHITE,
               font=get_font(14, True), anchor="rm")
    if row.get("age") and not locked and not offline:
        age_text = "for " + row["age"]
        if row.get("kd") and (tx + chip_w + 10 + d.textlength(age_text, font=get_font(13))
                              > x0 + TILE_W - 18 - d.textlength("K/D " + row["kd"], font=get_font(14, True)) - 8):
            age_text = row["age"]          # short on room: drop the word "for"
        d.text((tx + chip_w + 10, y0 + 61), age_text, fill=SOFT,
               font=get_font(13), anchor="lm")

    if locked:
        line, line_colour = "Slot locked. Upgrade to unlock", GREY
    elif row["kind"] in ("unknown", "wait"):
        line, line_colour = row.get("seen") or "Activity unavailable", GREY
    else:
        line = row["big"] + ((" \u00B7 " + row["small"]) if row["small"] else "")
        if row.get("round") and "ROUND" not in line.upper():
            line += " \u00B7 ROUND " + row["round"]
        line_colour = SOFT
    d.rounded_rectangle([x0 + 18, y0 + 86, x0 + TILE_W - 18, y0 + 87], radius=1,
                        fill=blend(colour, row_bg, 0.55))
    d.text((x0 + 20, y0 + 93), line, fill=line_colour,
           font=fit_font(d, line, 16, TILE_W - 40, bold=False))


HEADER_H = 30


def build_board_image(rows, avatar_cache, header=None):
    """Draws the status board (an optional slim header plus a grid of player tiles) and returns
    PNG bytes. Runs in a worker thread. One column for 1-2 players, two columns for more.
    header: (title, summary text, updated time text) or None. Only the updated time is drawn."""
    count = len(rows)
    cols = 1 if count <= 2 else 2
    nrows = -(-count // cols)
    width = PAD * 2 + cols * TILE_W + (cols - 1) * GAP
    top = HEADER_H if header else 0
    height = PAD * 2 + top + nrows * TILE_H + (nrows - 1) * GAP
    img = Image.new("RGB", (width, height), BG)
    d = ImageDraw.Draw(img)
    if header:
        title, summary, updated = header
        small = get_font(12)
        uw = int(d.textlength(updated, font=small))
        d.text((width - PAD - 10 - uw, PAD + 4), updated, fill=GREY, font=small)
        d.rounded_rectangle([PAD + 10, PAD + HEADER_H - 9, width - PAD - 10, PAD + HEADER_H - 8],
                            radius=1, fill=blend(THEME["accent"], BG, 0.6))
    for i, row in enumerate(rows):
        r, c = divmod(i, cols)
        draw_tile(img, d, PAD + c * (TILE_W + GAP), PAD + top + r * (TILE_H + GAP), row,
                  avatar_cache)
    out = io.BytesIO()
    img.save(out, format="PNG")
    return out.getvalue()


def local_time_text(ts):
    """Time like '4:57 PM EST' in the TIMEZONE setting (default America/New_York)."""
    name = os.environ.get("TIMEZONE", "").strip() or "America/New_York"
    try:
        from zoneinfo import ZoneInfo
        moment = datetime.fromtimestamp(ts, tz=ZoneInfo(name))
    except Exception:
        moment = datetime.fromtimestamp(ts).astimezone()
    return moment.strftime("%I:%M %p %Z").lstrip("0")


# ---------- backups of tracked.json ----------
def backup_files():
    """The backup files, oldest first."""
    try:
        names = sorted(n for n in os.listdir(BACKUP_DIR)
                       if n.startswith("tracked-") and n.endswith(".json"))
    except OSError:
        return []
    return [os.path.join(BACKUP_DIR, n) for n in names]


def has_players(data):
    """True when a loaded tracked.json holds at least one tracked player."""
    return isinstance(data, dict) and any(
        isinstance(b, dict) and b.get("players") for b in (data.get("boards") or []))


def make_backup():
    """Copies tracked.json into the backups folder. Returns the new file's path, or None when
    there was nothing to do (no players, unreadable, or the same as the newest backup)."""
    try:
        with open(DATA_FILE, "rb") as f:
            raw = f.read()
        data = json.loads(raw.decode("utf-8"))
    except (OSError, ValueError):
        return None
    if not has_players(data):
        return None
    files = backup_files()
    if files:
        try:
            with open(files[-1], "rb") as f:
                if f.read() == raw:
                    return None
        except OSError:
            pass
    try:
        os.makedirs(BACKUP_DIR, exist_ok=True)
        path = os.path.join(BACKUP_DIR, "tracked-" + datetime.now().strftime("%Y%m%d-%H%M%S") + ".json")
        with open(path, "wb") as f:
            f.write(raw)
        for old in backup_files()[:-BACKUP_KEEP]:
            os.remove(old)
        return path
    except OSError:
        print(sp.stamp() + "  Could not save a backup of tracked.json (check DATA_DIR).")
        return None


def restore_latest_backup_if_needed():
    """If tracked.json is missing, empty or unreadable, puts the newest good backup back.
    A file that is fine but simply has nobody in it is left alone (you may have cleared it)."""
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as f:
            json.load(f)
        return False
    except (OSError, ValueError):
        pass
    for path in reversed(backup_files()):
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            continue
        if has_players(data):
            try:
                shutil.copyfile(path, DATA_FILE)
            except OSError:
                return False
            print(sp.stamp() + "  tracked.json was missing or unreadable. Restored it from a backup.")
            return True
    return False


class Board:
    """One status message in one channel, with its own list of players.

    players: profile id -> {"name": str, "notify": set of Discord user ids, "custom": bool}
    "custom" is True when the name was typed by hand with /track (it is never auto-updated).
    owner_id: the Discord user this channel belongs to (their roles decide the slot limit).
    limit: how many players may be active (None = no limit). The oldest-added players stay
    active; the rest are LOCKED (shown greyed out, never asked about, never pinged).
    The live activity text of each player is NOT stored here; it is shared by all boards
    (SiegeBot.presence), so a player on two boards is only asked about once.
    """

    def __init__(self, channel_id, message_ids=None):
        self.channel_id = int(channel_id)
        self.message_ids = [int(m) for m in (message_ids or []) if m]   # one message per page
        self.players = {}
        self.render_sigs = {}      # page number -> what that page's message last showed
        self.owner_id = None
        self.limit = None
        self.slot_announced = False     # /setslotlimit has already posted a "slots set" message here
        self.safety_message_id = None   # the green / red 'safe to queue' message
        self.safety_sig = None
        self.safety_posted = 0.0
        self.last_repost = 0.0          # when a held-back board was last deleted and posted again
        self.last_edit = 0.0            # when this board was last edited
        self.last_queue = frozenset()   # who was queuing the last time this board was drawn
        self.guild_id = None            # the server this channel is in
        self.web_token = None           # secret part of this channel's web page link

    def pages(self):
        """The players split into pages of PAGE_SIZE: a list of lists of (profile id, entry)."""
        locked = self.locked_pids()
        items = sorted(self.players.items(), key=lambda it: sort_key(it[0], it[0] in locked))
        return [items[i:i + PAGE_SIZE] for i in range(0, len(items), PAGE_SIZE)] or [[]]

    def locked_pids(self):
        """Players past the limit (the newest ones), as a set of profile ids."""
        if self.limit is None:
            return set()
        # Players the bot owner added ("by_owner") never use up a slot and are never locked.
        counted = [pid for pid, p in self.players.items()
                   if not p.get("by_owner") and pid != ME_PID]
        return set(counted[self.limit:])

    def slots_used(self):
        """How many of this channel's slots are used (players added by the bot owner are free)."""
        return sum(1 for pid, p in self.players.items()
                   if not p.get("by_owner") and pid != ME_PID)

    def active_pids(self):
        """Players inside the limit, oldest first."""
        locked = self.locked_pids()
        return [pid for pid in self.players if pid not in locked]


class NotifyButton(discord.ui.Button):
    """One button per tracked player. Pressing it toggles a queue ping for whoever pressed."""

    def __init__(self, board, pid, name, count, locked=False):
        label = name[:60] + ((" (" + str(count) + ")") if count else "")
        super().__init__(label=label, emoji="\U0001F512" if locked else "\U0001F514",
                         style=(discord.ButtonStyle.primary if count and not locked
                                else discord.ButtonStyle.secondary),
                         custom_id="notify:" + pid, disabled=locked)
        self.board = board
        self.pid = pid

    async def callback(self, interaction):
        await client.toggle_notify(interaction, self.board, self.pid)


WEB_HEADERS = {"Cache-Control": "no-store", "X-Robots-Tag": "noindex",
               "Referrer-Policy": "no-referrer"}

WEB_PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex">
<title>Queue watcher</title>
<style>
:root{color-scheme:dark}
body{margin:0;font-family:system-ui,Segoe UI,Arial,sans-serif;background:#0b0b0d;color:#f4eeee;min-height:100vh}
#top{padding:28px 16px;text-align:center;transition:background .3s}
#top.safe{background:#14532d}
#top.unsafe{background:#7f1d1d}
#top.unknown,#top.paused,#top.empty,#top.blocked{background:#374151}
#title{font-size:clamp(28px,8vw,56px);font-weight:800;margin:0}
#sub{margin:8px 0 0;opacity:.9;min-height:1.2em}
#bell{margin-top:18px;padding:12px 24px;font-size:18px;border-radius:999px;border:2px solid #fff;background:transparent;color:#fff;cursor:pointer}
#bell.on{background:#fff;color:#111}
main{max-width:720px;margin:0 auto;padding:16px}
.card{background:#16161a;border:1px solid #2a2a31;border-radius:14px;padding:14px;margin-bottom:12px}
.card h3{margin:0 0 8px;font-size:16px;opacity:.8}
.row{display:flex;justify-content:space-between;gap:12px;padding:8px 0;border-top:1px solid #23232a}
.row:first-of-type{border-top:0}
.bad{color:#ff8a8a;font-weight:700}
small{opacity:.6}
</style></head><body>
<div id="top" class="unknown"><p id="title">Loading...</p><p id="sub"></p><button id="bell">🔕 Bell: OFF</button></div>
<main id="list"></main>
<main><small>Keep this tab open. Press the bell once to allow sound (browsers need a tap). It rings when someone new starts queuing.</small></main>
<script>
var token = location.pathname.split("/").pop();
var bellOn = false, ctx = null, keep = null, prev = null;
var LABEL = {queue: "🚨 Queuing", lobby: "🚪 In menu", unknown: "❔ Can't see", match: "🎮 In match"};
var TITLE = {safe: "🟢 SAFE TO QUEUE", unsafe: "🔴 NOT SAFE TO QUEUE", unknown: "⚪ CHECKING...", paused: "⚪ TRACKING PAUSED", empty: "⚪ NOBODY TRACKED", blocked: "⚪ SERVER NOT APPROVED"};
var topEl = document.getElementById("top"), titleEl = document.getElementById("title");
var subEl = document.getElementById("sub"), listEl = document.getElementById("list");
var bellEl = document.getElementById("bell");
function paintBell(){
  bellEl.textContent = bellOn ? "🔔 Bell: ON" : "🔕 Bell: OFF";
  bellEl.className = bellOn ? "on" : "";
}
function ring(){
  if(!ctx){ return; }
  var t = ctx.currentTime;
  [0, 0.45, 0.9].forEach(function(d){
    [880, 1760, 2640].forEach(function(f, i){
      var o = ctx.createOscillator(), g = ctx.createGain();
      o.type = "sine"; o.frequency.value = f;
      g.gain.setValueAtTime(0.0001, t + d);
      g.gain.exponentialRampToValueAtTime([0.5, 0.2, 0.1][i], t + d + 0.01);
      g.gain.exponentialRampToValueAtTime(0.0001, t + d + 1.2);
      o.connect(g); g.connect(ctx.destination);
      o.start(t + d); o.stop(t + d + 1.3);
    });
  });
}
function startKeep(){
  if(!ctx || keep){ return; }
  keep = ctx.createOscillator();
  var g = ctx.createGain(); g.gain.value = 0.00001;
  keep.connect(g); g.connect(ctx.destination); keep.start();
}
function stopKeep(){
  if(keep){ try { keep.stop(); } catch(e) {} keep = null; }
}
bellEl.onclick = function(){
  bellOn = !bellOn;
  if(bellOn){
    try {
      ctx = ctx || new (window.AudioContext || window.webkitAudioContext)();
      if(ctx.resume){ ctx.resume(); }
      startKeep(); ring();
    } catch(e) { bellOn = false; }
  } else { stopKeep(); }
  paintBell();
};
function show(state, title, sub){
  topEl.className = state; titleEl.textContent = title; subEl.textContent = sub || ""; document.title = title;
}
function render(data){
  var bad = {}, names = [];
  data.sections.forEach(function(s){
    s.players.forEach(function(p){
      if(p.kind === "queue"){
        bad[s.name + "|" + p.name + "|" + p.kind] = 1;
        names.push(p.name + " (queuing)");
      }
    });
  });
  if(prev !== null && bellOn){
    for(var k in bad){ if(!prev[k]){ ring(); break; } }
  }
  prev = bad;
  show(data.state, TITLE[data.state] || "⚪", data.state === "unsafe" ? names.join(", ") : "");
  listEl.textContent = "";
  data.sections.forEach(function(s){
    var card = document.createElement("div"); card.className = "card";
    var h = document.createElement("h3"); h.textContent = s.name; card.appendChild(h);
    s.players.forEach(function(p){
      var row = document.createElement("div"); row.className = "row";
      var a = document.createElement("span"); a.textContent = p.name;
      var b = document.createElement("span"); b.textContent = LABEL[p.kind] || p.kind;
      if(p.kind === "queue"){ b.className = "bad"; }
      row.appendChild(a); row.appendChild(b); card.appendChild(row);
    });
    listEl.appendChild(card);
  });
}
function poll(){
  fetch("/api/" + token, {cache: "no-store"}).then(function(r){
    if(r.status === 404){ throw new Error("gone"); }
    if(!r.ok){ throw new Error("bad"); }
    return r.json();
  }).then(render).catch(function(e){
    if(e.message === "gone"){ show("unknown", "This link is not valid", "Ask for a new link with /web"); }
    else { show("unknown", "Can't reach the server", "Trying again..."); }
  });
}
paintBell(); poll(); setInterval(poll, 3000);
</script></body></html>"""


def Embed_blocked():
    return discord.Embed(title="\u26AA Server not approved",
                         description="Ask the bot owner to approve this server.",
                         colour=0x808080)


class SiegeTree(app_commands.CommandTree):
    """Blocks every command in a server the bot owner has not approved."""

    async def interaction_check(self, interaction):
        if client.is_owner(interaction.user.id):
            return True
        try:
            await interaction.response.send_message("This is a personal bot. Only its owner can use it.",
                                                    ephemeral=True)
        except discord.HTTPException:
            pass
        return False

    async def on_error(self, interaction, error):
        if isinstance(error, app_commands.CheckFailure):
            return      # already answered in interaction_check
        await super().on_error(interaction, error)


class SiegeBot(discord.Client):
    def __init__(self):
        intents = discord.Intents.default()
        # Seeing new members (for /autorole) needs the "Server Members Intent". It stays off unless
        # MEMBERS_INTENT=on, so the bot can never fail to start because of it.
        intents.members = os.environ.get("MEMBERS_INTENT", "").strip().lower() in (
            "1", "on", "true", "yes")
        super().__init__(intents=intents)
        self.tree = SiegeTree(self)
        self.boards = {}           # channel id -> Board (one status message per channel)
        self.presence = {}           # profile id -> {status, since, checked}, shared by all boards
        self.legacy = []           # old one-embed-per-player messages, deleted once at start
        self.avatars = {}          # profile id -> (picture bytes or None, time fetched)
        self.alert = None          # {"channel_id", "message_id"} of the "ticket expired" alert
        self.stopped_reason = ""   # set when Ubisoft refuses; cleared once ticket.txt changes
        self.waiting_for_ticket = False
        self.wake = None
        self.poll = 5
        self.query_text = sp.GUESSED_QUERY
        self.ubi = None            # (auth, session id, app id)
        self.ticket_mtime = 0.0
        self.last_request = 0.0
        self.synced = False
        self.lock = asyncio.Lock()         # one name check at a time
        self.stop_requested = False        # set by /stop
        self.tasks = set()                 # keeps a running name check from being garbage collected
        self.stats = {}            # profile id -> {"kd", "record", "at"} (ranked season stats)
        self.stats_off_until = 0.0
        self.stats_shape_logged = False
        self.debug_last = {}       # profile id -> last raw presence text logged (DEBUG_PLAYER)
        self.name_cursor = 0       # which player gets the next name check
        self.last_name_check = 0.0
        self.render_task_urgent = False   # the running redraw was started for a queue change
        self.render_task = None    # background board redraw, so Discord rate limits never stall polling
        self.queue_watches = {}    # (channel id, user id) -> {"seen": ...} for /queue
        self.my_player = self.load_my_player()   # {"pid", "channel_id"} or None (see /myplayer)
        self.set_me_pid()
        self.auto_seen = None      # None = my auto queue alert is idle; a dict = it is active
        self.auto_idle_polls = 0   # polls in a row where I was not queuing
        self.server_caps = {}      # approved servers: guild id -> total player cap (None = no cap)
        self.web_owner_token = ""   # secret part of the all-channels web page link
        self.web_runner = None
        self.render_locks = {}     # channel id -> lock, so one board is never redrawn twice at once
        self.autoroles = {}        # guild id -> list of role ids given to new members
        self.announce_channels = {}  # guild id -> announcement channel id (set with /setannounce)
        self.last_discord_backup = 0.0
        # automatic login (only used when UBI_EMAIL and UBI_PASSWORD are set)
        self.email = ""
        self.password = ""
        self.remember = read_remember()   # long-lived remember-me ticket (kept in remember.txt)
        self.last_login = 0.0      # when the last login attempt started
        self.login_ok_at = 0.0     # when the current ticket came from a login (0 = it did not)
        self.login_failures = 0    # failed logins in a row
        self.login_disabled = False
        self.extend_ok = True      # False once Ubisoft refuses to extend the ticket (needs a new one)
        self.login_error = ""

    # ---------- shared player info ----------
    def ensure_status(self, pid):
        if pid not in self.presence:
            self.presence[pid] = {"status": None, "since": time.time(), "checked": None}
        return self.presence[pid]

    def shown_name(self, pid, p):
        """The name as drawn on the board: your own player gets "(you)" after it."""
        return p["name"] + " (you)" if pid == ME_PID else p["name"]

    def status_for(self, pid):
        return self.presence.get(pid) or {"status": None, "since": time.time(), "checked": None}

    def seen_sig(self, pid):
        """The 'last seen' text for a player whose status is unknown ('' for everyone else), so
        the board redraws when that text changes."""
        st = self.status_for(pid)
        return last_seen_text(st) if classify(st["status"]) in ("unknown", "wait") else ""

    def all_pids(self):
        """Every ACTIVE tracked player on every board (locked ones are skipped), each one once,
        in a steady order."""
        seen = {}
        for board in self.boards.values():
            if not self.board_allowed(board):
                continue        # a server the owner has not approved
            for pid in board.active_pids():
                seen.setdefault(pid, None)
        return list(seen)

    # ---------- approved servers ----------
    def home_id(self):
        """The bot owner's Discord user ID (ALERT_USER_ID), or None."""
        value = os.environ.get("ALERT_USER_ID", "").strip()
        return int(value) if value.isdigit() else None

    def guild_ok(self, guild):
        """Is this server approved? Yes if the bot owner owns it or it was approved with /approve."""
        home = self.home_id()
        return guild.id in self.server_caps or (home is not None and guild.owner_id == home)

    def enforcing(self):
        """Server approval only switches on once at least one server is approved, so the owner
        can never lock themselves out."""
        return any(self.guild_ok(g) for g in self.guilds)

    def guild_approved(self, guild_id):
        if guild_id is None or not self.enforcing():
            return True
        if guild_id in self.server_caps:
            return True
        guild = self.get_guild(guild_id)
        return bool(guild and self.guild_ok(guild))

    def board_guild_id(self, board):
        """The server a board's channel is in (worked out once, then remembered)."""
        if board.guild_id is None:
            channel = self.get_channel(board.channel_id)
            gid = getattr(getattr(channel, "guild", None), "id", None)
            if gid:
                board.guild_id = gid
        return board.guild_id

    def board_allowed(self, board):
        gid = self.board_guild_id(board)
        return True if gid is None else self.guild_approved(gid)

    def server_cap(self, guild_id):
        """Personal bot: a server never has a tracking cap (old saved caps are ignored)."""
        return None

    def guild_player_count(self, guild_id):
        return sum(len(b.players) for b in self.boards.values()
                   if self.board_guild_id(b) == guild_id)

    async def leave_guild(self, guild):
        """Forgets a server's boards and leaves it."""
        for channel in guild.channels:
            self.boards.pop(channel.id, None)
            for key in [k for k in self.queue_watches if k[0] == channel.id]:
                self.queue_watches.pop(key, None)
        self.prune_status()
        self.save()
        try:
            await guild.leave()
            print(sp.stamp() + "  Left a server that is not approved.")
        except discord.HTTPException:
            print(sp.stamp() + "  Could not leave a server that is not approved.")

    def name_for(self, pid):
        for board in self.boards.values():
            if pid in board.players:
                return board.players[pid]["name"]
        return "Player " + pid[:8]

    async def refresh_one_name(self):
        """Asks Ubisoft for ONE tracked player's current name (rotating through everyone) and
        updates every board that shows that player, unless the name was typed by hand with
        /track. Returns True if a name changed."""
        if self.ubi is None or self.waiting_for_ticket:
            return False
        pids = [pid for pid in self.all_pids()
                if any(pid in b.players and not b.players[pid].get("custom")
                       for b in self.boards.values())]
        if not pids:
            return False
        self.name_cursor %= len(pids)
        pid = pids[self.name_cursor]
        self.name_cursor += 1
        auth, session_id, app_id = self.ubi
        try:
            new_name = await asyncio.to_thread(sp.fetch_profile_name, pid, auth, session_id, app_id)
        except (sp.AuthError, sp.RetryLater):
            return False       # the normal poll handles ticket problems
        if not new_name:
            return False
        new_name = new_name[:40]
        changed = False
        for board in self.boards.values():
            entry = board.players.get(pid)
            if entry and not entry.get("custom") and entry["name"] != new_name:
                print(sp.stamp() + "  Name changed: " + entry["name"] + " -> " + new_name)
                entry["name"] = new_name
                changed = True
        if changed:
            self.save()
        return changed

    def prune_status(self):
        """Forgets the live status of players no board tracks any more."""
        keep = set(self.all_pids())
        for pid in list(self.presence):
            if pid not in keep:
                del self.presence[pid]
        for pid in list(self.stats):
            if pid not in keep:
                del self.stats[pid]

    def stopped_text(self):
        return self.stopped_reason if self.waiting_for_ticket else ""

    # ---------- slot limits ----------
    async def limit_for_owner(self, board, member=None):
        """How many players this board may track, from its owner's roles. None = no limit.
        member: the owner as a Member if the caller already has them (saves a request).
        If Discord cannot be reached, the board keeps the limit it has."""
        if not limits_enabled() or board.owner_id is None or self.is_owner(board.owner_id):
            return None
        if member is None or getattr(member, "id", None) != board.owner_id \
                or not hasattr(member, "roles"):
            member = None
            try:
                channel = self.get_channel(board.channel_id) or await self.fetch_channel(board.channel_id)
            except discord.HTTPException:
                return board.limit
            guild = getattr(channel, "guild", None)
            if guild is None:
                return board.limit
            try:
                # Always ask Discord (not the cache): without the members intent a cached
                # member's roles can be out of date, and a lost role must lower the limit.
                member = await guild.fetch_member(board.owner_id)
            except discord.NotFound:
                return 0        # the owner left the server: every slot is locked
            except discord.HTTPException:
                return board.limit
        return limit_from_roles({role.id for role in member.roles})

    async def sync_board_limit(self, board, member=None):
        """Re-checks one board's limit now and redraws it if the limit changed."""
        limit = await self.limit_for_owner(board, member)
        if limit != board.limit:
            board.limit = limit
            await self.render_board(board, stopped=self.stopped_text())
            self.wake.set()

    async def refresh_limits(self):
        """Re-checks every board's limit. Returns True if any limit changed."""
        changed = False
        for board in list(self.boards.values()):
            limit = await self.limit_for_owner(board)
            if limit != board.limit:
                print(sp.stamp() + "  Slot limit changed for a channel: "
                      + str(board.limit) + " -> " + str(limit))
                board.limit = limit
                changed = True
        return changed

    async def limit_loop(self):
        """Every few minutes, checks the channel owners' roles so a lost role lowers the limit."""
        await self.wait_until_ready()
        while True:
            await asyncio.sleep(LIMIT_CHECK_GAP)
            try:
                if await self.refresh_limits():
                    await self.render_all()
                    self.wake.set()
            except Exception as e:      # never let this loop die
                print(sp.stamp() + "  Slot limit check failed (" + type(e).__name__ + ").")

    # ---------- the web page (live safe / not safe + bell) ----------
    @staticmethod
    def same_token(a, b):
        return bool(a) and bool(b) and secrets.compare_digest(str(a).encode("utf-8"),
                                                               str(b).encode("utf-8"))

    def find_web_board(self, token):
        for board in self.boards.values():
            if self.same_token(board.web_token, token):
                return board
        return None

    def web_base(self):
        """The public address of the website, or "" when it is not set up yet."""
        value = os.environ.get("WEB_BASE_URL", "").strip().rstrip("/")
        if value:
            return value if value.startswith("http") else "https://" + value
        domain = os.environ.get("RAILWAY_PUBLIC_DOMAIN", "").strip()
        return "https://" + domain if domain else ""

    def web_status(self, boards):
        """What the web page shows: an overall state plus every player's state per channel."""
        if self.waiting_for_ticket:
            return {"state": "paused", "sections": []}
        sections = []
        skipped = False
        for board in boards:
            if not self.board_allowed(board):
                skipped = True
                continue
            snap = self.queue_snapshot(board)
            channel = self.get_channel(board.channel_id)
            name = ("#" + channel.name) if getattr(channel, "name", None) else "channel"
            players = []
            for pid in board.active_pids():
                kind = snap.get(pid)
                if kind is None:
                    kind = "lobby" if classify(self.status_for(pid)["status"]) == "lobby" else "match"
                players.append({"name": board.players[pid]["name"], "kind": kind})
            if players:
                sections.append({"name": name, "players": players})
        kinds = [p["kind"] for s in sections for p in s["players"]]
        if not sections:
            state = "blocked" if skipped else "empty"
        elif any(k == "queue" for k in kinds):
            state = "unsafe"
        else:
            state = "safe"
        return {"state": state, "sections": sections}

    async def web_home(self, request):
        return web.Response(text="Siege queue watcher is running.", headers=WEB_HEADERS)

    async def web_page(self, request):
        return web.Response(text=WEB_PAGE, content_type="text/html", headers=WEB_HEADERS)

    async def web_api(self, request):
        token = request.match_info.get("token", "")
        if self.same_token(self.web_owner_token, token):
            boards = list(self.boards.values())
        else:
            board = self.find_web_board(token)
            if board is None:
                return web.json_response({"error": "not found"}, status=404, headers=WEB_HEADERS)
            boards = [board]
        return web.json_response(self.web_status(boards), headers=WEB_HEADERS)

    async def start_web(self):
        """Starts the small website. On Railway it listens on the PORT Railway gives it."""
        try:
            port = int(os.environ.get("PORT") or os.environ.get("WEB_PORT") or 8080)
        except ValueError:
            port = 8080
        try:
            app = web.Application()
            app.add_routes([web.get("/", self.web_home),
                            web.get("/w/{token}", self.web_page),
                            web.get("/api/{token}", self.web_api)])
            runner = web.AppRunner(app)
            await runner.setup()
            await web.TCPSite(runner, "0.0.0.0", port).start()
            self.web_runner = runner
            print(sp.stamp() + "  Web page is listening on port " + str(port) + ".")
        except Exception as e:      # the bot keeps working even if the website cannot start
            print(sp.stamp() + "  Could not start the web page (" + type(e).__name__ + ").")

    async def send_backup_copy(self, force=False, channel_id=None):
        """Posts tracked.json (every board in every server) in the backup channel.
        Returns (True, "") or (False, the reason it did not post)."""
        value = str(channel_id or os.environ.get("BACKUP_CHANNEL_ID", "")).strip()
        if not value.isdigit():
            return False, ("No backup channel is set. Use /backup with the channel option, "
                           "or set BACKUP_CHANNEL_ID.")
        if not force and time.time() - self.last_discord_backup < 86400:
            return False, ""
        self.save()      # make sure the file on disk is up to date first

        def read():
            with open(DATA_FILE, "rb") as f:
                return f.read()
        try:
            raw = await asyncio.to_thread(read)
            data = json.loads(raw.decode("utf-8"))
        except (OSError, ValueError):
            return False, "I could not read tracked.json."
        if not has_players(data):
            return False, "Nobody is tracked yet, so there is nothing to back up."
        name = "tracked-" + datetime.now().strftime("%Y%m%d-%H%M") + ".json"
        try:
            channel = self.get_channel(int(value)) or await self.fetch_channel(int(value))
            await channel.send(
                "Backup of the tracked list (all servers). To restore it, download the file and "
                "use /restore with it attached. Keep this channel private.",
                file=discord.File(io.BytesIO(raw), filename=name),
                allowed_mentions=discord.AllowedMentions.none())
        except discord.Forbidden:
            return False, ("I need **View Channel, Send Messages and Attach Files** in <#"
                           + value + ">.")
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the backup in the backup channel.")
            return False, "I could not post in that channel. Check the channel ID."
        self.last_discord_backup = time.time()
        return True, ""

    async def backup_loop(self):
        """Every few hours: saves a backup of tracked.json (and posts the daily Discord copy)."""
        await self.wait_until_ready()
        while True:
            try:
                path = await asyncio.to_thread(make_backup)
                if path:
                    print(sp.stamp() + "  Saved a backup of the tracked list.")
                await self.send_backup_copy()
            except Exception as e:      # never let this loop die
                print(sp.stamp() + "  Backup failed (" + type(e).__name__ + ").")
            await asyncio.sleep(BACKUP_EVERY)

    async def reload_from_disk(self):
        """Throws away what is in memory and loads tracked.json again (used by /restore)."""
        self.boards.clear()
        self.presence.clear()
        self.queue_watches.clear()
        self.server_caps.clear()
        self.autoroles.clear()
        self.announce_channels.clear()
        self.legacy = []
        self.load()
        await self.render_all(force=True)
        self.wake.set()

    async def theme_loop(self):
        """Picks a new random board colour every 24 hours (and on the very first start)."""
        await self.wait_until_ready()
        while True:
            try:
                if time.time() - THEME["since"] >= THEME_EVERY:
                    THEME["accent"] = pick_new_accent(THEME["accent"])
                    THEME["since"] = time.time()
                    self.save()
                    print(sp.stamp() + "  Board colour changed.")
                    await self.render_all()
            except Exception as e:      # never let this loop die
                print(sp.stamp() + "  Board colour change failed (" + type(e).__name__ + ").")
            await asyncio.sleep(300)

    # ---------- saving ----------
    def read_players(self, items, board):
        for item in items if isinstance(items, list) else []:
            try:
                pid = str(uuid.UUID(str(item["profile_id"])))
                notify = set()
                for user_id in item.get("notify") or []:
                    try:
                        notify.add(int(user_id))
                    except (ValueError, TypeError):
                        pass
                board.players[pid] = {"name": str(item.get("name") or "Tracked player")[:40],
                                      "notify": notify, "custom": bool(item.get("custom")),
                                      "by_owner": bool(item.get("by_owner"))}
                self.ensure_status(pid)
            except (KeyError, ValueError, TypeError):
                continue

    def add_board(self, ref, players):
        """Registers a board from a saved {"channel_id", "message_id"}; returns it or None."""
        try:
            ids = ref.get("message_ids")
            if not isinstance(ids, list):
                ids = [ref["message_id"]]       # older save files had a single message
            board = Board(ref["channel_id"], ids)
        except (KeyError, ValueError, TypeError, AttributeError):
            return None
        try:
            if ref.get("owner_id"):
                board.owner_id = int(ref["owner_id"])
        except (ValueError, TypeError, AttributeError):
            board.owner_id = None
        try:
            if ref.get("safety_message_id"):
                board.safety_message_id = int(ref["safety_message_id"])
        except (ValueError, TypeError, AttributeError):
            board.safety_message_id = None
        try:
            if ref.get("guild_id"):
                board.guild_id = int(ref["guild_id"])
        except (ValueError, TypeError, AttributeError):
            board.guild_id = None
        board.web_token = str(ref.get("web_token") or "") or None
        board.slot_announced = bool(ref.get("slot_announced"))
        if board.channel_id in self.boards:
            # Two saved boards for one channel (can only happen with old data): keep the first.
            for mid in board.message_ids:
                self.legacy.append({"channel_id": board.channel_id, "message_id": mid})
            return None
        self.read_players(players, board)
        self.boards[board.channel_id] = board
        return board

    def backup_data_file(self):
        """Keeps a dated copy of tracked.json each time the bot starts (the last 5 are kept), so
        a bad save or a wrong DATA_DIR can never wipe the only copy of your tracked players."""
        try:
            if not os.path.exists(DATA_FILE) or os.path.getsize(DATA_FILE) < 3:
                return
            stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
            with open(DATA_FILE, "rb") as src, open(DATA_FILE + "." + stamp + ".bak", "wb") as dst:
                dst.write(src.read())
            old = sorted(n for n in os.listdir(DATA_DIR)
                         if n.startswith("tracked.json.") and n.endswith(".bak"))
            for name in old[:-5]:
                os.remove(os.path.join(DATA_DIR, name))
        except OSError:
            print(sp.stamp() + "  Could not make a backup of tracked.json.")

    def load(self):
        restore_latest_backup_if_needed()
        print(sp.stamp() + "  Data folder: " + DATA_DIR + "  (tracked.json "
              + ("found, " + str(os.path.getsize(DATA_FILE)) + " bytes"
                 if os.path.exists(DATA_FILE) else "NOT found") + ")")
        self.backup_data_file()
        try:
            with open(DATA_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
        except OSError:
            return
        except ValueError:
            print(sp.stamp() + "  tracked.json exists but could not be read. It was backed up as "
                  "tracked.json.*.bak and the bot started empty.")
            return
        migrated = False
        if isinstance(data, dict):
            for ref in data.get("match_messages") or []:      # old "Match detected" messages: deleted once at start-up
                try:
                    self.legacy.append({"channel_id": int(ref["channel_id"]),
                                        "message_id": int(ref["message_id"])})
                except (KeyError, ValueError, TypeError):
                    pass
            saved_roles = data.get("slot_roles")
            if isinstance(saved_roles, dict):
                for rid, slots in saved_roles.items():
                    try:
                        SAVED_SLOT_ROLES[int(rid)] = int(slots)
                    except (ValueError, TypeError):
                        pass
            if isinstance(data.get("web_owner_token"), str):
                self.web_owner_token = data["web_owner_token"]
            saved_theme = data.get("theme")
            if isinstance(saved_theme, dict):
                try:
                    colour = tuple(int(v) for v in saved_theme["accent"])
                    if len(colour) == 3 and all(0 <= v <= 255 for v in colour):
                        THEME["accent"] = colour
                        THEME["since"] = float(saved_theme["since"])
                        if colour not in THEME_PALETTE:
                            THEME["since"] = 0.0     # an old colour (like red): pick a new one at start-up
                except (KeyError, ValueError, TypeError):
                    pass
            saved_autoroles = data.get("autoroles")
            if isinstance(saved_autoroles, dict):
                for gid, ids in saved_autoroles.items():
                    try:
                        self.autoroles[int(gid)] = [int(i) for i in ids]
                    except (ValueError, TypeError):
                        pass
            saved_announce = data.get("announce")
            if isinstance(saved_announce, dict):
                for gid, cid in saved_announce.items():
                    try:
                        self.announce_channels[int(gid)] = int(cid)
                    except (ValueError, TypeError):
                        pass
            saved_servers = data.get("servers")
            if isinstance(saved_servers, dict):
                for gid, slots in saved_servers.items():
                    try:
                        self.server_caps[int(gid)] = int(slots) if slots is not None else None
                    except (ValueError, TypeError):
                        pass
            alert = data.get("alert")
            if isinstance(alert, dict):
                try:
                    self.alert = {"channel_id": int(alert["channel_id"]),
                                  "message_id": int(alert["message_id"])}
                except (KeyError, ValueError, TypeError):
                    self.alert = None
            if isinstance(data.get("boards"), list):
                for item in data["boards"]:
                    if isinstance(item, dict):
                        self.add_board(item, item.get("players"))
            elif isinstance(data.get("board"), dict):
                # Version with ONE shared board: it becomes the first board.
                self.add_board(data["board"], data.get("players"))
                migrated = True
        elif isinstance(data, list):
            # Oldest format: one message per player. The first message becomes a board holding
            # everyone, the rest are deleted when the bot starts.
            first = None
            for item in data:
                try:
                    ref = {"channel_id": int(item["channel_id"]), "message_id": int(item["message_id"])}
                except (KeyError, ValueError, TypeError):
                    continue
                if first is None:
                    first = self.add_board(ref, data)
                else:
                    self.legacy.append(ref)
            migrated = True
        if migrated:
            self.save()

    def save(self):
        data = {"alert": self.alert,
                "servers": {str(g): c for g, c in self.server_caps.items()},
                "theme": {"accent": list(THEME["accent"]), "since": THEME["since"]},
                "web_owner_token": self.web_owner_token,
                "autoroles": {str(g): ids for g, ids in self.autoroles.items() if ids},
                "announce": {str(g): c for g, c in self.announce_channels.items()},
                "slot_roles": {str(rid): slots for rid, slots in SAVED_SLOT_ROLES.items()},
                "boards": [{"channel_id": b.channel_id, "message_ids": b.message_ids,
                            "owner_id": b.owner_id,
                            "safety_message_id": b.safety_message_id,
                            "guild_id": self.board_guild_id(b),
                            "web_token": b.web_token,
                            "slot_announced": b.slot_announced,
                            "players": [{"profile_id": pid, "name": p["name"],
                                         "custom": bool(p.get("custom")),
                                         "by_owner": bool(p.get("by_owner")),
                                         "notify": sorted(p["notify"])}
                                        for pid, p in b.players.items()]}
                           for b in self.boards.values()]}
        try:
            with open(DATA_FILE, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2)
        except OSError:
            print(sp.stamp() + "  Could not save tracked.json (the list will be lost on restart).")

    # ---------- start up ----------
    async def setup_hook(self):
        self.wake = asyncio.Event()
        self.load()
        asyncio.create_task(self.poll_loop())
        asyncio.create_task(self.limit_loop())
        asyncio.create_task(self.stats_loop())
        asyncio.create_task(self.theme_loop())
        asyncio.create_task(self.backup_loop())

    async def sync_commands(self, guild):
        self.tree.copy_global_to(guild=guild)
        try:
            await self.tree.sync(guild=guild)
        except discord.HTTPException as e:
            print(sp.stamp() + "  Could not register the commands in a server (HTTP "
                  + str(e.status) + ").")

    async def on_ready(self):
        if not self.synced:
            self.synced = True
            try:
                # The old name bot registered its commands globally: clear those, so every command
                # shows up only once (the real ones are registered per server just below).
                await self.http.bulk_upsert_global_commands(self.application_id, [])
            except discord.HTTPException:
                print(sp.stamp() + "  Could not clear the old global commands.")
            for guild in self.guilds:
                await self.sync_commands(guild)
            print(sp.stamp() + "  Personal bot " + VERSION + " is online. " + str(len(self.boards)) + " board(s), tracking "
                  + str(len(self.all_pids())) + " player(s).")
            if self.enforcing():
                for g in self.guilds:
                    if not self.guild_approved(g.id):
                        print(sp.stamp() + "  Server NOT approved: " + g.name + " (" + str(g.id)
                              + "). Its commands are blocked. Use /approve or /unapprove.")
            for ref in self.legacy:
                try:
                    channel = self.get_channel(ref["channel_id"]) or await self.fetch_channel(ref["channel_id"])
                    await channel.get_partial_message(ref["message_id"]).delete()
                except discord.HTTPException:
                    pass  # already gone, or no permission: not a problem
            self.legacy = []
            try:
                await self.refresh_limits()
            except Exception as e:
                print(sp.stamp() + "  Slot limit check failed (" + type(e).__name__ + ").")
            await self.render_all(force=True)
            self.wake.set()
            if not self.waiting_for_ticket:
                await self.resolve_alert()

    async def give_autoroles(self, member):
        """Gives a member the server's autoroles (skips bots and members who have not passed
        the server's rules screening yet)."""
        if member.bot or member.pending:
            return
        guild = member.guild
        if not self.guild_approved(guild.id):
            return
        roles = []
        for rid in self.autoroles.get(guild.id, []):
            role = guild.get_role(rid)
            if role is not None and role not in member.roles:
                roles.append(role)
        if not roles:
            return
        try:
            await member.add_roles(*roles, reason="Autorole")
        except discord.HTTPException:
            print(sp.stamp() + "  Could not give an autorole (check Manage Roles and the role order).")

    async def on_member_join(self, member):
        await self.give_autoroles(member)

    async def on_member_update(self, before, after):
        if before.pending and not after.pending:     # they just accepted the server rules
            await self.give_autoroles(after)

    async def on_guild_join(self, guild):
        if self.enforcing() and not self.guild_ok(guild):
            print(sp.stamp() + "  Added to a server that is not approved. Leaving it.")
            await self.leave_guild(guild)
            return
        await self.sync_commands(guild)

    # ---------- the boards ----------
    TEXT_ICON = {"queue": "\U0001F6A8", "lobby": "\U0001F6AA", "match": "\U0001F3AE",
                 "unknown": "\u26AB", "wait": "\u26AB", "locked": "\U0001F512"}

    @staticmethod
    def text_board_line(row):
        """One player as a plain text line (BOARD_STYLE=text), for example
        '🚨 **ooz** · Queuing For Ranked Flex · <5m'."""
        kind = row["kind"]
        icon = SiegeBot.TEXT_ICON.get(kind, "\u26AB")
        name = "**" + row["name"] + "**"
        if kind == "locked":
            return icon + " " + name + " \u00B7 locked"
        if kind in ("unknown", "wait"):
            if row.get("seen_ts") and row.get("seen_kind") in LAST_SEEN_LABEL:
                seen = ("Last seen " + LAST_SEEN_LABEL[row["seen_kind"]]
                        + " <t:" + str(row["seen_ts"]) + ":R>")
            else:
                seen = "Not seen yet"
            return icon + " " + name + " \u00B7 Offline \u00B7 " + seen
        detail = row["big"].title()
        if row.get("round"):
            detail += " \u00B7 round " + row["round"]
        elif row.get("small"):
            detail += " (" + row["small"].title() + ")"
        if kind == "queue":
            detail = "**" + detail + "**"      # queuing stands out
        if kind == "match" and row.get("since_ts"):
            # the exact clock time they got into the match (shown in each viewer's own time zone)
            detail += (" \u00B7 in match since " + ("" if row.get("exact", True) else "at least ")
                       + "<t:" + str(row["since_ts"]) + ":t>")
        elif row.get("since_ts") and row.get("exact", True):
            detail += " \u00B7 since <t:" + str(row["since_ts"]) + ":R>"      # live: "since 3 minutes ago"
        return icon + " " + name + " \u00B7 " + detail

    async def message_parts(self, board, page=0, stopped="", pages=None):
        """Returns (text, picture bytes or None) for one page (one message) of a board."""
        pages = pages or board.pages()
        locked = board.locked_pids()
        rows = []
        for pid, p in pages[page]:
            if pid in locked:
                rows.append({"pid": pid, "name": self.shown_name(pid, p), "kind": "locked", "big": "",
                             "small": "", "seen": ""})
                continue
            st = self.status_for(pid)
            kind = classify(st["status"])
            big, small = activity_lines(st["status"], kind)
            rows.append({"pid": pid, "name": self.shown_name(pid, p), "kind": kind, "big": big, "small": small,
                         "seen": last_seen_text(st) if kind in ("unknown", "wait") else "",
                         "age": kind_age(st),
                         "since_ts": int(st.get("kind_since", st["since"])),
                         "exact": st.get("age_exact", True),
                         "seen_ts": int(st.get("seen_at") or 0), "seen_kind": st.get("seen_kind"),
                         "kd": self.stats.get(pid, {}).get("kd", ""),
                         "round": st.get("round") if kind == "match" else ""})
        lines = []
        if stopped:
            lines.append("\u26D4 **Tracking stopped.** " + stopped)
        if not rows:
            lines.append("Nobody is being tracked. Use /track to add someone.")
        if locked and page == 0:
            lines.append("\U0001F512 " + str(len(locked)) + " player(s) locked: this channel is "
                         "capped to " + str(board.limit) + " slots. Please " + upgrade_text())
        png = None
        if rows and BOARD_STYLE == "text":
            if page == 0:
                lines.append("Last updated <t:" + str(int(time.time())) + ":T>")
            lines.extend(self.text_board_line(r) for r in rows)
        elif rows:
            header = None
            if page == 0:
                header = ("", "", "Updated " + local_time_text(time.time()))
            png = await asyncio.to_thread(build_board_image, rows, self.avatars, header)
        return "\n".join(lines)[:1900], png

    def make_view(self, board, page=0, pages=None):
        """The bell buttons for one page (None when that page has nobody on it)."""
        players = (pages or board.pages())[page]
        if not players:
            return None
        locked = board.locked_pids()
        view = discord.ui.View(timeout=None)
        for pid, p in players:
            view.add_item(NotifyButton(board, pid, p["name"], len(p["notify"]), pid in locked))
        return view

    async def toggle_notify(self, interaction, board, pid):
        entry = board.players.get(pid)
        if not entry or self.boards.get(board.channel_id) is not board:
            await interaction.response.send_message("That player is not tracked any more.",
                                                    ephemeral=True)
            return
        if not self.board_allowed(board):
            await interaction.response.send_message(
                "This server is not approved to use this bot.", ephemeral=True)
            return
        if pid in board.locked_pids():
            await interaction.response.send_message(
                "That slot is locked. Please " + upgrade_text(), ephemeral=True)
            return
        user_id = interaction.user.id
        if user_id in entry["notify"]:
            entry["notify"].discard(user_id)
            reply = "Okay, I won't ping you about " + entry["name"] + " any more."
        elif len(entry["notify"]) >= MAX_NOTIFY:
            await interaction.response.send_message(
                "Too many people are already subscribed to " + entry["name"] + ".", ephemeral=True)
            return
        else:
            entry["notify"].add(user_id)
            reply = ("Okay, I'll ping you when " + entry["name"] + " starts queuing. "
                     "Press the button again to turn it off.")
        self.save()
        await interaction.response.send_message(reply, ephemeral=True)
        await self.render_board(board, stopped=self.stopped_text())

    async def notify_ping(self, board, entry, kind):
        """Pings everyone subscribed to this player on this board. Deletes itself after 30 seconds."""
        if not entry["notify"]:
            return
        users = sorted(entry["notify"])
        what = "is queuing!"
        text = ("\U0001F514 " + " ".join("<@" + str(u) + ">" for u in users)
                + " **" + entry["name"] + "** " + what)
        mentions = discord.AllowedMentions(users=[discord.Object(id=u) for u in users])
        try:
            channel = self.get_channel(board.channel_id) or await self.fetch_channel(board.channel_id)
            await channel.send(text[:1900], allowed_mentions=mentions,
                               delete_after=NOTIFY_DELETE_AFTER)
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the ping.")

    # ---------- /queue safety check ----------
    def queue_snapshot(self, board, owner_view=False):
        """pid -> 'queue' or 'unknown' for the active players on a board. Only somebody who is
        QUEUING makes it unsafe; being in the menu or in a match is safe.
        owner_view=True is for the bot owner's own alerts: only the modes in QUEUE_MODES count
        (default ranked flex), so deathmatch or solo/duo queues are ignored."""
        snap = {}
        for pid in board.active_pids():
            if pid == ME_PID:
                continue          # my own player never makes it "not safe" (I am the one queuing)
            kind = classify(self.status_for(pid)["status"])
            if kind == "queue":
                if owner_view and not mode_ok(self.status_for(pid)["status"]):
                    continue      # queuing, but in a mode I do not care about
                snap[pid] = "queue"
            elif kind in ("unknown", "wait"):
                snap[pid] = "unknown"
        return snap

    def queue_lines(self, board, snap):
        """Returns (lines about who is queuing, names that could not be seen)."""
        def names(kind):
            return [board.players[p]["name"] for p, k in snap.items() if k == kind]
        queuing = names("queue")
        lines = []
        if queuing:
            lines.append("\U0001F6A8 **Queuing:** " + ", ".join(queuing))
        return lines, names("unknown")

    def queue_report(self, boards, with_channels=False, owner_view=False):
        """Lines about everyone queuing on the given boards (empty = all safe)."""
        out = []
        for board in boards:
            lines, _ = self.queue_lines(board, self.queue_snapshot(board, owner_view))
            if lines:
                if with_channels:
                    out.append("<#" + str(board.channel_id) + ">")
                out.extend(lines)
        return out

    def queue_report_all(self, boards, owner_view=False):
        """For /queueall: one line with everyone queuing on any of the boards. No channel names,
        and a person tracked in several channels is listed once."""
        names, seen = [], set()
        for board in boards:
            for pid, kind in self.queue_snapshot(board, owner_view).items():
                if kind == "queue" and pid not in seen:
                    seen.add(pid)
                    names.append(board.players[pid]["name"])
        return ["\U0001F6A8 **Queuing:** " + ", ".join(names)] if names else []

    # ---------- automatic alert: "I am queuing, is anyone else?" ----------
    def load_my_player(self):
        try:
            with open(MYPLAYER_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return {"pid": str(data["pid"]), "channel_id": int(data["channel_id"])}
        except (OSError, ValueError, KeyError, TypeError):
            return None

    def set_me_pid(self):
        global ME_PID
        ME_PID = self.my_player["pid"] if self.my_player else None

    def save_my_player(self):
        self.set_me_pid()
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            if self.my_player is None:
                if os.path.exists(MYPLAYER_FILE):
                    os.remove(MYPLAYER_FILE)
                return
            temp = MYPLAYER_FILE + ".new"
            with open(temp, "w", encoding="utf-8") as f:
                json.dump(self.my_player, f)
            os.replace(temp, MYPLAYER_FILE)
        except OSError:
            print(sp.stamp() + "  Could not save myplayer.json (check DATA_DIR).")

    async def check_my_queue(self):
        """When MY player starts queuing, check everyone else and ping me if anyone is queuing
        too. It switches itself on when I start queuing and off (after 3 polls in a row of not
        queuing) when I stop, so there is nothing to toggle. Skipped while a manual /queueall is
        on, so I never get two pings."""
        me = self.my_player
        owner = os.environ.get("ALERT_USER_ID", "").strip()
        if me is None or not owner.isdigit() or self.waiting_for_ticket:
            return
        owner_id = int(owner)
        if (0, owner_id) in self.queue_watches:
            return
        boards = [b for b in self.boards.values() if self.board_allowed(b)]
        me_queuing = any(me["pid"] in b.active_pids()
                         and classify(self.status_for(me["pid"])["status"]) == "queue"
                         for b in boards)
        if not me_queuing:
            self.auto_idle_polls += 1
            if self.auto_idle_polls >= 3:
                self.auto_seen = None
            return
        self.auto_idle_polls = 0
        if self.auto_seen is None:
            self.auto_seen = {}              # just started queuing: report anyone already queuing
        my_text = self.status_for(me["pid"])["status"]
        others = {}
        for board in boards:
            for pid, kind in self.queue_snapshot(board).items():
                if (kind == "queue" and pid != me["pid"]
                        and same_mode(my_text, self.status_for(pid)["status"])):
                    others[pid] = board.players[pid]["name"]
        fresh = any(pid not in self.auto_seen for pid in others)
        self.auto_seen = {pid: True for pid in others}
        if not fresh:
            return
        mode = queue_mode(my_text)
        text = ("<@" + str(owner_id) + "> \U0001F534 **You are queuing and someone else is too!**\n"
                "\U0001F6A8 **Queuing" + ((" (" + mode.title() + ")") if mode else "") + ":** "
                + ", ".join(others.values()))
        try:
            channel = (self.get_channel(me["channel_id"])
                       or await self.fetch_channel(me["channel_id"]))
            await channel.send(text[:1900], delete_after=60,
                               allowed_mentions=discord.AllowedMentions(
                                   users=[discord.Object(id=owner_id)]))
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the automatic queue warning.")

    async def check_queue_watches(self):
        """Pings people who turned on /queue (or /queueall) when somebody new starts queuing."""
        await self.check_my_queue()
        if not self.queue_watches or self.waiting_for_ticket:
            return
        for key, watch in list(self.queue_watches.items()):
            scope, user_id = key          # scope 0 = every channel (/queueall)
            if scope == 0:
                boards = list(self.boards.values())
            else:
                board = self.boards.get(scope)
                if board is None:
                    self.queue_watches.pop(key, None)
                    continue
                boards = [board]
            boards = [b for b in boards if self.board_allowed(b)]
            owner_view = self.is_owner(user_id)
            bad = {}
            for board in boards:
                for pid, kind in self.queue_snapshot(board, owner_view).items():
                    if kind == "queue":
                        # /queueall counts each person once, however many channels track them
                        bad[(0 if scope == 0 else board.channel_id, pid)] = kind
            fresh = any(k not in watch["seen"] for k in bad)
            watch["seen"] = bad
            if not fresh:
                continue
            lines = (self.queue_report_all(boards, owner_view) if scope == 0
                     else self.queue_report(boards, owner_view=owner_view))
            text = "<@" + str(user_id) + "> \U0001F534 **NOT SAFE TO QUEUE!**\n" + "\n".join(lines)
            mentions = discord.AllowedMentions(users=[discord.Object(id=user_id)])
            try:
                post_id = watch["channel_id"]
                channel = self.get_channel(post_id) or await self.fetch_channel(post_id)
                await channel.send(text[:1900], allowed_mentions=mentions, delete_after=60)
            except discord.HTTPException:
                print(sp.stamp() + "  Could not post the queue warning.")

    # ---------- the safe / not safe embed at the bottom of each channel ----------
    def safety_embed(self, board):
        """Returns (embed, signature). Green = safe to queue, red = not safe (someone is
        queuing), grey = tracking is paused or the server is not approved."""
        if not self.board_allowed(board):
            embed = Embed_blocked()
            return embed, ("blocked",)
        if self.waiting_for_ticket:
            embed = discord.Embed(title="\u26AA Tracking paused",
                                  description="I cannot tell if it is safe to queue right now.",
                                  colour=0x808080)
            return embed, ("paused",)
        lines, _ = self.queue_lines(board, self.queue_snapshot(board))
        if lines:
            embed = discord.Embed(title="\U0001F534 NOT SAFE TO QUEUE",
                                  description="\n".join(lines), colour=0xE02B2B)
        else:
            embed = discord.Embed(title="\U0001F7E2 SAFE TO QUEUE",
                                  description="Nobody is queuing.", colour=0x2ECC71)
        return embed, (embed.title, tuple(lines))

    async def update_safety(self, board, channel):
        """Keeps ONE safe / not safe embed as the last message of the channel. It is edited when
        the answer changes, and deleted and posted again when other messages push it up."""
        if not board.players or not board.active_pids():
            return
        embed, sig = self.safety_embed(board)
        now = time.time()
        mid = board.safety_message_id
        last = getattr(channel, "last_message_id", None)
        pushed_up = bool(mid) and last is not None and int(last) != mid
        if mid and not (pushed_up and now - board.safety_posted >= SAFETY_REPOST_GAP):
            if sig == board.safety_sig:
                return
            try:
                await asyncio.wait_for(
                    channel.get_partial_message(mid).edit(
                        embed=embed, allowed_mentions=discord.AllowedMentions.none()), EDIT_TIMEOUT)
                board.safety_sig = sig
                return
            except asyncio.TimeoutError:
                print(sp.stamp() + "  Discord held back the safe / not safe edit, so it is posted again.")
            except discord.NotFound:
                board.safety_message_id = None
                mid = None
            except discord.HTTPException:
                return
        if mid:
            try:
                await channel.get_partial_message(mid).delete()
            except discord.HTTPException:
                pass  # already gone, or no permission: not a problem
        try:
            message = await channel.send(embed=embed,
                                         allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the safe to queue message.")
            return
        board.safety_message_id = message.id
        board.safety_sig = sig
        board.safety_posted = now
        self.save()

    async def delete_safety(self, channel, board):
        """Deletes a board's safe / not safe embed."""
        mid, board.safety_message_id = board.safety_message_id, None
        board.safety_sig = None
        if mid:
            try:
                await channel.get_partial_message(mid).delete()
            except discord.HTTPException:
                pass  # already gone, or no permission: not a problem

    @staticmethod
    def board_is_tidy(board):
        """True when a board's messages are in order and were posted close together (Discord
        only stacks messages without gaps when they come from the same sender within minutes).
        A message ID encodes its time, so this needs no request to Discord."""
        ids = board.message_ids
        if len(ids) < 2:
            return True
        if ids != sorted(ids):
            return False
        return (ids[-1] - ids[0]) >> 22 < 5 * 60 * 1000   # under 5 minutes apart

    async def delete_board_messages(self, channel, board):
        """Deletes every message of a board (the board is then re-posted from page 1)."""
        for mid in list(board.message_ids):
            try:
                await channel.get_partial_message(mid).delete()
            except discord.HTTPException:
                pass  # already gone, or no permission: not a problem
        board.message_ids = []
        board.render_sigs = {}
        self.save()

    def queue_set(self, board):
        """The active players who are queuing right now. A change here is urgent: the board is
        redrawn at once instead of waiting for the 30 second edit limit."""
        return frozenset(pid for pid in board.active_pids()
                         if classify(self.status_for(pid)["status"]) == "queue")

    async def render_board(self, board, stopped="", force=False):
        """Redraws one board. Only one redraw per board runs at a time, so two parts of the bot
        asking at once (startup, colour change, polling) never edit the same message together,
        which is what triggers Discord's rate limit."""
        lock = self.render_locks.setdefault(board.channel_id, asyncio.Lock())
        async with lock:
            await self._render_board(board, stopped=stopped, force=force)

    async def _render_board(self, board, stopped="", force=False):
        """Brings every message of one board up to date, editing only the ones that changed.
        Posts a new message when there are more pages than messages, deletes spare messages
        when there are fewer, and re-posts a message somebody deleted."""
        if not self.board_allowed(board):
            stopped = "This server is not approved for this bot. Ask the bot owner."
        pages = board.pages()
        locked = board.locked_pids()
        cid = board.channel_id
        no_mentions = discord.AllowedMentions.none()
        try:
            channel = self.get_channel(cid) or await self.fetch_channel(cid)
        except discord.NotFound:
            print(sp.stamp() + "  A status channel is gone. Removing that board; "
                  "use /track in a channel to post a new one.")
            if self.boards.get(cid) is board:
                del self.boards[cid]
                self.prune_status()
                self.save()
            return
        except discord.HTTPException as e:
            print(sp.stamp() + "  Could not reach a status channel (HTTP " + str(e.status) + ").")
            return

        # Keep a board's messages together and in order, so Discord stacks them with no gaps.
        # If a page was added later, one was re-posted on its own, or they are out of order,
        # delete them all and post the whole board again in one go.
        if board.message_ids and (len(board.message_ids) < len(pages)
                                  or not self.board_is_tidy(board)):
            await self.delete_board_messages(channel, board)
            print(sp.stamp() + "  Re-posting a status board so its messages sit together.")

        # Fewer pages than messages (someone was untracked): delete the spare messages.
        while len(board.message_ids) > len(pages):
            mid = board.message_ids.pop()
            board.render_sigs.pop(len(board.message_ids), None)
            try:
                await channel.get_partial_message(mid).delete()
            except discord.HTTPException:
                pass  # already gone, or no permission: not a problem
            self.save()

        queue_now = self.queue_set(board)
        urgent = queue_now != board.last_queue      # somebody started or stopped queuing
        gap_ok = force or urgent or time.time() - board.last_edit >= RENDER_GAP
        edited = False
        if urgent:
            # The red / green message is what matters most, so it goes first.
            await self.update_safety(board, channel)
        for index, page in enumerate(pages):
            sig = (stopped, len(pages), board.limit if locked else None, tuple(THEME["accent"]),
                   tuple((pid, self.shown_name(pid, p), self.status_for(pid)["status"],
                          int(self.status_for(pid)["since"]), len(p["notify"]), pid in locked,
                          ("" if BOARD_STYLE == "text" else self.seen_sig(pid)),
                          ("" if BOARD_STYLE == "text" else kind_age(self.status_for(pid))),
                          self.status_for(pid).get("round"),
                          self.stats.get(pid, {}).get("kd", ""))
                         for pid, p in page),
                   board_summary(board) if index == 0 else "")
            have = index < len(board.message_ids)
            if have and board.render_sigs.get(index) == sig and not force:
                continue
            if have and not gap_ok:
                continue      # changed, but this board was edited a moment ago: next round picks it up
            text, png = await self.message_parts(board, index, stopped, pages)

            def files():
                return [discord.File(io.BytesIO(png), filename="status.png")] if png else []

            view = self.make_view(board, index, pages)
            try:
                if have:
                    try:
                        await asyncio.wait_for(
                            channel.get_partial_message(board.message_ids[index]).edit(
                                content=text, attachments=files(), embeds=[], view=view,
                                allowed_mentions=no_mentions), EDIT_TIMEOUT)
                    except asyncio.TimeoutError:
                        # Discord is holding this edit back (rate limit). Waiting would keep a
                        # queue change off the board, so give up and post a fresh board instead
                        # (posting is not held back).
                        gap = URGENT_REPOST_GAP if urgent else REPOST_GAP
                        if time.time() - board.last_repost >= gap:
                            board.last_repost = time.time()
                            print(sp.stamp() + "  Discord held back an edit, so the board is re-posted.")
                            await self.delete_board_messages(channel, board)
                            await self._render_board(board, stopped=stopped, force=True)
                        else:
                            print(sp.stamp() + "  Discord is still holding back edits. Trying again next round.")
                        return
                    except discord.NotFound:
                        # Somebody deleted a status message: re-post the whole board in order.
                        await self.delete_board_messages(channel, board)
                        print(sp.stamp() + "  A status message was deleted, so the board is re-posted.")
                        await self._render_board(board, stopped=stopped, force=True)
                        return
                else:
                    message = await channel.send(content=text, files=files(), view=view,
                                                 allowed_mentions=no_mentions)
                    board.message_ids.append(message.id)
                    self.save()
                    print(sp.stamp() + "  Posted an extra status message (page " + str(index + 1) + ").")
                board.render_sigs[index] = sig
                edited = True
            except discord.Forbidden:
                print(sp.stamp() + "  No permission to post or edit a status message.")
                if not have:
                    break
            except discord.HTTPException as e:
                print(sp.stamp() + "  Could not update a status message (HTTP " + str(e.status) + ").")
                if not have:
                    break

        if edited:
            board.last_edit = time.time()
            board.last_queue = queue_now
        await self.update_safety(board, channel)

    async def render_all(self, stopped=None, force=False):
        """Refreshes every board (each one only if it changed)."""
        if stopped is None:
            stopped = self.stopped_text()
        boards = sorted(self.boards.values(),
                        key=lambda b: 0 if self.queue_set(b) != b.last_queue else 1)
        for board in boards:
            await self.render_board(board, stopped=stopped, force=force)

    async def render_and_matches(self):
        """Redraws the boards. Runs in the background so Discord's rate limits never hold up
        the Ubisoft polling."""
        try:
            await self.render_all()
        except Exception as e:
            print(sp.stamp() + "  Board update failed (" + type(e).__name__ + ").")

    # ---------- ticket.txt ----------
    def ticket_file_mtime(self):
        try:
            return os.path.getmtime(TICKET_FILE)
        except OSError:
            return 0.0

    def read_ticket(self):
        """Reads ticket.txt and returns (auth, session_id, app_id), or None if it is empty,
        still the placeholder, or unreadable. Never prints the ticket."""
        try:
            with open(TICKET_FILE, "r", encoding="utf-8") as f:
                auth = f.read().strip()
        except OSError:
            return None
        if not auth or "PASTE_TICKET_HERE" in auth or not auth.startswith("Ubi_v1 t="):
            return None
        info = sp.ticket_info(auth)
        session_id = str(info.get("sid") or "")
        app_id = str(info.get("aid") or "")
        if not session_id or not app_id:
            return None
        return auth, session_id, app_id

    def ensure_ticket_file(self, seed_auth):
        """Creates ticket.txt, and refreshes it when UBI_AUTHORIZATION has been CHANGED.

        A short fingerprint of the last UBI_AUTHORIZATION used is kept in ticket_seed.txt (the
        ticket itself is never copied there), so a restart with the same old value never
        overwrites a ticket you pasted into ticket.txt by hand."""
        seed_ok = bool(seed_auth) and seed_auth.startswith("Ubi_v1 t=") and "PASTE_TICKET_HERE" not in seed_auth
        digest = hashlib.sha256(seed_auth.encode("utf-8")).hexdigest() if seed_ok else ""
        try:
            with open(SEED_FILE, "r", encoding="utf-8") as f:
                last = f.read().strip()
        except OSError:
            last = ""
        have_file = os.path.exists(TICKET_FILE)
        try:
            if have_file and (not seed_ok or digest == last):
                return
            if have_file and not last:
                # First start with this feature: remember the variable, keep the file as it is.
                with open(SEED_FILE, "w", encoding="utf-8") as f:
                    f.write(digest)
                return
            with open(TICKET_FILE, "w", encoding="utf-8") as f:
                f.write(seed_auth if seed_ok else "Ubi_v1 t=PASTE_TICKET_HERE")
            if seed_ok:
                with open(SEED_FILE, "w", encoding="utf-8") as f:
                    f.write(digest)
                print(sp.stamp() + "  Saved the ticket from UBI_AUTHORIZATION into ticket.txt.")
        except OSError:
            print(sp.stamp() + "  Could not create ticket.txt. Create it by hand next to siege_bot.py.")

    # ---------- the "ticket expired" alert ----------
    async def send_alert(self, reason):
        if self.alert or not self.boards:
            return  # already alerted, or there is no channel to post in yet
        first = next(iter(self.boards.values()))
        user_id = os.environ.get("ALERT_USER_ID", "").strip()
        ping = "<@" + user_id + "> " if user_id.isdigit() else ""
        mentions = (discord.AllowedMentions(users=[discord.Object(id=int(user_id))])
                    if user_id.isdigit() else discord.AllowedMentions.none())
        if self.can_auto_login():
            tail = (" Tracking is paused; the bot will try the automatic login again by itself. "
                    "If it keeps failing, check UBI_EMAIL / UBI_PASSWORD.")
        else:
            if user_id.isdigit():
                tail = (" Tracking is paused until you put in a new one: use the **/ticket** "
                        "command here in Discord (no redeploy needed).")
            else:
                tail = (" Tracking is paused until you put in a new one (change UBI_AUTHORIZATION "
                        "and redeploy, or set ALERT_USER_ID to turn on the /ticket command).")
        text = ping + "\u26A0\uFE0F **Siege tracker needs a fresh ticket.** " + reason + tail
        try:
            channel = self.get_channel(first.channel_id) or await self.fetch_channel(first.channel_id)
            message = await channel.send(text[:1900], allowed_mentions=mentions)
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the ticket alert.")
            return
        self.alert = {"channel_id": message.channel.id, "message_id": message.id}
        self.save()

    async def resolve_alert(self):
        if not self.alert:
            return
        ref, self.alert = self.alert, None
        self.save()
        try:
            channel = self.get_channel(ref["channel_id"]) or await self.fetch_channel(ref["channel_id"])
            await channel.get_partial_message(ref["message_id"]).edit(
                content="\u2705 Siege tracker has a working ticket again.",
                allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            pass  # message already gone: not a problem

    # ---------- automatic login ----------
    def has_credentials(self):
        return bool(self.email and self.password)

    def can_auto_login(self):
        if self.login_disabled and not (self.ubi is not None and self.extend_ok):
            return False
        return (self.has_credentials() or bool(self.remember)
                or (self.ubi is not None and self.extend_ok))

    def save_ticket_file(self, auth):
        """Writes a renewed ticket into ticket.txt, so a restart keeps using it."""
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            temp = TICKET_FILE + ".new"
            with open(temp, "w", encoding="utf-8") as f:
                f.write(auth)
            os.replace(temp, TICKET_FILE)
            self.ticket_mtime = self.ticket_file_mtime()
        except OSError:
            print(sp.stamp() + "  Could not save the renewed ticket to ticket.txt.")

    def login_app_id(self):
        """UBI_APP_ID, else the app ID inside the current ticket, else the Siege PC app ID."""
        return (os.environ.get("UBI_APP_ID", "").strip()
                or (self.ubi[2] if self.ubi else "") or sp.SIEGE_PC_APP_ID)

    def register_login_failure(self, why):
        self.login_failures += 1
        self.login_error = why
        if self.login_failures >= MAX_LOGIN_FAILURES:
            self.login_disabled = True
            print(sp.stamp() + "  Automatic login switched off after " + str(self.login_failures)
                  + " failed attempts in a row. Check UBI_EMAIL, UBI_PASSWORD and UBI_APP_ID, "
                  "then restart the bot (or paste a ticket into ticket.txt).")

    async def auto_login(self):
        """Gets a fresh ticket: first with the remember-me ticket (if there is one), then with
        email + password. Returns True if self.ubi now holds a fresh ticket.
        Never starts a login less than RELOGIN_GAP seconds after the previous one."""
        if not self.can_auto_login():
            return False
        if time.time() - self.last_login < RELOGIN_GAP:
            return False
        self.last_login = time.time()
        app_id = self.login_app_id()
        auth = session_id = None
        problem = None
        ext_problem = None
        if self.ubi is not None and self.extend_ok:
            try:
                auth, session_id = await asyncio.to_thread(ubi_extend, *self.ubi)
                self.ubi = (auth, session_id, self.ubi[2])
                self.save_ticket_file(auth)
                self.login_error = ""
                print(sp.stamp() + "  Extended the current ticket (no password needed).")
                return True
            except LoginProblem as e:
                auth = session_id = None
                ext_problem = e
                print(sp.stamp() + "  Ticket extension failed: " + e.message)
                if e.refused:
                    self.extend_ok = False     # this ticket is dead; wait for a new one
        if self.remember:
            try:
                auth, session_id, rm = await asyncio.to_thread(ubi_renew, self.remember, app_id)
                if rm and rm != self.remember:
                    self.remember = rm
                    save_remember(rm)
                print(sp.stamp() + "  Renewed the ticket with the remember-me ticket.")
            except LoginProblem as e:
                problem = e
                auth = session_id = None
                print(sp.stamp() + "  Remember-me renewal failed: " + e.message)
                if e.refused:
                    # Ubisoft says this remember-me ticket (or its format) is no good: stop trying it,
                    # so the message that reaches you is about the REAL problem.
                    self.remember = ""
                    save_remember("")
        if auth is None and self.has_credentials():
            try:
                auth, session_id, rm = await asyncio.to_thread(
                    ubi_login, self.email, self.password, app_id)
                problem = None
                if rm:
                    self.remember = rm
                    save_remember(rm)
            except LoginProblem as e:
                problem = e
        if auth is None and problem is None and ext_problem is not None:
            # Only the extension was possible and it failed: nothing counts as a failed login.
            self.login_error = ext_problem.message
            if not ext_problem.refused:
                self.last_login = time.time() - RELOGIN_GAP + NETWORK_RETRY_GAP
            return False
        if auth is None:
            e = problem or LoginProblem("No login method available.")
            print(sp.stamp() + "  Automatic login failed: " + e.message)
            full = e.message
            if ext_problem is not None:
                full = "Extending the ticket failed: " + ext_problem.message + " | " + e.message
            self.login_error = full
            if e.refused:
                self.register_login_failure(full)
            else:
                # Only a network/Ubisoft-busy problem: try again sooner, and do not count it.
                self.last_login = time.time() - RELOGIN_GAP + NETWORK_RETRY_GAP
            return False
        self.ubi = (auth, session_id, app_id)
        self.login_ok_at = time.time()
        self.login_error = ""
        print(sp.stamp() + "  Got a fresh ticket automatically.")
        return True

    def refusal_reason(self):
        """The 'Tracking stopped' text after Ubisoft refuses a ticket. When automatic login is set
        up, it also says what went wrong with the login, so you do not need the server logs."""
        text = "Ubisoft refused the ticket (401/403). It may have expired."
        if self.can_auto_login() or self.has_credentials():
            if self.login_error:
                text += " Automatic login problem: " + self.login_error
            elif self.login_disabled:
                text += " Automatic login is switched off."
        return text

    # ---------- the Ubisoft polling ----------
    async def stop_all(self, reason):
        self.stopped_reason = reason
        self.waiting_for_ticket = True
        if self.can_auto_login():
            hint = "Trying the automatic login again soon, or paste a fresh ticket into ticket.txt."
        else:
            hint = "Paste a fresh ticket with /ticket (or into ticket.txt) and save it."
        print(sp.stamp() + "  " + reason + " " + hint)
        await self.render_all(stopped=reason + " " + hint)
        await self.send_alert(reason)

    async def resume(self, message):
        """Called when a working ticket is back (from a login or from ticket.txt)."""
        self.waiting_for_ticket = False
        self.stopped_reason = ""
        print(sp.stamp() + "  " + message)
        await self.render_all()
        await self.resolve_alert()

    def is_owner(self, user_id):
        """Only the person whose Discord user ID is in ALERT_USER_ID may use /ticket."""
        owner = os.environ.get("ALERT_USER_ID", "").strip()
        return owner.isdigit() and int(owner) == int(user_id)

    async def apply_new_ticket(self, user_id, raw):
        """Saves a pasted ticket to ticket.txt and switches to it. Returns a reply for the user.
        The reply never contains any part of the ticket, and nothing is printed or posted."""
        if not self.is_owner(user_id):
            return "Only the bot owner can do this."
        auth, session_id, app_id, problem = normalize_ticket(raw)
        if problem:
            return problem
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            temp = TICKET_FILE + ".new"
            with open(temp, "w", encoding="utf-8") as f:
                f.write(auth)
            os.replace(temp, TICKET_FILE)
        except OSError:
            return ("I could not save ticket.txt (check DATA_DIR). The ticket is NOT in use. "
                    "Nothing was changed.")
        self.ubi = (auth, session_id, app_id)
        self.ticket_mtime = self.ticket_file_mtime()
        self.login_ok_at = 0.0
        self.extend_ok = True
        self.last_login = 0.0      # so the first extension can run right away
        if self.waiting_for_ticket:
            await self.resume("New ticket pasted with /ticket. Resuming.")
        else:
            print(sp.stamp() + "  New ticket pasted with /ticket. Using it from the next round.")
            self.wake.set()
        return "Saved. The bot is using the new ticket now."

    async def stats_loop(self):
        """Looks up each tracked player's ranked K/D now and then (slow, separate from the queue
        polling). If Ubisoft refuses, K/D is simply not shown; the queue tracking is not affected."""
        await self.wait_until_ready()
        if os.environ.get("STATS_ON", "").strip().lower() not in ("1", "on", "true", "yes"):
            return          # K/D never worked with this ticket, so it is off unless STATS_ON=1
        while True:
            await asyncio.sleep(20)
            try:
                if (self.ubi is None or self.waiting_for_ticket
                        or time.time() < self.stats_off_until):
                    continue
                now = time.time()
                due = [pid for pid in self.all_pids()
                       if now - self.stats.get(pid, {}).get("at", 0) >= STATS_EVERY]
                if not due:
                    continue
                batch = due[:STATS_BATCH]
                auth, session_id, app_id = self.ubi
                my_id = str(sp.ticket_info(auth).get("sub") or "")
                tries = [(auth, session_id, app_id, "your ticket")]
                swapped = await asyncio.to_thread(exchange_ticket, auth, session_id, MAIN_AUTH_APP_ID)
                if swapped:
                    tries.append((swapped[0], swapped[1], MAIN_AUTH_APP_ID, "swapped ticket"))
                payload = None
                refusal = None
                try:
                    for a, sid, app, label in tries:
                        try:
                            payload = await asyncio.to_thread(fetch_stats, batch, a, sid, app, my_id)
                        except StatsRefused as e:
                            if e.permanent:
                                raise
                            refusal = StatsRefused(label + ": " + str(e))
                            continue
                        refusal = None
                        if payload is not None:
                            break
                    if refusal is not None:
                        raise refusal
                except StatsRefused as e:
                    if e.permanent:
                        self.stats_off_until = time.time() + 10 ** 9
                        print(sp.stamp() + "  K/D lookup was blocked by Ubisoft's filter (" + str(e)
                              + "). K/D is switched off until the bot restarts.")
                    else:
                        self.stats_off_until = time.time() + 1800
                        print(sp.stamp() + "  K/D lookup refused (" + str(e)[:160]
                              + "). Trying again in 30 minutes.")
                    continue
                if payload is None:
                    self.stats_off_until = time.time() + 120
                    continue
                found = await asyncio.to_thread(parse_kd, payload, batch)
                if not found and not self.stats_shape_logged:
                    self.stats_shape_logged = True
                    print(sp.stamp() + "  K/D reply not recognised. First part of it: "
                          + json.dumps(payload)[:1500])
                changed = False
                for pid in batch:
                    old = self.stats.get(pid, {}).get("kd", "")
                    entry = found.get(pid) or {"kd": "", "record": ""}
                    self.stats[pid] = {"kd": entry["kd"], "record": entry["record"], "at": time.time()}
                    changed = changed or entry["kd"] != old
                if found and not getattr(self, "stats_ok_logged", False):
                    self.stats_ok_logged = True
                    print(sp.stamp() + "  K/D lookup works (" + str(len(found)) + " player(s) read).")
                if changed:
                    await self.render_all()
                await asyncio.sleep(2)
            except Exception as e:      # never let this loop die
                print(sp.stamp() + "  K/D loop problem (" + type(e).__name__ + ").")
                await asyncio.sleep(60)

    async def poll_loop(self):
        await self.wait_until_ready()
        wait_next = 1
        fail_wait = self.poll
        if self.ubi is None and self.can_auto_login():
            # No usable ticket in ticket.txt: get one by renewing or logging in.
            if not await self.auto_login():
                await self.stop_all("Automatic login failed: "
                                    + (self.login_error or "unknown problem"))
        while True:
            try:
                await asyncio.wait_for(self.wake.wait(), timeout=wait_next)
            except asyncio.TimeoutError:
                pass
            self.wake.clear()

            if self.waiting_for_ticket:
                wait_next = TICKET_CHECK_GAP
                if await self.auto_login():
                    await self.resume("Working ticket from the automatic login. Resuming.")
                else:
                    mtime = self.ticket_file_mtime()
                    if mtime <= self.ticket_mtime:
                        continue  # ticket.txt has not changed yet
                    self.ticket_mtime = mtime
                    fresh = self.read_ticket()
                    if not fresh:
                        continue  # changed but still empty/placeholder/unreadable
                    self.ubi = fresh
                    self.login_ok_at = 0.0
                    self.extend_ok = True
                    await self.resume("New ticket found in ticket.txt. Resuming.")

            wait_next = self.poll
            # Renew the ticket on schedule even when nobody is tracked yet (otherwise an empty
            # bot never renews, and the ticket in ticket.txt just expires).
            if (self.can_auto_login() and not self.waiting_for_ticket
                    and time.time() - max(self.login_ok_at, self.last_login) > RENEW_EVERY):
                await self.auto_login()
            ids = self.all_pids()      # every active player on every board, each one once
            if not ids or self.ubi is None:
                continue
            gap = MIN_GAP - (time.time() - self.last_request)
            if gap > 0:
                await asyncio.sleep(gap)
            self.last_request = time.time()

            ids = self.all_pids()      # the boards may have changed while waiting
            if not ids:
                continue
            for pid in ids:
                self.ensure_status(pid)   # a player who was just unlocked needs a status entry
            # Renew the ticket before it expires, so it never runs out in the middle of a round.
            if (self.can_auto_login() and time.time() - max(self.login_ok_at, self.last_login) > RENEW_EVERY):
                await self.auto_login()
            auth, session_id, app_id = self.ubi
            try:
                payload = await asyncio.to_thread(fetch_batched, ids, auth, session_id, app_id,
                                                  self.query_text)
            except sp.AuthError:
                if self.login_ok_at and time.time() - self.login_ok_at < EARLY_REFUSAL:
                    # A ticket we just got from a login was refused straight away.
                    self.register_login_failure("Ubisoft refused a ticket from a fresh login "
                                                "(check UBI_APP_ID).")
                if await self.auto_login():
                    wait_next = 1      # try again right away with the new ticket
                    continue
                await self.stop_all(self.refusal_reason())
                continue
            except SystemExit:
                await self.stop_all("Ubisoft's filter blocked the request.")
                continue
            except RuntimeError as e:
                print(sp.stamp() + "  Unexpected reply from Ubisoft (" + str(e)[:80]
                      + "). Will try again next round.")
                continue
            except sp.RetryLater as e:
                wait_next = e.wait or fail_wait
                fail_wait = min(fail_wait * 2, 600)
                print(sp.stamp() + "  Ubisoft is busy or unreachable. Trying again in "
                      + str(wait_next) + "s.")
                continue
            fail_wait = self.poll
            self.login_failures = 0    # this ticket works

            problem = sp.graphql_error(payload)
            if problem:
                print(sp.stamp() + "  Ubisoft rejected the query (" + problem[:400]
                      + "). Will try again next round.")
                continue

            # DEBUG: log the raw presence data whenever it changes for the players in DEBUG_PLAYER
            debug_names = {n.strip().lower() for n in os.environ.get("DEBUG_PLAYER", "").split(",") if n.strip()}
            if debug_names:
                for pid in ids:
                    pname = self.name_for(pid)
                    if pname.lower() not in debug_names:
                        continue
                    user = sp.find_user(payload, pid)
                    raw = json.dumps(user, sort_keys=True) if user else "NO USER IN REPLY"
                    if raw != self.debug_last.get(pid):
                        self.debug_last[pid] = raw
                        print(sp.stamp() + "  RAW " + pname + ": " + raw[:2000])

            now = time.time()
            pings = []   # (profile id, "queue")
            for pid in ids:
                st = self.presence.get(pid)
                if st is None:
                    continue  # removed while the request was running
                status = sp.describe_state(sp.pick_status(payload, pid, sp.SIEGE_SPACE_IDS))
                if status != st["status"]:
                    new_kind = classify(status)
                    # Unknown/waiting never counts as a real state, so a brief "unknown"
                    # between a match and the menu does not hide the ping.
                    if new_kind not in ("unknown", "wait"):
                        prev_kind = st.get("last_kind")
                        if prev_kind is not None:
                            if new_kind == "queue" and prev_kind != "queue":
                                pings.append((pid, "queue"))
                        if prev_kind != new_kind:
                            st["kind_since"] = now
                            st["age_exact"] = prev_kind is not None   # first look since start-up = "at least"
                        st["last_kind"] = new_kind
                    st["status"] = status
                    st["since"] = now
                    print(sp.stamp() + "  " + self.name_for(pid) + ": " + status)
                if classify(status) not in ("unknown", "wait"):
                    st["seen_at"] = now
                    st["seen_kind"] = classify(status)
                # The round number: looked for anywhere in this player's presence data, because
                # the status text itself no longer always includes it.
                user = sp.find_user(payload, pid)
                found_round = (re.search(r"round\s*(\d+)\s*/\s*(\d+)", json.dumps(user), re.I)
                               if user else None)
                st["round"] = (found_round.group(1) + "/" + found_round.group(2)
                               if found_round else None)
                st["checked"] = now
            # Redraw the boards in the background so Discord rate limits cannot stall polling.
            # If somebody just started or stopped queuing, a slow normal redraw that is still
            # running is cancelled so it can never hold that change back.
            urgent = any(self.queue_set(b) != b.last_queue for b in self.boards.values())
            running = self.render_task is not None and not self.render_task.done()
            if running and urgent and not self.render_task_urgent:
                self.render_task.cancel()
                running = False
            if not running:
                self.render_task_urgent = urgent
                self.render_task = asyncio.create_task(self.render_and_matches())
            # Alerts first: they are new messages (never held back like edits).
            for pid, kind in pings:
                for board in list(self.boards.values()):
                    entry = board.players.get(pid)
                    if entry and pid not in board.locked_pids() and self.board_allowed(board):
                        await self.notify_ping(board, entry, kind)
            await self.check_queue_watches()
            # Name changes last (it is an extra Ubisoft request): one player is rechecked every
            # NAME_CHECK_GAP seconds.
            if time.time() - self.last_name_check >= NAME_CHECK_GAP:
                self.last_name_check = time.time()
                await self.refresh_one_name()
                self.last_request = time.time()


def fetch_batched(ids, auth, session_id, app_id, query_text):
    """Asks Ubisoft about every player, QUERY_BATCH at a time, and joins the replies into one
    payload. If any batch comes back with an error, that reply is returned so the caller reports it."""
    users = []
    for i in range(0, len(ids), QUERY_BATCH):
        payload = sp.fetch_query(ids[i:i + QUERY_BATCH], auth, session_id, app_id, query_text)
        if sp.graphql_error(payload):
            return payload
        users.extend((sp.first_operation(payload).get("data") or {}).get("users") or [])
        if i + QUERY_BATCH < len(ids):
            time.sleep(1)      # runs in a worker thread: a short pause between the batches
    return {"data": {"users": users}}


client = SiegeBot()


# ---------- the slash commands (each one works on the channel you type it in) ----------
@client.tree.command(name="track", description="Track a Rainbow Six Siege player's status in this channel")
@app_commands.describe(player="The player's Ubisoft username, or their profile ID (a UUID)",
                       name="Name to show (optional; the username is used if left blank)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def track(interaction: discord.Interaction, player: str, name: Optional[str] = None):
    text = player.strip()
    pid = None
    looked_up_name = ""
    try:
        pid = str(uuid.UUID(text))
    except ValueError:
        pass

    if client.stopped_reason:
        await interaction.response.send_message(
            "Tracking is paused: " + client.stopped_reason
            + " The owner can paste a fresh ticket with /ticket (or into ticket.txt); this will "
            "start working on its own.",
            ephemeral=True)
        return
    if interaction.channel is None:
        await interaction.response.send_message("I cannot see this channel.", ephemeral=True)
        return

    await interaction.response.defer(ephemeral=True)

    channel_id = interaction.channel.id
    user_is_owner = client.is_owner(interaction.user.id)

    # Slot limit: checked first, so a full channel is told so before any Ubisoft lookup.
    board = client.boards.get(channel_id)
    if board is not None:
        if board.owner_id is None and not user_is_owner:
            board.owner_id = interaction.user.id     # first person to use /track here owns it
            client.save()
        await client.sync_board_limit(board, interaction.user)
        limit = board.limit
    elif limits_enabled() and not user_is_owner:
        limit = limit_from_roles({role.id for role in getattr(interaction.user, "roles", [])})
    else:
        limit = None
    used = board.slots_used() if board else 0
    # Bot owner override: in someone else's limited channel the owner can still add players.
    # They do not use up that person's slots, and the channel is told the owner added them.
    owner_override = bool(user_is_owner and board is not None and limit is not None
                          and board.owner_id not in (None, interaction.user.id))
    if owner_override:
        limit = None
    if limit is not None and used >= limit:
        await interaction.followup.send(slot_notice(used, limit), ephemeral=True)
        return
    cap = client.server_cap(interaction.guild_id)
    if cap is not None and not owner_override \
            and client.guild_player_count(interaction.guild_id) >= cap:
        await interaction.followup.send(
            "This server has used all " + str(cap) + " of its tracking slots (added up over all "
            "its channels). Ask the bot owner for more.", ephemeral=True)
        return

    if pid is None:
        # Not a profile ID, so treat it as a username and try to look it up.
        if not text or client.ubi is None:
            await interaction.followup.send(
                "I need a Ubisoft username or a profile ID, and a working ticket.", ephemeral=True)
            return
        found = None
        refused = False
        for attempt in range(2):
            try:
                found = await asyncio.to_thread(lookup_name_any_ticket, text, client.ubi)
                refused = False
                break
            except sp.AuthError:
                refused = True
                # The ticket may simply be expired: renew it once and try again.
                if attempt == 0 and await client.auto_login():
                    continue
                break
            except sp.RetryLater:
                await interaction.followup.send("Ubisoft is busy right now. Try again shortly.",
                                                ephemeral=True)
                return
        if refused:
            await interaction.followup.send(
                "Ubisoft refused the name lookup (401/403). The ticket may have expired, or this "
                "route may not be allowed with it. You can still use the profile ID instead.",
                ephemeral=True)
            return
        if not found:
            await interaction.followup.send(
                "I could not find a player called \"" + text[:40] + "\". Check the spelling, or use "
                "the profile ID instead (the name lookup is untested and may not work).",
                ephemeral=True)
            return
        pid, looked_up_name = found

    board = client.boards.get(channel_id)
    if board and pid in board.players:
        await interaction.followup.send("That player is already tracked in this channel.",
                                        ephemeral=True)
        return
    if board and len(board.players) >= MAX_PLAYERS:
        await interaction.followup.send(
            "This channel's status board is full (" + str(MAX_PLAYERS) + " players, " + str(MAX_PAGES)
            + " messages of " + str(PAGE_SIZE) + "). Use another channel for more.", ephemeral=True)
        return

    display = (name or "").strip()[:40] or looked_up_name[:40]
    if not display:
        # Reuse a name already known from another channel before asking Ubisoft.
        for other in client.boards.values():
            if pid in other.players:
                display = other.players[pid]["name"]
                break
    if not display and client.ubi:
        auth, session_id, app_id = client.ubi
        try:
            looked_up = await asyncio.to_thread(sp.fetch_profile_name, pid, auth, session_id, app_id)
            if looked_up:
                display = looked_up[:40]
        except (sp.AuthError, sp.RetryLater):
            pass  # not fatal here: fall through to the "Player xxxxxxxx" fallback below
    display = display or ("Player " + pid[:8])
    client.ensure_status(pid)
    # "custom" = you typed the name yourself, so it is never replaced by the automatic name updates.
    entry = {"name": display, "notify": set(), "custom": bool((name or "").strip()),
             "by_owner": owner_override}

    if board is None:
        # First player in this channel: post this channel's own status message.
        new_board = Board(channel_id)
        new_board.owner_id = interaction.user.id
        new_board.limit = limit
        new_board.guild_id = interaction.guild_id
        new_board.players[pid] = entry
        try:
            msg_text, png = await client.message_parts(new_board, 0)
            message = await interaction.channel.send(
                content=msg_text, view=client.make_view(new_board, 0),
                files=[discord.File(io.BytesIO(png), filename="status.png")] if png else [],
                allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            client.prune_status()
            await interaction.followup.send(
                "I could not post here. Check that the bot has View Channel, Send Messages and "
                "Attach Files in this channel.", ephemeral=True)
            return
        new_board.message_ids = [message.id]
        client.boards[channel_id] = new_board
        client.save()
        client.wake.set()
        await interaction.followup.send(
            "Tracking " + display + " in this channel. The status will update about every "
            + str(client.poll) + " seconds.", ephemeral=True)
        return

    board.players[pid] = entry
    client.save()
    client.wake.set()
    if owner_override:
        await announce_owner_added(interaction.channel, board, [display])
        await interaction.followup.send(
            "Owner has added " + display + " for <@" + str(board.owner_id) + ">. It does not use "
            "up one of their slots.", ephemeral=True)
        await client.render_board(board)      # after the answer: a slow Discord must not hold it up
        return
    note = ""
    if board.limit is not None:
        note = " (" + str(min(board.slots_used(), board.limit)) + "/" + str(board.limit) + " slots used)"
    await interaction.followup.send(
        "Added " + display + " to the status message in <#" + str(channel_id) + ">." + note,
        ephemeral=True)
    await client.render_board(board)          # after the answer: a slow Discord must not hold it up


async def announce_owner_added(channel, board, names):
    """A short public note in the channel (no pings): the bot owner added players for the
    channel's owner, and they do not use any of that person's slots."""
    who = ("<@" + str(board.owner_id) + ">") if board.owner_id else "this channel"
    text = ("\U0001F451 The bot owner added **" + ", ".join(names)[:300] + "** for " + who
            + ". This does not use up any of your slots.")
    try:
        await channel.send(text, allowed_mentions=discord.AllowedMentions.none())
    except discord.HTTPException:
        pass  # no permission to post a note: the player was still added


def find_tracked(board, text):
    """Finds a player on one board by profile ID or name."""
    if board is None:
        return None
    text = text.strip().lower()
    for pid, entry in board.players.items():
        if pid == text or entry["name"].lower() == text:
            return pid
    return None


async def tracked_name_choices(interaction: discord.Interaction, current: str):
    board = client.boards.get(interaction.channel_id)
    if board is None:
        return []
    current = current.strip().lower()
    matches = [(pid, p) for pid, p in board.players.items() if current in p["name"].lower()]
    return [app_commands.Choice(name=p["name"][:100], value=pid) for pid, p in matches[:25]]


@client.tree.command(name="trackall",
                     description="Track many players at once (put commas between the names)")
@app_commands.describe(players="Usernames or profile IDs with commas between, like: Satex.,Beaulo,Skyte-.KingGeorge")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def trackall(interaction: discord.Interaction, players: str):
    names = []
    for part in players.split(","):
        part = part.strip()
        if part and part.lower() not in [n.lower() for n in names]:
            names.append(part)
    if not names:
        await interaction.response.send_message(
            "Type at least one name, with commas between them, like: Satex.,Beaulo,Skyte-.KingGeorge",
            ephemeral=True)
        return
    if len(names) > MAX_PLAYERS:
        await interaction.response.send_message(
            "That is too many names at once. The most a channel can hold is "
            + str(MAX_PLAYERS) + ".", ephemeral=True)
        return
    if client.stopped_reason:
        await interaction.response.send_message(
            "Tracking is paused: " + client.stopped_reason
            + " The owner can paste a fresh ticket with /ticket (or into ticket.txt); this will "
            "start working on its own.", ephemeral=True)
        return
    if interaction.channel is None:
        await interaction.response.send_message("I cannot see this channel.", ephemeral=True)
        return
    if client.ubi is None:
        await interaction.response.send_message("I do not have a working ticket right now.",
                                                ephemeral=True)
        return

    await interaction.response.defer(ephemeral=True)

    channel_id = interaction.channel.id
    user_is_owner = client.is_owner(interaction.user.id)

    # Slot limit, worked out the same way as /track.
    board = client.boards.get(channel_id)
    if board is not None:
        if board.owner_id is None and not user_is_owner:
            board.owner_id = interaction.user.id     # first person to use /track here owns it
            client.save()
        await client.sync_board_limit(board, interaction.user)
        limit = board.limit
    elif limits_enabled() and not user_is_owner:
        limit = limit_from_roles({role.id for role in getattr(interaction.user, "roles", [])})
    else:
        limit = None

    working = board
    if working is None:
        working = Board(channel_id)
        working.owner_id = interaction.user.id
        working.limit = limit
        working.guild_id = interaction.guild_id
    # Bot owner override (see /track): free players in someone else's limited channel.
    owner_override = bool(user_is_owner and board is not None and limit is not None
                          and board.owner_id not in (None, interaction.user.id))
    if owner_override:
        limit = None
    if limit is not None and working.slots_used() >= limit:
        await interaction.followup.send(slot_notice(working.slots_used(), limit), ephemeral=True)
        return

    cap = None if owner_override else client.server_cap(interaction.guild_id)
    guild_used = client.guild_player_count(interaction.guild_id) if cap is not None else 0
    if cap is not None and guild_used >= cap:
        await interaction.followup.send(
            "This server has used all " + str(cap) + " of its tracking slots (added up over all "
            "its channels). Ask the bot owner for more.", ephemeral=True)
        return

    added, already, not_found, no_room = [], [], [], []
    problem = ""
    for index, text in enumerate(names):
        if (len(working.players) >= MAX_PLAYERS
                or (limit is not None and working.slots_used() >= limit)
                or (cap is not None and guild_used + len(added) >= cap)):
            no_room.append(text)
            continue
        pid = None
        looked_up_name = ""
        try:
            pid = str(uuid.UUID(text))
        except ValueError:
            pass
        if pid is None:
            found = None
            refused = False
            busy = False
            for attempt in range(2):
                try:
                    found = await asyncio.to_thread(lookup_name_any_ticket, text, client.ubi)
                    refused = False
                    break
                except sp.AuthError:
                    refused = True
                    if attempt == 0 and await client.auto_login():
                        continue
                    break
                except sp.RetryLater:
                    busy = True
                    break
            if refused:
                problem = ("Ubisoft refused the name lookup (401/403), so I stopped. The ticket "
                           "may have expired. Not checked: " + ", ".join(names[index:]))
                break
            if busy:
                problem = ("Ubisoft is busy right now, so I stopped. Try again shortly. "
                           "Not checked: " + ", ".join(names[index:]))
                break
            if not found:
                not_found.append(text)
                continue
            pid, looked_up_name = found
        if pid in working.players:
            already.append(looked_up_name or text)
            continue
        display = looked_up_name[:40]
        if not display:
            for other in client.boards.values():
                if pid in other.players:
                    display = other.players[pid]["name"]
                    break
        if not display and client.ubi:
            auth, session_id, app_id = client.ubi
            try:
                got = await asyncio.to_thread(sp.fetch_profile_name, pid, auth, session_id, app_id)
                if got:
                    display = got[:40]
            except (sp.AuthError, sp.RetryLater):
                pass
        display = display or ("Player " + pid[:8])
        client.ensure_status(pid)
        working.players[pid] = {"name": display, "notify": set(), "custom": False,
                                "by_owner": owner_override}
        added.append(display)

    redraw = None
    if added:
        if board is None:
            # First players in this channel: post this channel's own status message.
            try:
                msg_text, png = await client.message_parts(working, 0)
                message = await interaction.channel.send(
                    content=msg_text, view=client.make_view(working, 0),
                    files=[discord.File(io.BytesIO(png), filename="status.png")] if png else [],
                    allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException:
                client.prune_status()
                await interaction.followup.send(
                    "I could not post here. Check that the bot has View Channel, Send Messages "
                    "and Attach Files in this channel.", ephemeral=True)
                return
            working.message_ids = [message.id]
            client.boards[channel_id] = working
            client.save()
        else:
            client.save()
            redraw = working
        client.wake.set()

    lines = []
    if added and owner_override:
        await announce_owner_added(interaction.channel, working, added)
        lines.append("Owner has added " + str(len(added)) + " for <@" + str(working.owner_id)
                     + ">: " + ", ".join(added) + ". They do not use up any of their slots.")
    elif added:
        lines.append("Added " + str(len(added)) + ": " + ", ".join(added))
    if already:
        lines.append("Already tracked here: " + ", ".join(already))
    if not_found:
        lines.append("Could not find: " + ", ".join(not_found)
                     + " (check the spelling, or use the profile ID)")
    if no_room:
        lines.append("No room for: " + ", ".join(no_room))
        if cap is not None and guild_used + len(added) >= cap:
            lines.append("This server's total cap is " + str(cap) + " players.")
        if limit is not None:
            lines.append(slot_notice(working.slots_used(), limit))
        else:
            lines.append("This channel's board is full (" + str(MAX_PLAYERS) + " players).")
    if problem:
        lines.append(problem)
    if not lines:
        lines.append("Nothing was added.")
    await interaction.followup.send("\n".join(lines)[:1900], ephemeral=True)
    if redraw is not None:
        await client.render_board(redraw)     # after the answer: a slow Discord must not hold it up


@client.tree.command(name="untrack", description="Stop tracking a player in this channel")
@app_commands.describe(player="Pick from the list of players tracked in this channel")
@app_commands.autocomplete(player=tracked_name_choices)
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def untrack(interaction: discord.Interaction, player: str):
    board = client.boards.get(interaction.channel_id)
    pid = find_tracked(board, player)
    if not pid:
        await interaction.response.send_message(
            "I am not tracking that player in this channel. Try /tracking.", ephemeral=True)
        return
    entry = board.players.pop(pid)
    emptied = not board.players
    if emptied:
        del client.boards[board.channel_id]       # nobody left in this channel
    client.prune_status()
    client.save()
    # Answer first (Discord only waits 3 seconds); the slow Discord work comes after.
    await interaction.response.send_message("Stopped tracking " + entry["name"] + " in this channel.",
                                            ephemeral=True)
    try:
        if emptied:
            channel = client.get_channel(board.channel_id) or await client.fetch_channel(board.channel_id)
            for mid in board.message_ids:
                try:
                    await channel.get_partial_message(mid).delete()
                except discord.HTTPException:
                    pass  # already gone, or no permission: not a problem
            await client.delete_safety(channel, board)
        else:
            client.wake.set()      # a locked player may have just been unlocked
            await client.render_board(board)
    except discord.HTTPException:
        pass  # channel gone: not a problem
    except Exception as e:
        print(sp.stamp() + "  /untrack cleanup failed (" + type(e).__name__ + ").")


@client.tree.command(name="untrackall",
                     description="Owner only: stop tracking everyone in this channel")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def untrackall(interaction: discord.Interaction):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    board = client.boards.get(interaction.channel_id)
    if board is None or not board.players:
        await interaction.response.send_message("Nothing is being tracked in this channel.",
                                                ephemeral=True)
        return
    count = len(board.players)
    del client.boards[board.channel_id]
    client.prune_status()
    client.save()
    # Answer first (Discord only waits 3 seconds); deleting the board's messages comes after.
    await interaction.response.send_message("Stopped tracking all " + str(count)
                                            + " player(s) in this channel.", ephemeral=True)
    try:
        channel = client.get_channel(board.channel_id) or await client.fetch_channel(board.channel_id)
        for mid in board.message_ids:
            try:
                await channel.get_partial_message(mid).delete()
            except discord.HTTPException:
                pass  # already gone: not a problem
        await client.delete_safety(channel, board)
    except discord.HTTPException:
        pass  # channel gone: not a problem
    except Exception as e:
        print(sp.stamp() + "  /untrackall cleanup failed (" + type(e).__name__ + ").")


@client.tree.command(name="tracking", description="List the players tracked in this channel")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def tracking(interaction: discord.Interaction):
    board = client.boards.get(interaction.channel_id)
    if board is None or not board.players:
        await interaction.response.send_message("Nothing is being tracked in this channel.",
                                                ephemeral=True)
        return
    await interaction.response.defer(ephemeral=True)
    await client.sync_board_limit(board, interaction.user)
    locked = board.locked_pids()
    text = "\n".join(("\U0001F512 " if pid in locked else "") + p["name"]
                     + (" (added by the owner, free)" if p.get("by_owner") else "")
                     + (" (you, free)" if pid == ME_PID else "")
                     for pid, p in board.players.items())
    if board.limit is not None:
        text += ("\n\n" + str(min(board.slots_used(), board.limit)) + "/" + str(board.limit)
                 + " slots used")
        notice = slot_notice(board.slots_used(), board.limit)
        if notice:
            text += "\n" + notice
    text += "\n\nShown in <#" + str(board.channel_id) + ">."
    if client.stopped_reason:
        text += "\n\nTracking is stopped: " + client.stopped_reason
    await interaction.followup.send(text[:1900], ephemeral=True)


@client.tree.command(name="slotrefresh",
                     description="Owner only: clear this channel and post its status board again")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def slotrefresh(interaction: discord.Interaction):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    board = client.boards.get(interaction.channel_id)
    if board is None:
        await interaction.response.send_message("Nothing is tracked in this channel.",
                                                ephemeral=True)
        return
    await interaction.response.defer(ephemeral=True)
    try:
        channel = client.get_channel(board.channel_id) or await client.fetch_channel(board.channel_id)
    except discord.HTTPException:
        await interaction.followup.send("I could not reach this channel.", ephemeral=True)
        return
    board.limit = await client.limit_for_owner(board)     # re-check locked / unlocked players

    # Clear every message in the channel (pinned messages are kept), then post the board fresh.
    # The board's lock stops the bot from posting new board messages while this runs.
    cleared = None
    perms = channel.permissions_for(channel.guild.me) if getattr(channel, "guild", None) else None
    lock = client.render_locks.setdefault(board.channel_id, asyncio.Lock())
    async with lock:
        if perms is not None and perms.manage_messages and perms.read_message_history:
            try:
                removed = await channel.purge(limit=None, check=lambda m: not m.pinned)
                cleared = len(removed)
                board.message_ids = []
                board.render_sigs = {}
                board.safety_message_id = None
                board.safety_sig = None
                client.save()
            except discord.HTTPException:
                cleared = None
        if cleared is None:
            # Could not clear the channel: at least remove the bot's own board messages.
            await client.delete_board_messages(channel, board)
            await client.delete_safety(channel, board)
    await client.render_board(board, stopped=client.stopped_text(), force=True)  # post fresh
    client.wake.set()
    if cleared is None:
        text = ("I could not clear the other messages. The bot needs **Manage Messages** and "
                "**Read Message History** in this channel. The board was deleted and posted again.")
    else:
        text = "Cleared " + str(cleared) + " message(s) and posted the board again."
    try:
        await interaction.followup.send(text, ephemeral=True)
    except discord.HTTPException:
        pass  # a very long clean-up can outlast the 15 minutes Discord allows for a reply


@client.tree.command(name="slotrefreshall",
                     description="Owner only: refresh the status board in every channel")
@app_commands.describe(clear="Also delete every other message in each channel first (pinned messages stay)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def slotrefreshall(interaction: discord.Interaction, clear: bool = False):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    boards = list(client.boards.values())
    if not boards:
        await interaction.response.send_message("Nothing is tracked in any channel yet.",
                                                ephemeral=True)
        return
    await interaction.response.defer(ephemeral=True)
    done, problems = 0, []
    for board in boards:
        try:
            board.limit = await client.limit_for_owner(board)     # re-check locked / unlocked players
            if clear:
                channel = client.get_channel(board.channel_id) or await client.fetch_channel(board.channel_id)
                perms = (channel.permissions_for(channel.guild.me)
                         if getattr(channel, "guild", None) else None)
                lock = client.render_locks.setdefault(board.channel_id, asyncio.Lock())
                async with lock:
                    if perms is not None and perms.manage_messages and perms.read_message_history:
                        await channel.purge(limit=None, check=lambda m: not m.pinned)
                        board.message_ids = []
                        board.safety_message_id = None
                        client.save()
                    else:
                        await client.delete_board_messages(channel, board)
                        await client.delete_safety(channel, board)
            board.render_sigs = {}          # forget what was drawn, so every message is redrawn
            board.safety_sig = None
            board.last_edit = 0.0
            await client.render_board(board, stopped=client.stopped_text(), force=True)
            pages = board.pages()
            if (len(board.message_ids) >= len(pages)
                    and all(i in board.render_sigs for i in range(len(pages)))):
                done += 1
            else:
                problems.append(board.channel_id)
        except Exception as e:      # one broken channel must not stop the others
            print(sp.stamp() + "  /slotrefreshall: a channel failed (" + type(e).__name__ + ").")
            problems.append(board.channel_id)
    client.wake.set()
    text = "Refreshed **" + str(done) + " of " + str(len(boards)) + "** board(s)."
    if problems:
        text += ("\nCould not refresh: " + ", ".join("<#" + str(c) + ">" for c in problems)
                 + "\nCheck the bot has View Channel, Send Messages, Attach Files and Embed Links "
                 "there.")
    try:
        await interaction.followup.send(text[:1900], ephemeral=True)
    except discord.HTTPException:
        pass  # a very long refresh can outlast the 15 minutes Discord allows for a reply


class TicketModal(discord.ui.Modal, title="Paste a fresh Ubisoft ticket"):
    """A private pop-up box. What is typed here is never posted in the channel or printed."""

    ticket = discord.ui.TextInput(label="Ticket (starts with Ubi_v1 t=)",
                                  style=discord.TextStyle.paragraph,
                                  placeholder="Ubi_v1 t=...", min_length=20, max_length=4000,
                                  required=True)

    async def on_submit(self, interaction: discord.Interaction):
        reply = await client.apply_new_ticket(interaction.user.id, str(self.ticket.value))
        await interaction.response.send_message(reply, ephemeral=True)

    async def on_error(self, interaction: discord.Interaction, error: Exception):
        # Never show or log the error text: it could contain what was typed.
        print(sp.stamp() + "  /ticket failed (" + type(error).__name__ + ").")
        if not interaction.response.is_done():
            await interaction.response.send_message("Something went wrong. Nothing was changed.",
                                                    ephemeral=True)


@client.tree.command(name="ticket", description="Owner only: paste a fresh Ubisoft ticket")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def ticket_command(interaction: discord.Interaction):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message(
            "Only the bot owner can use this. (The owner is the Discord user ID in the "
            "ALERT_USER_ID setting; if it is not set, /ticket is switched off.)", ephemeral=True)
        return
    await interaction.response.send_modal(TicketModal())


@client.tree.command(name="queue",
                     description="Turn queue alerts on or off for this channel (run it again to toggle)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def queue_command(interaction: discord.Interaction):
    key = (interaction.channel_id, interaction.user.id)
    if key in client.queue_watches:
        del client.queue_watches[key]
        await interaction.response.send_message(
            "\U0001F515 **Queue alerts are OFF.** Use /queue again to turn them back on.",
            ephemeral=True)
        return
    board = client.boards.get(interaction.channel_id)
    if board is None or not board.players:
        await interaction.response.send_message(
            "Nobody is tracked in this channel. Use /track first.", ephemeral=True)
        return
    if client.waiting_for_ticket:
        await interaction.response.send_message(
            "Tracking is paused, so I cannot check right now: " + client.stopped_reason,
            ephemeral=True)
        return
    snap = client.queue_snapshot(board, client.is_owner(interaction.user.id))
    bad = {(board.channel_id, p): k for p, k in snap.items() if k == "queue"}
    client.queue_watches[key] = {"channel_id": interaction.channel_id, "seen": dict(bad)}
    lines, unknown = client.queue_lines(board, snap)
    if bad:
        text = "\U0001F534 **NOT SAFE TO QUEUE!**\n" + "\n".join(lines)
    else:
        text = "\U0001F7E2 **SAFE TO QUEUE.** Nobody is queuing."
    text += ("\n\U0001F514 **Queue alerts are ON.** I will ping you here if anyone starts queuing. "
             "Use /queue again to turn them off.")
    await interaction.response.send_message(text[:1900], ephemeral=True)


@client.tree.command(name="myplayer",
                     description="Owner only: pick which tracked player is YOU for automatic queue alerts")
@app_commands.describe(name="Your tracked name or profile ID (type off to turn this off)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def myplayer(interaction: discord.Interaction, name: str):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    text = name.strip()
    if text.lower() in ("off", "none", "clear"):
        client.my_player, client.auto_seen = None, None
        client.save_my_player()
        client.wake.set()
        await interaction.response.send_message(
            "\U0001F515 Automatic queue alerts are OFF.", ephemeral=True)
        return
    found = None
    wanted = text.lower()
    for board in client.boards.values():
        for pid, player in board.players.items():
            if pid.lower() == wanted or player["name"].lower() == wanted:
                found = (pid, player["name"])
                break
        if found:
            break
    if not found:
        await interaction.response.send_message(
            "I do not see a tracked player called \"" + text[:40] + "\". Track yourself first with "
            "/track, then run this again.", ephemeral=True)
        return
    client.my_player = {"pid": found[0], "channel_id": interaction.channel_id}
    client.auto_seen, client.auto_idle_polls = None, 0
    client.save_my_player()
    for board in list(client.boards.values()):
        if found[0] in board.players:
            try:
                await client.sync_board_limit(board, interaction.user)
                await client.render_board(board, force=True)
            except Exception as e:
                print(sp.stamp() + "  Could not redraw a board after /myplayer (" + type(e).__name__ + ").")
    client.wake.set()
    await interaction.response.send_message(
        "\U0001F514 **Automatic queue alerts are ON for " + found[1] + ".** Whenever you start "
        "queuing I will check everyone else, and ping you in THIS channel if anyone is queuing "
        "too. It turns itself on and off, so there is nothing to toggle. You are shown as "
        "\"(you)\" on the board and do not use up a slot. Use /myplayer off to stop it.",
        ephemeral=True)


@client.tree.command(name="queueall",
                     description="Owner only: turn queue alerts for EVERY channel on or off (toggle)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def queueall(interaction: discord.Interaction):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    key = (0, interaction.user.id)
    if key in client.queue_watches:
        del client.queue_watches[key]
        await interaction.response.send_message(
            "\U0001F515 **Queue alerts for every channel are OFF.** Use /queueall again to turn "
            "them back on.", ephemeral=True)
        return
    if client.waiting_for_ticket:
        await interaction.response.send_message(
            "Tracking is paused, so I cannot check right now: " + client.stopped_reason,
            ephemeral=True)
        return
    boards = list(client.boards.values())
    if not boards:
        await interaction.response.send_message("Nothing is tracked in any channel yet.",
                                                ephemeral=True)
        return
    bad = {}
    for board in boards:
        for pid, kind in client.queue_snapshot(board, True).items():
            if kind == "queue":
                bad[(0, pid)] = kind
    client.queue_watches[key] = {"channel_id": interaction.channel_id, "seen": dict(bad)}
    lines = client.queue_report_all(boards, True)
    if lines:
        text = "\u26A0\uFE0F **Someone is queuing:**\n" + "\n".join(lines)
    else:
        text = "\u2705 **Nobody is queuing in any channel.**"
    text += ("\n\U0001F514 **Queue alerts for every channel are ON.** I will ping you in this "
             "channel when anyone, in any channel, starts queuing. Use "
             "/queueall again to turn them off.")
    await interaction.response.send_message(text[:1900], ephemeral=True)


def find_role(guild, text):
    """Finds a role by name, ID or <@&id>. Returns (role or None, problem text)."""
    text = text.strip()
    match = re.fullmatch(r"<@&(\d+)>", text)
    if match:
        text = match.group(1)
    if text.isdigit():
        role = guild.get_role(int(text))
        return (role, "") if role else (None, "I could not find a role with that ID.")
    low = text.lstrip("@").lower()
    roles = [r for r in guild.roles if not r.is_default()]
    exact = [r for r in roles if r.name.lower() == low]
    if len(exact) == 1:
        return exact[0], ""
    if len(exact) > 1:
        return None, "More than one role has that name. Use the role's ID instead."
    partial = [r for r in roles if low and low in r.name.lower()]
    if len(partial) == 1:
        return partial[0], ""
    if len(partial) > 1:
        return None, "That matches more than one role. Type the full name, or use the role's ID."
    return None, "I could not find a role called \"" + text[:40] + "\"."


# ---------- name checking (many names at once) ----------
try:
    NAME_GAP = max(2.0, float(os.environ.get("NAME_GAP_SECONDS", "3")))
except ValueError:
    NAME_GAP = 3.0
MAX_NAMES = 300


def parse_names(text):
    """Splits pasted text into unique names (case ignored). Returns (names, skipped)."""
    names, seen, skipped = [], set(), []
    for n in re.split(r"[,;\s]+", text.strip()):
        n = n.strip("\"'")
        if not n or n.lower() in seen:
            continue
        seen.add(n.lower())
        if 3 <= len(n) <= 15 and re.fullmatch(r"[A-Za-z0-9._-]+", n):
            names.append(n)
        else:
            skipped.append(n[:20])
    return names, skipped


def lookup_state(name, auth, session_id, app_id):
    """'taken', 'free' or 'unknown' for one name. Raises sp.AuthError / sp.RetryLater."""
    result, state = lookup_profile_state(name, auth, session_id, app_id)
    if state == "found":
        return "taken"
    return "free" if state == "empty" else "unknown"


async def check_one(name, ctx):
    """Checks one name with the shared ticket. Tries the plain ticket first, then the swapped
    (Main Auth) one, and renews the ticket once if both are refused. Returns taken/free/unknown;
    raises sp.AuthError when the ticket cannot be fixed, sp.RetryLater when Ubisoft is busy."""
    for round_ in range(2):
        auth, sid, app = client.ubi
        plain = (auth, sid, app)
        swapped = ctx.get("swapped") if ctx.get("swapped_for") == auth else None
        order = [swapped, plain] if (swapped and ctx.get("prefer_swapped")) else [plain]
        for ticket in order:
            try:
                return await asyncio.to_thread(lookup_state, name, *ticket)
            except sp.AuthError:
                pass
        if not swapped:
            made = await asyncio.to_thread(exchange_ticket, auth, sid, MAIN_AUTH_APP_ID)
            if made:
                ctx["swapped"] = (made[0], made[1], MAIN_AUTH_APP_ID)
                ctx["swapped_for"] = auth
                try:
                    result = await asyncio.to_thread(lookup_state, name, *ctx["swapped"])
                    ctx["prefer_swapped"] = True
                    return result
                except sp.AuthError:
                    pass
        if round_ == 0 and await client.auto_login():
            ctx.clear()
            continue
        break
    raise sp.AuthError()


async def deliver(user, interaction, text, data=None):
    """Sends the results by private message; falls back to the command's follow-up."""
    def make_file():
        return (discord.File(io.BytesIO(data.encode("utf-8")), filename="name_results.txt")
                if data else None)
    try:
        file = make_file()
        await (user.send(text[:1900], file=file) if file else user.send(text[:1900]))
        return
    except discord.HTTPException:
        pass
    try:
        file = make_file()
        if file:
            await interaction.followup.send(text[:1900], file=file, ephemeral=True)
        else:
            await interaction.followup.send(text[:1900], ephemeral=True)
    except discord.HTTPException:
        print(sp.stamp() + "  Could not deliver the name results (DMs closed and the reply expired).")


def progress_text(done, total, free, taken, unknown, last="", note=""):
    filled = int(20 * done / total) if total else 0
    text = ("\U0001F50E **Checking names...** " + str(done) + "/" + str(total) + "\n`"
            + "\u2588" * filled + "\u2591" * (20 - filled) + "`\n"
            "\u2705 free: " + str(len(free)) + "   \u274C taken: " + str(len(taken))
            + "   \u2753 unclear: " + str(len(unknown)))
    if last:
        text += "\nLast: " + last
    if note:
        text += "\n" + note
    if free:
        shown = ", ".join(free)
        text += "\nFree so far: " + (shown if len(shown) < 600 else "..." + shown[-600:])
    return text[:1900]


async def run_check(user, interaction, names, skipped):
    free, taken, unknown, stop = [], [], [], ""
    done = 0
    progress = None
    try:
        progress = await user.send(progress_text(0, len(names), free, taken, unknown))
    except discord.HTTPException:
        progress = None

    async def show(text):
        try:
            if progress is not None:
                await progress.edit(content=text)
            else:
                await interaction.edit_original_response(content=text)
        except discord.HTTPException:
            pass      # progress is only a convenience: never let it stop the check

    client.stop_requested = False
    ctx = {}
    busy_streak = 0
    async with client.lock:
        for i, name in enumerate(names):
            if i:
                await asyncio.sleep(NAME_GAP)
            if client.stop_requested:
                stop = "You stopped the check with /stop."
                break
            result = None
            while True:
                try:
                    result = await check_one(name, ctx)
                    busy_streak = 0
                    break
                except sp.RetryLater as e:
                    busy_streak += 1
                    if busy_streak > 3:
                        stop = ("Ubisoft keeps saying it is busy or limiting requests, so I stopped. "
                                "Try again later, with a higher NAME_GAP_SECONDS.")
                        break
                    wait = min(max(int(e.wait or 30), 10), 300)
                    await show(progress_text(done, len(names), free, taken, unknown,
                                             note="\u23F8\uFE0F Ubisoft asked me to slow down. "
                                                  "Waiting " + str(wait) + "s, then carrying on."))
                    print(sp.stamp() + "  Name check paused for " + str(wait) + "s (Ubisoft busy).")
                    for _ in range(wait):
                        if client.stop_requested:
                            break
                        await asyncio.sleep(1)
                    if client.stop_requested:
                        stop = "You stopped the check with /stop."
                        break
                except sp.AuthError:
                    stop = ("Ubisoft refused the ticket (401/403). Paste a fresh one with /ticket"
                            + ((" (" + client.login_error + ")") if client.login_error else "") + ".")
                    break
            if stop:
                break
            done += 1
            (taken if result == "taken" else free if result == "free" else unknown).append(name)
            word = {"taken": "taken", "free": "FREE"}.get(result, "unclear")
            print(sp.stamp() + "  [" + str(done) + "/" + str(len(names)) + "] " + name + ": " + word)
            await show(progress_text(done, len(names), free, taken, unknown,
                                     "**" + name + "** is " + word))
    lines = ["Checked " + str(done) + " of " + str(len(names)) + " names.",
             "", "FREE (nobody has it right now): " + str(len(free))] + free
    lines += ["", "TAKEN: " + str(len(taken))] + taken
    if unknown:
        lines += ["", "COULD NOT TELL: " + str(len(unknown))] + unknown
    if stop:
        lines += ["", "STOPPED EARLY: " + stop, "Not checked: " + ", ".join(names[done:])]
    if skipped:
        lines += ["", "SKIPPED (not 3-15 letters, digits . _ -): " + ", ".join(skipped)]
    await show("\u2705 Finished checking " + str(done) + " names. The results are in the next message.")
    head = "**Name check finished.** " + str(len(free)) + " free, " + str(len(taken)) + " taken"
    head += ", " + str(len(unknown)) + " unclear." if unknown else "."
    if stop:
        head += "\n\u26D4 " + stop
    if free:
        shown = ", ".join(free)
        head += "\n\u2705 Free: " + (shown if len(shown) < 1200 else shown[:1200] + " ... (see the file)")
    head += ("\n\u2139\uFE0F \"Free\" is not a promise you can use the name: Ubisoft can still refuse "
             "a name for its own rules. Confirm on Ubisoft's own page.")
    await deliver(user, interaction, head, "\n".join(lines))


class NamesModal(discord.ui.Modal, title="Check Ubisoft usernames"):
    names = discord.ui.TextInput(label="Names (one per line, or use commas)",
                                 style=discord.TextStyle.paragraph, max_length=4000)

    async def on_error(self, interaction: discord.Interaction, error: Exception):
        print(sp.stamp() + "  Name form error: " + type(error).__name__ + ": " + str(error)[:300])
        try:
            await interaction.response.send_message("Something went wrong (" + type(error).__name__
                                                    + "). See the Railway logs.", ephemeral=True)
        except discord.HTTPException:
            pass

    async def on_submit(self, interaction: discord.Interaction):
        if not client.is_owner(interaction.user.id):
            await interaction.response.send_message("Only the owner can do this.", ephemeral=True)
            return
        names, skipped = parse_names(self.names.value)
        if not names:
            await interaction.response.send_message(
                "I found no usable names. Names are 3 to 15 letters, digits . _ -", ephemeral=True)
            return
        if client.ubi is None:
            await interaction.response.defer(ephemeral=True)
            got = await client.auto_login() if client.can_auto_login() else False
            if not got:
                await interaction.followup.send(
                    "I have no working ticket. Use **/ticket** and paste a fresh one."
                    + ((" (" + client.login_error + ")") if client.login_error else ""),
                    ephemeral=True)
                return
            respond = interaction.followup.send
        else:
            respond = interaction.response.send_message
        if client.lock.locked():
            await respond("A check is already running. Wait for its results, or use /stop.",
                          ephemeral=True)
            return
        if len(names) > MAX_NAMES:
            skipped += ["(over the limit of " + str(MAX_NAMES) + ": " + str(len(names) - MAX_NAMES)
                        + " more names not checked)"]
            names = names[:MAX_NAMES]
        minutes = max(1, round(len(names) * (NAME_GAP + 0.5) / 60))
        await respond(
            "Checking **" + str(len(names)) + "** names. This takes about **" + str(minutes)
            + " min**. Progress and results come in a private message (open your DMs from this "
            "server, or I will use this reply instead).", ephemeral=True)
        task = asyncio.create_task(run_check(interaction.user, interaction, names, skipped))
        client.tasks.add(task)
        task.add_done_callback(client.tasks.discard)


@client.tree.command(name="checkname",
                     description="Paste a list of Ubisoft usernames and check them all")
@app_commands.guild_only()
async def checkname(interaction: discord.Interaction):
    await interaction.response.send_modal(NamesModal())


@client.tree.command(name="stop", description="Stop the name check that is running")
@app_commands.guild_only()
async def stop_command(interaction: discord.Interaction):
    if not client.lock.locked():
        await interaction.response.send_message("No name check is running right now.", ephemeral=True)
        return
    client.stop_requested = True
    await interaction.response.send_message(
        "Stopping after the name being checked. You will get the results so far in a private "
        "message in a few seconds.", ephemeral=True)


@client.tree.command(name="statscc",
                     description="Owner only, TEST: look one player up through the stats.cc API")
@app_commands.describe(player="Ubisoft username", platform="pc, psn or xbl (default pc)")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def statscc_command(interaction: discord.Interaction, player: str, platform: str = "pc"):
    if not client.is_owner(interaction.user.id):
        await interaction.response.send_message("Only the bot owner can use this.", ephemeral=True)
        return
    key = statscc_key()
    if not key:
        await interaction.response.send_message(
            "There is no STATSCC_API_KEY set. In Railway, open this bot's Variables, add "
            "STATSCC_API_KEY with your key, and let it redeploy.", ephemeral=True)
        return
    platform = platform.strip().lower()
    if platform not in ("pc", "psn", "xbl"):
        await interaction.response.send_message("Platform must be pc, psn or xbl.", ephemeral=True)
        return
    name = player.strip()
    if not name or len(name) > 40:
        await interaction.response.send_message("Type a Ubisoft username.", ephemeral=True)
        return
    day, used = statscc_count_today()
    if used >= statscc_daily_max():
        await interaction.response.send_message(
            "I already made " + str(used) + " stats.cc requests today (limit set to "
            + str(statscc_daily_max()) + " to protect the free quota). Try again tomorrow, or raise "
            "STATSCC_DAILY_MAX.", ephemeral=True)
        return
    await interaction.response.defer(ephemeral=True)
    wait = STATSCC_MIN_GAP - (time.time() - STATSCC_LAST["at"])
    if wait > 0:
        await asyncio.sleep(wait)
    STATSCC_LAST["at"] = time.time()
    count = statscc_count_add()
    status, lines = await asyncio.to_thread(statscc_lookup, name, platform, key)
    print(sp.stamp() + "  stats.cc test lookup answered HTTP " + str(status) + ".")
    lines.append("(request " + str(count) + " of " + str(statscc_daily_max()) + " allowed today)")
    await interaction.followup.send("**stats.cc test for " + name + "**\n" + "\n".join(lines)[:1800],
                                    ephemeral=True)


@client.tree.command(name="help", description="List the commands")
@app_commands.guild_only()
async def help_command(interaction: discord.Interaction):
    lines = [
        "**Personal bot commands** (only you can use them)",
        "**/track** `player` `[name]`: track a player (username or profile ID) in this channel.",
        "**/trackall** `players`: track many at once, commas between the names.",
        "**/untrack** `player`, **/untrackall**, **/tracking**",
        "**/queue**: turn queue alerts on or off for this channel.",
        "**/queueall**: turn queue alerts for every channel on or off (modes set by QUEUE_MODES).",
        "**/myplayer** `name`: automatic alert when YOU queue and someone else queues the same mode.",
        "**/checkname**: paste a list of usernames to check. **/stop** ends a running check.",
        "**/ticket**: paste a fresh Ubisoft ticket.",
        "**/slotrefresh**, **/slotrefreshall**: redraw the boards.",
        "**/statscc** `player`: test the stats.cc API key (needs STATSCC_API_KEY).",
    ]
    await interaction.response.send_message("\n".join(lines)[:1900], ephemeral=True)


def main():
    token = os.environ.get("DISCORD_BOT_TOKEN", "").strip()
    if not token:
        sys.exit("Missing setting: DISCORD_BOT_TOKEN (check the Railway variables)")
    if not os.environ.get("ALERT_USER_ID", "").strip().isdigit():
        # This bot's owner setting is called OWNER_ID (ALERT_USER_ID also works).
        owner = os.environ.get("OWNER_ID", "").strip()
        if owner.isdigit():
            os.environ["ALERT_USER_ID"] = owner
        else:
            sys.exit("Set OWNER_ID (your Discord user ID) in the Railway variables.")

    client.email = os.environ.get("UBI_EMAIL", "").strip()
    client.password = os.environ.get("UBI_PASSWORD", "")
    if bool(client.email) != bool(client.password):
        print(sp.stamp() + "  Only one of UBI_EMAIL / UBI_PASSWORD is set. Email/password login is off.")
        client.email = client.password = ""
    # A first remember-me ticket can come from remember.txt (already read) or this variable.
    client.remember = client.remember or os.environ.get("UBI_REMEMBER_TICKET", "").strip()
    if client.remember:
        print(sp.stamp() + "  A remember-me ticket is available for automatic renewal.")

    client.ensure_ticket_file(os.environ.get("UBI_AUTHORIZATION", "").strip())
    client.ticket_mtime = client.ticket_file_mtime()
    fresh = client.read_ticket()
    if fresh:
        client.ubi = fresh
        print(sp.stamp() + "  Using the ticket from ticket.txt.")
        if client.can_auto_login():
            print(sp.stamp() + "  Automatic login is on: it renews the ticket every 90 minutes "
                  "and takes over when it expires.")
    elif client.can_auto_login():
        print(sp.stamp() + "  No ticket in ticket.txt. Automatic login is on: the bot will get one "
              "once it is connected to Discord.")
    else:
        client.waiting_for_ticket = True
        client.stopped_reason = "No ticket yet."
        print(sp.stamp() + "  ticket.txt is empty or still a placeholder. Paste a fresh ticket "
              "into it (keep the \"Ubi_v1 t=\" start) and save it; tracking will start on its own.")

    query_file = os.path.join(FOLDER, "query.txt")
    if os.path.exists(query_file):
        with open(query_file, "r", encoding="utf-8") as f:
            client.query_text = f.read()
    try:
        client.poll = max(MIN_GAP, int(os.environ.get("POLL_SECONDS", "5")))
    except ValueError:
        client.poll = 5

    if limits_enabled():
        print(sp.stamp() + "  Slot limits are ON (default " + str(default_slots()) + " slots).")
    else:
        print(sp.stamp() + "  Slot limits are OFF (this personal bot has none). Up to "
              + str(MAX_PLAYERS) + " players per channel.")

    try:
        client.run(token)
    except discord.LoginFailure:
        sys.exit("Discord refused the bot token. Check DISCORD_BOT_TOKEN in run_bot.bat "
                 "(or click Reset Token on the Bot tab and copy the new one).")


if __name__ == "__main__":
    main()
