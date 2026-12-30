"""Siege presence tracker (version 8, reads session and app ID from the ticket).

Usage (from run.bat):
    python siege_presence.py PROFILE_UUID            -> keeps watching, prints only changes
    python siege_presence.py PROFILE_UUID --once     -> checks one time and exits
    python siege_presence.py PROFILE_UUID --raw      -> prints raw richPresences once (to find the space ID)
    python siege_presence.py PROFILE_UUID --online   -> uses the simple online-status route (no query hash needed)
                                                        (add --raw to print its raw reply once)
    python siege_presence.py PROFILE_UUID --introspect -> EXPERIMENT: asks Ubisoft what fields the
                                                        GraphQL route has (prints once and exits)
    python siege_presence.py PROFILE_UUID --query    -> EXPERIMENT: sends query text instead of a hash,
                                                        prints menu / queue / match text. Uses
                                                        query.txt if you make one. Stops on 401/403.
                                                        Also prints rank, win rate and K/D every 10
                                                        minutes (add --norank to turn that off).

Settings come from environment variables set in run.bat:
    EITHER UBI_AUTHORIZATION (copied from your own browser, no login; UBI_SESSION_ID and
    UBI_APP_ID can be left empty because they are read from the ticket)
    OR UBI_EMAIL / UBI_PASSWORD (script logs in; asked when it starts if missing)
    UBI_APP_ID, UBI_QUERY_HASH, SIEGE_SPACE_ID
    UBI_PLATFORM_APP_ID is optional (sent as the x-platform-appid header if set)
    POLL_SECONDS is optional (default 60, never lower than 30)
    DISCORD_WEBHOOK_URL is optional: posts a message to a Discord channel when the state changes
    FRIEND_NAME is optional: the name shown in those Discord messages
    DISCORD_BOT_TOKEN + DISCORD_CHANNEL_ID are optional: a Discord bot keeps ONE message in that
        channel and edits it when the state changes (the message ID is remembered in
        discord_message_id.txt next to this script, so a restart edits the same message)

The script never prints the password, ticket or session values.
"""
import base64
import getpass
import json
import os
import sys
import time
from datetime import datetime

import requests

URL = "https://public-ubiservices.ubi.com/v1/profiles/me/uplay/graphql"
SESSIONS_URL = "https://public-ubiservices.ubi.com/v3/profiles/sessions"
NON_PC = ("xbox", "playstation", "ps4", "ps5", "stadia", "switch", "luna")
ONLINE_URL = "https://public-ubiservices.ubi.com/v1/users/onlineStatuses"
SIEGE_PC_SPACE_ID = "5172a557-50b5-4665-b7db-e3f2e8c5041d"   # listed as alt/legacy
SIEGE_PRIMARY_SPACE_ID = "0d2ae42d-4c27-4cb7-af6c-2099062302bb"  # listed as primary
SIEGE_SPACE_IDS = (SIEGE_PRIMARY_SPACE_ID, SIEGE_PC_SPACE_ID)
SIEGE_PC_APP_ID = "e3d5ea9e-50bd-43b7-88bf-39794f4e3d40"

# EXPERIMENT: the field names below are GUESSES. Use --introspect to see the real ones,
# then put a corrected query in a file called query.txt next to this script.
GUESSED_QUERY = """
query GetUserProfilesWithOnlyCurrentGames($userIds: [String!]!) {
  users(userIds: $userIds) {
    id
    richPresences {
      spaceId
      activity { endedAt displayValues { shortText longText } }
    }
  }
}
"""
INTROSPECT_QUERY = """
{
  queryType: __schema { queryType { name fields { name } } }
  user: __type(name: "User") { name fields { name type { name kind ofType { name kind } } } }
  presence: __type(name: "RichPresence") { name fields { name type { name kind ofType { name kind } } } }
}
"""
MIN_RELOGIN_GAP = 600  # seconds; never log in more often than this


class AuthError(Exception):
    pass


class LoginError(Exception):
    pass


class RankRefused(Exception):
    pass


class RetryLater(Exception):
    def __init__(self, wait=None):
        super().__init__()
        self.wait = wait


def ticket_info(auth):
    """Reads the unencrypted first part of a ticket, which names its session ID and app ID."""
    try:
        token = auth.split("t=", 1)[1] if "t=" in auth else auth
        head = token.split(".", 1)[0]
        head += "=" * (-len(head) % 4)
        data = json.loads(base64.urlsafe_b64decode(head.encode("ascii")))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def clean(headers):
    """Drops headers whose value is empty."""
    return {k: v for k, v in headers.items() if v}


def stamp():
    return datetime.now().strftime("%H:%M:%S")


def format_duration(seconds):
    """Seconds -> plain wording like '45s', '12m 05s' or '1h 03m'."""
    seconds = int(max(0, seconds))
    hours, rest = divmod(seconds, 3600)
    minutes, secs = divmod(rest, 60)
    if hours:
        return "%dh %02dm" % (hours, minutes)
    if minutes:
        return "%dm %02ds" % (minutes, secs)
    return "%ds" % secs


DISCORD_PREFIXES = ("https://discord.com/api/webhooks/", "https://discordapp.com/api/webhooks/")


def send_discord(webhook, text):
    """Posts one message to a Discord webhook. Returns (outcome, wait seconds).

    outcome is 'ok', 'stop' (Discord refused the webhook, so turn Discord off)
    or 'later' (skip this message; wait seconds is Discord's Retry-After if it gave one).
    The webhook address is never printed.
    """
    body = {"content": text[:1900], "allowed_mentions": {"parse": []}}  # no @everyone pings
    try:
        r = requests.post(webhook, json=body, timeout=15)
    except requests.RequestException:
        return "later", 0
    if r.status_code in (200, 204):
        return "ok", 0
    if r.status_code in (401, 403, 404):
        return "stop", 0
    if r.status_code == 429:
        try:
            wait = int(float(r.headers.get("Retry-After", "")))
        except ValueError:
            wait = 60
        return "later", max(wait, 1)
    return "later", 0


DISCORD_API = "https://discord.com/api/v10"
DEFAULT_CHANNEL_ID = "1567364791750627498"  # used when DISCORD_CHANNEL_ID is not set in run_query.bat
MESSAGE_ID_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "discord_message_id.txt")


def read_message_id():
    try:
        with open(MESSAGE_ID_FILE, "r", encoding="utf-8") as f:
            value = f.read().strip()
        return value if value.isdigit() else ""
    except OSError:
        return ""


def write_message_id(message_id):
    try:
        with open(MESSAGE_ID_FILE, "w", encoding="utf-8") as f:
            f.write(message_id)
    except OSError:
        pass  # not fatal: the next run will just post a new message


def update_live_message(token, channel_id, text, message_id):
    """Edits the bot's one message, or posts it if there is none yet.

    Returns (outcome, wait seconds, message id). outcome is 'ok', 'stop' (Discord refused the
    bot token, channel or permissions, so turn the bot off) or 'later' (skip this update).
    The token is never printed.
    """
    headers = {
        "Authorization": "Bot " + token,
        "User-Agent": "DiscordBot (siege-presence-personal, 1.0)",
        "Content-Type": "application/json",
    }
    body = {"content": text[:1900], "allowed_mentions": {"parse": []}}
    base = DISCORD_API + "/channels/" + channel_id + "/messages"
    try:
        r = None
        if message_id:
            r = requests.patch(base + "/" + message_id, json=body, headers=headers, timeout=15)
            if r.status_code == 404:
                message_id = ""  # the message was deleted, so post a fresh one
        if not message_id:
            r = requests.post(base, json=body, headers=headers, timeout=15)
    except requests.RequestException:
        return "later", 0, message_id
    if r.status_code == 200:
        try:
            message_id = str(r.json().get("id") or message_id)
        except ValueError:
            pass
        return "ok", 0, message_id
    if r.status_code in (401, 403, 404):
        return "stop", 0, message_id
    if r.status_code == 429:
        try:
            wait = int(float(r.headers.get("Retry-After", "")))
        except ValueError:
            wait = 60
        return "later", max(wait, 1), message_id
    return "later", 0, message_id


def need(name):
    value = os.environ.get(name, "").strip()
    if not value:
        sys.exit("Missing setting: " + name + " (check run.bat)")
    return value


def reply_hint(response):
    """Short error text from Ubisoft's reply, for troubleshooting."""
    try:
        data = response.json()
    except ValueError:
        kind = str(response.headers.get("Content-Type", "unknown")).split(";")[0][:40]
        return " The reply was not Ubisoft's usual JSON (type: " + kind + ")."
    if not isinstance(data, dict):
        return ""
    parts = []
    for key in ("errorCode", "message"):
        if data.get(key) is not None:
            parts.append(str(data[key])[:120])
    return " Ubisoft says: " + " / ".join(parts) + "." if parts else ""


def second_step(two_factor_ticket, app_id):
    """Two-step verification: asks for the code once and makes one attempt."""
    print(stamp() + "  Ubisoft wants your two-step verification code.")
    code = input("Verification code: ").strip()
    headers = {
        "Authorization": "Ubi_2fa_v1 t=" + two_factor_ticket,
        "Ubi-2faCode": code,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.post(SESSIONS_URL, json={"trustedDevice": None}, headers=headers, timeout=20)
    except requests.RequestException:
        raise LoginError("Could not reach Ubisoft to send the verification code.")
    if r.status_code != 200:
        raise LoginError("Ubisoft did not accept the verification code (HTTP "
                         + str(r.status_code) + ")." + reply_hint(r))
    try:
        return r.json()
    except ValueError:
        raise LoginError("Ubisoft sent a reply the script could not read.")


def login(email, password, app_id):
    """Returns (authorization header value, session id)."""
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
        r = requests.post(SESSIONS_URL, json={}, headers=headers, timeout=20)
    except requests.RequestException:
        raise LoginError("Could not reach Ubisoft to log in.")
    if r.status_code != 200:
        raise LoginError("Ubisoft did not accept the login (HTTP " + str(r.status_code) + ")."
                         + reply_hint(r) + " Check the email, password and app ID.")
    try:
        data = r.json()
    except ValueError:
        raise LoginError("Ubisoft sent a reply the script could not read.")
    ticket = data.get("ticket")
    if not ticket and data.get("twoFactorAuthenticationTicket"):
        data = second_step(data["twoFactorAuthenticationTicket"], app_id)
        ticket = data.get("ticket")
    if not ticket:
        raise LoginError("Ubisoft did not return a ticket.")
    session_id = data.get("sessionId")
    if not session_id:
        raise LoginError("Ubisoft did not return a session ID.")
    return "Ubi_v1 t=" + ticket, session_id


def fetch(profile_id, auth, session_id, app_id, query_hash):
    body = [{
        "operationName": "GetUserProfilesWithOnlyCurrentGames",
        "variables": {
            "userIds": [profile_id],
            "shouldGetRichPresence": True,
            "shouldGetCurrentOnlineGame": True,
        },
        "extensions": {"persistedQuery": {"version": 1, "sha256Hash": query_hash}},
    }]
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
        r = requests.post(URL, json=body, headers=clean(headers), timeout=20)
    except requests.RequestException:
        raise RetryLater()

    if r.status_code in (401, 403):
        raise AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise RetryLater(wait)
    if r.status_code >= 500:
        raise RetryLater()
    if r.status_code != 200:
        raise RuntimeError("Unexpected HTTP status " + str(r.status_code))
    try:
        return r.json()
    except ValueError:
        raise RetryLater()


PROFILES_URL = "https://public-ubiservices.ubi.com/v2/profiles"


def fetch_profile_name(profile_id, auth, session_id, app_id):
    """Looks up a player's display name from their profile ID.

    UNTESTED: the field names here are from reading other people's client code, not from a real
    reply. Returns the name, or None if the route fails, is refused, or the shape is unexpected
    (never raises for a bad/unexpected reply -- only for AuthError/RetryLater, same as the other
    fetch_* functions, so callers can fall back to asking for a name instead).
    """
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    try:
        r = requests.get(PROFILES_URL, params={"userId": profile_id, "platformType": "uplay"},
                         headers=clean(headers), timeout=20)
    except requests.RequestException:
        raise RetryLater()
    if r.status_code in (401, 403):
        raise AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise RetryLater(wait)
    if r.status_code >= 500:
        raise RetryLater()
    if r.status_code != 200:
        return None
    try:
        data = r.json()
    except ValueError:
        return None
    profiles = data.get("profiles") if isinstance(data, dict) else None
    if not profiles or not isinstance(profiles, list):
        return None
    name = profiles[0].get("nameOnPlatform") if isinstance(profiles[0], dict) else None
    return str(name).strip() or None if name else None


def fetch_online(profile_id, auth, session_id, app_id):
    """Simple online-status route: online flag plus which game the player is in."""
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    own_profile = os.environ.get("UBI_OWN_PROFILE_ID", "").strip()
    if own_profile:
        headers["ubi-profileid"] = own_profile
    try:
        r = requests.get(ONLINE_URL, params={"userIds": profile_id}, headers=clean(headers), timeout=20)
    except requests.RequestException:
        raise RetryLater()
    if r.status_code in (401, 403):
        if "json" not in str(r.headers.get("Content-Type", "")).lower():
            sys.exit("Ubisoft's filter blocked the request (HTTP " + str(r.status_code)
                     + ", reply was not JSON). Stopping; trying again will not help.")
        raise AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise RetryLater(wait)
    if r.status_code >= 500:
        raise RetryLater()
    if r.status_code != 200:
        raise RuntimeError("Unexpected HTTP status " + str(r.status_code))
    try:
        return r.json()
    except ValueError:
        raise RetryLater()


def fetch_query(profile_id, auth, session_id, app_id, query_text, introspect=False):
    """EXPERIMENT: sends the GraphQL query text instead of a stored hash."""
    body = {"query": query_text}
    if not introspect:
        body["operationName"] = "GetUserProfilesWithOnlyCurrentGames"
        ids = list(profile_id) if isinstance(profile_id, (list, tuple)) else [profile_id]
        body["variables"] = {"userIds": ids}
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
        r = requests.post(URL, json=body, headers=clean(headers), timeout=20)
    except requests.RequestException:
        raise RetryLater()
    if r.status_code in (401, 403):
        if "json" not in str(r.headers.get("Content-Type", "")).lower():
            sys.exit("Ubisoft's filter blocked the request (HTTP " + str(r.status_code)
                     + ", reply was not JSON). Stopping; trying again will not help.")
        print(stamp() + "  Refused (HTTP " + str(r.status_code) + ")." + reply_hint(r))
        raise AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise RetryLater(wait)
    if r.status_code >= 500:
        raise RetryLater()
    if r.status_code not in (200, 400):
        raise RuntimeError("Unexpected HTTP status " + str(r.status_code))
    try:
        return r.json()
    except ValueError:
        raise RetryLater()


def online_status(payload, profile_id, space_id):
    """Turns the online-status reply into one plain sentence."""
    items = payload
    if isinstance(items, dict):
        items = items.get("onlineStatuses", items)
    if isinstance(items, dict):
        items = [items]
    if not isinstance(items, list):
        return "unknown"
    entry = None
    for item in items:
        if isinstance(item, dict) and item.get("userId") == profile_id:
            entry = item
    if entry is None:
        return "Offline or hidden"
    connections = [c for c in (entry.get("connections") or []) if isinstance(c, dict)]
    in_siege = [c for c in connections
                if c.get("spaceId") in space_id or c.get("applicationId") == SIEGE_PC_APP_ID]
    if in_siege:
        return "Playing Rainbow Six Siege (PC)"
    if connections:
        return "Online, in another game or app"
    if str(entry.get("onlineStatus") or "").lower() == "online":
        return "Online (not in a game)"
    return "Offline or hidden"


def first_operation(payload):
    if isinstance(payload, list) and payload:
        payload = payload[0]
    return payload if isinstance(payload, dict) else {}


def graphql_error(payload):
    errors = first_operation(payload).get("errors")
    if not errors:
        return None
    if not isinstance(errors, list):
        errors = [errors]
    messages = []
    for item in errors[:5]:
        messages.append(str(item.get("message") if isinstance(item, dict) else item)[:200])
    return " | ".join(messages)


def find_user(payload, profile_id):
    users = (first_operation(payload).get("data") or {}).get("users") or []
    for user in users:
        if isinstance(user, dict) and (user.get("id") or user.get("userId")) == profile_id:
            return user
    return None


def pick_status(payload, profile_id, space_id):
    """Exactly one active PC Siege entry -> its text. Anything else -> 'unknown'."""
    user = find_user(payload, profile_id)
    if not user:
        return "unknown"
    matches = []
    for entry in user.get("richPresences") or []:
        if not isinstance(entry, dict) or entry.get("spaceId") not in space_id:
            continue
        activity = entry.get("activity") or {}
        if activity.get("endedAt"):
            continue
        # The platform field name is a guess; check it with --raw.
        platform = str(entry.get("platform") or entry.get("platformType") or "").lower()
        if platform and any(word in platform for word in NON_PC):
            continue
        matches.append(activity)
    if len(matches) != 1:
        return "unknown"
    texts = matches[0].get("displayValues") or {}
    return texts.get("longText") or texts.get("shortText") or "unknown"


def describe_state(text):
    """Tidies up Ubisoft's activity text (title case) instead of translating it."""
    raw = str(text or "").strip()
    if not raw or raw == "unknown":
        return "Unknown (no active Siege activity found)"
    return raw.title()


RANK_URL = "https://public-ubiservices.ubi.com/v2/spaces/{space}/title/r6s/skill/full_profiles"
RANK_REFRESH = 600  # seconds between rank/stat lookups; they change slowly
TIERS = ("Copper", "Bronze", "Silver", "Gold", "Platinum", "Emerald", "Diamond")
DIVISIONS = ("V", "IV", "III", "II", "I")


def rank_name(rank):
    """Rank number 0-36 -> name. The names are from memory; the number is always shown too."""
    try:
        rank = int(rank)
    except (TypeError, ValueError):
        return "Unknown"
    if rank <= 0:
        return "Unranked"
    if rank >= 36:
        return "Champion"
    tier, division = divmod(rank - 1, 5)
    if tier >= len(TIERS):
        return "Rank " + str(rank)
    return TIERS[tier] + " " + DIVISIONS[division]


def find_skill_profiles(node, found=None):
    """Walks the reply and collects every block that has a 'profile' with a 'rank'."""
    if found is None:
        found = []
    if isinstance(node, dict):
        profile = node.get("profile")
        if isinstance(profile, dict) and "rank" in profile:
            found.append(node)
        for value in node.values():
            find_skill_profiles(value, found)
    elif isinstance(node, list):
        for value in node:
            find_skill_profiles(value, found)
    return found


def to_int(value):
    try:
        return int(float(value))
    except (TypeError, ValueError):
        return 0


def rank_line(payload):
    """One plain line: rank, win rate, K/D. Returns None if the reply has no rank block."""
    found = find_skill_profiles(payload)
    if not found:
        return None

    def prof(item):
        return item.get("profile") or {}

    pc_items = [i for i in found if str(prof(i).get("platform_family") or "pc").lower() == "pc"] or found
    exact = [i for i in pc_items if str(prof(i).get("board_id") or "").lower() == "ranked"]
    loose = [i for i in pc_items if "ranked" in str(prof(i).get("board_id") or "").lower()]
    item = (exact or loose or pc_items)[0]
    profile = prof(item)
    stats = item.get("season_statistics") or {}
    outcomes = stats.get("match_outcomes") or {}

    parts = ["Rank: " + rank_name(profile.get("rank")) + " (rank " + str(profile.get("rank"))
             + ", " + str(to_int(profile.get("rank_points"))) + " RP)"]
    if outcomes:
        wins, losses = to_int(outcomes.get("wins")), to_int(outcomes.get("losses"))
        if wins + losses:
            parts.append("Win rate: %.1f%% (%dW-%dL)" % (100.0 * wins / (wins + losses), wins, losses))
        else:
            parts.append("Win rate: n/a (no games this season)")
    if "kills" in stats or "deaths" in stats:
        kills, deaths = to_int(stats.get("kills")), to_int(stats.get("deaths"))
        if deaths:
            parts.append("K/D: %.2f (%d/%d)" % (kills / deaths, kills, deaths))
        else:
            parts.append("K/D: n/a (%d kills, %d deaths)" % (kills, deaths))
    board = str(profile.get("board_id") or "")
    return "   |   ".join(parts) + (("   [board: " + board + "]") if board else "")


def fetch_rank(profile_id, auth, session_id, app_id):
    """Documented read-only rank route. Returns the reply, None to try later, or raises RankRefused."""
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    own_profile = os.environ.get("UBI_OWN_PROFILE_ID", "").strip()
    if own_profile:
        headers["ubi-profileid"] = own_profile
    url = RANK_URL.format(space=SIEGE_PRIMARY_SPACE_ID)
    try:
        r = requests.get(url, params={"platform_families": "pc", "profile_ids": profile_id},
                         headers=clean(headers), timeout=20)
    except requests.RequestException:
        return None
    if r.status_code in (401, 403):
        raise RankRefused("Rank lookup refused (HTTP " + str(r.status_code) + ")." + reply_hint(r))
    if r.status_code == 429 or r.status_code >= 500:
        return None
    if r.status_code != 200:
        raise RankRefused("Rank lookup failed (HTTP " + str(r.status_code) + ")." + reply_hint(r))
    try:
        return r.json()
    except ValueError:
        return None


MATCH_STATE_URL = "https://public-ubiservices.ubi.com/v1/profiles/{profile}/matches/precise/matchstate"


def fetch_match_state(profile_id, auth, session_id, app_id, platform="PC"):
    """EXPERIMENT: documented endpoint, but the reply's shape is NOT documented anywhere I could
    find, so this only fetches it -- it does not try to make sense of the reply. Same error
    handling as the other fetch_* functions: raises AuthError on 401/403, RetryLater on
    429/5xx/network trouble, RuntimeError on any other non-200."""
    headers = {
        "Authorization": auth,
        "Ubi-SessionId": session_id,
        "Ubi-AppId": app_id,
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    own_profile = os.environ.get("UBI_OWN_PROFILE_ID", "").strip()
    if own_profile:
        headers["ubi-profileid"] = own_profile
    url = MATCH_STATE_URL.format(profile=profile_id)
    try:
        r = requests.get(url, params={"platform": platform}, headers=clean(headers), timeout=20)
    except requests.RequestException:
        raise RetryLater()
    if r.status_code in (401, 403):
        raise AuthError()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise RetryLater(wait)
    if r.status_code >= 500:
        raise RetryLater()
    if r.status_code != 200:
        raise RuntimeError("Unexpected HTTP status " + str(r.status_code) + reply_hint(r))
    try:
        return r.json()
    except ValueError:
        raise RetryLater()


ID_LIKE_KEYS = ("profileid", "playerid", "userid")
NAME_LIKE_KEYS = ("nameonplatform", "username", "name", "displayname", "gamertag")


def guess_match_players(node, found=None):
    """GUESS ONLY: walks the reply looking for dicts that have both an id-like field and a
    name-like field, and collects (name, id) pairs. The field names are guesses, since the
    reply's shape is not documented. May find nothing, may find junk; always check raw_text too."""
    if found is None:
        found = []
    if isinstance(node, dict):
        lower = {str(k).lower(): v for k, v in node.items()}
        id_val = next((lower[k] for k in ID_LIKE_KEYS if k in lower and isinstance(lower[k], str)), None)
        name_val = next((lower[k] for k in NAME_LIKE_KEYS if k in lower and isinstance(lower[k], str)), None)
        if id_val and name_val:
            found.append((name_val, id_val))
        for value in node.values():
            guess_match_players(value, found)
    elif isinstance(node, list):
        for value in node:
            guess_match_players(value, found)
    return found


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = [a for a in sys.argv[1:] if a.startswith("--")]
    if not args:
        sys.exit("Usage: python siege_presence.py PROFILE_UUID [--once] [--raw]")
    profile_id = args[0]

    online_mode = "--online" in flags
    introspect_mode = "--introspect" in flags
    query_mode = "--query" in flags or introspect_mode
    if query_mode:
        # run.bat always passes --online; the experimental modes must win over it.
        online_mode = False
    no_hash_needed = online_mode or query_mode
    app_id = os.environ.get("UBI_APP_ID", "").strip()
    query_hash = os.environ.get("UBI_QUERY_HASH", "").strip() if no_hash_needed else need("UBI_QUERY_HASH")
    extra_space = os.environ.get("SIEGE_SPACE_ID", "").strip()
    space_id = SIEGE_SPACE_IDS + ((extra_space,) if extra_space else ())

    query_text = GUESSED_QUERY
    if query_mode and not introspect_mode:
        query_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), "query.txt")
        if os.path.exists(query_file):
            with open(query_file, "r", encoding="utf-8") as f:
                query_text = f.read()
            print(stamp() + "  Using the query from query.txt.")
        else:
            print(stamp() + "  EXPERIMENT: using a guessed query. Field names may be wrong.")

    try:
        poll = max(30, int(os.environ.get("POLL_SECONDS", "60")))
    except ValueError:
        poll = 60

    # Manual mode: use a ticket and session ID copied from your own browser (no login call).
    manual_auth = os.environ.get("UBI_AUTHORIZATION", "").strip()
    manual_sid = os.environ.get("UBI_SESSION_ID", "").strip()
    manual = bool(manual_auth)
    if manual:
        info = ticket_info(manual_auth)
        manual_sid = manual_sid or str(info.get("sid") or "")
        app_id = app_id or str(info.get("aid") or "")
        auth, session_id = manual_auth, manual_sid
        email = password = ""
        print(stamp() + "  Using the ticket from run.bat (no login).")
    else:
        email = os.environ.get("UBI_EMAIL", "").strip() or input("Ubisoft email: ").strip()
        password = os.environ.get("UBI_PASSWORD", "") or getpass.getpass("Ubisoft password (hidden while typing): ")
        try:
            auth, session_id = login(email, password, app_id)
        except LoginError as e:
            sys.exit(str(e))
        print(stamp() + "  Logged in.")
    if not app_id:
        sys.exit("Missing setting: UBI_APP_ID (check run.bat)")
    last_login = time.time()

    last = None
    last_change = time.time()
    webhook = os.environ.get("DISCORD_WEBHOOK_URL", "").strip()
    friend_name = os.environ.get("FRIEND_NAME", "").strip() or "Your friend"
    if webhook and not webhook.startswith(DISCORD_PREFIXES):
        print(stamp() + "  DISCORD_WEBHOOK_URL does not look like a Discord webhook address. "
              "Discord updates are off for this run.")
        webhook = ""
    discord_pause_until = 0.0
    if webhook:
        print(stamp() + "  Discord updates are on.")
    bot_token = os.environ.get("DISCORD_BOT_TOKEN", "").strip()
    channel_id = os.environ.get("DISCORD_CHANNEL_ID", "").strip() or DEFAULT_CHANNEL_ID
    if bot_token and not channel_id.isdigit():
        print(stamp() + "  DISCORD_CHANNEL_ID must be a number (the channel's ID). "
              "The Discord bot is off for this run.")
        bot_token = ""
    bot_message_id = read_message_id() if bot_token else ""
    bot_pause_until = 0.0
    if bot_token:
        print(stamp() + "  Discord bot is on.")
    rank_on = query_mode and not introspect_mode and "--norank" not in flags
    last_rank_time = 0.0
    last_rank_text = None
    fail_wait = poll
    while True:
        try:
            if online_mode:
                payload = fetch_online(profile_id, auth, session_id, app_id)
            elif query_mode:
                payload = fetch_query(profile_id, auth, session_id, app_id,
                                      INTROSPECT_QUERY if introspect_mode else query_text,
                                      introspect=introspect_mode)
            else:
                payload = fetch(profile_id, auth, session_id, app_id, query_hash)
            fail_wait = poll
            wait = poll

            if introspect_mode:
                # Prints Ubisoft's own description of its fields. No ticket or session values.
                print(json.dumps(payload, indent=2)[:20000])
                return

            problem = None if online_mode else graphql_error(payload)
            if problem:
                print(stamp() + "  Ubisoft returned an error: " + problem)
                if query_mode:
                    print("Ubisoft rejected part of the query. Ubisoft has turned off field listing "
                          "(introspection), so the script cannot look up the right names. Stopping.")
                else:
                    print("The query hash may be wrong or retired. Stopping.")
                sys.exit(1)

            if "--raw" in flags:
                if online_mode:
                    print(json.dumps(payload, indent=2))
                else:
                    user = find_user(payload, profile_id)
                    print(json.dumps((user or {}).get("richPresences"), indent=2))
                return

            if online_mode:
                status = online_status(payload, profile_id, space_id)
            else:
                status = describe_state(pick_status(payload, profile_id, space_id))
            if status != last:
                now = time.time()
                lasted = ""
                if last is not None:
                    lasted = format_duration(now - last_change)
                    print(stamp() + "  (the previous state lasted " + lasted + ")")
                print(stamp() + "  " + status)
                if webhook and now >= discord_pause_until:
                    text = "**" + friend_name + "**: " + status
                    if lasted:
                        text += "\n_Previous state lasted " + lasted + "._"
                    outcome, pause = send_discord(webhook, text)
                    if outcome == "stop":
                        print(stamp() + "  Discord refused the webhook (wrong or deleted address?). "
                              "Discord updates are off for this run.")
                        webhook = ""
                    elif outcome == "later":
                        print(stamp() + "  Could not post to Discord this time; skipped that message.")
                        discord_pause_until = now + pause
                if bot_token and now >= bot_pause_until:
                    live_text = ("**" + friend_name + "**\n" + status
                                 + "\nLast change: <t:" + str(int(now)) + ":R>")
                    outcome, pause, new_id = update_live_message(bot_token, channel_id,
                                                                  live_text, bot_message_id)
                    if new_id and new_id != bot_message_id:
                        bot_message_id = new_id
                        write_message_id(new_id)
                    if outcome == "stop":
                        print(stamp() + "  Discord refused the bot (wrong token, channel ID or "
                              "missing permissions). The Discord bot is off for this run.")
                        bot_token = ""
                    elif outcome == "later":
                        print(stamp() + "  Could not update the Discord message this time; skipped.")
                        bot_pause_until = now + pause
                last = status
                last_change = now

            if rank_on and time.time() - last_rank_time >= RANK_REFRESH:
                last_rank_time = time.time()
                rank_payload = None
                try:
                    rank_payload = fetch_rank(profile_id, auth, session_id, app_id)
                except RankRefused as e:
                    print(stamp() + "  " + str(e) + " Rank and stats are skipped for this run.")
                    rank_on = False
                if rank_payload is not None:
                    text = rank_line(rank_payload)
                    if text is None:
                        with open("rank_reply.json", "w", encoding="utf-8") as f:
                            json.dump(rank_payload, f, indent=2)
                        print(stamp() + "  Rank reply came back in a shape the script does not "
                              "recognize (or the player hides their stats). Saved it to "
                              "rank_reply.json. Rank is skipped for this run.")
                        rank_on = False
                    elif text != last_rank_text:
                        print(stamp() + "  " + text)
                        last_rank_text = text
        except AuthError:
            if manual:
                sys.exit("Ubisoft refused the ticket from run.bat (401/403). It may have expired, "
                         "or (for --query / --introspect) this route may not accept this ticket. "
                         "Stopping, not retrying. Copy fresh values from your browser into run.bat "
                         "if it expired.")
            if time.time() - last_login < MIN_RELOGIN_GAP:
                sys.exit("Ubisoft refused the ticket again soon after logging in (401/403). "
                         "Stopping so the account is not hammered. Check the app ID and hash.")
            print(stamp() + "  Ticket expired. Logging in again.")
            try:
                auth, session_id = login(email, password, app_id)
            except LoginError as e:
                sys.exit(str(e))
            last_login = time.time()
            wait = 5
        except RetryLater as e:
            wait = e.wait or fail_wait
            fail_wait = min(fail_wait * 2, 600)
            print(stamp() + "  Ubisoft is busy or unreachable. Trying again in " + str(wait) + "s.")
        except RuntimeError as e:
            sys.exit(str(e))

        if "--once" in flags:
            return
        time.sleep(wait)


if __name__ == "__main__":
    main()
