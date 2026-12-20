"""Name check bot: a small Discord bot with one job, checking if Ubisoft usernames are taken.

Commands (owner only):
  /checkname      opens a box: paste a long list of names (one per line, or separated by commas
                  or spaces). The bot tries every one and sends you the results in a private
                  message (a text file with everything, plus the free names in the message).
  /ticket         paste a fresh Ubisoft ticket (a pop-up form)

The ticket renews itself IF you give the bot a remember-me ticket (UBI_REMEMBER_TICKET or
remember.txt). That renewal is UNTESTED (the same method as in the siege bot). If Ubisoft's filter
answers it (HTTP 403 / a web page) the bot stops renewing for good and you use /ticket again.

It uses an unofficial Ubisoft lookup with the owner's OWN login ticket, copied from their own
browser. It is UNTESTED against the real service when this was written. "Nobody has that name"
does NOT promise the name can be used: Ubisoft can still refuse a name for its own rules.

Railway variables:
  DISCORD_BOT_TOKEN    the bot's token (required)
  OWNER_ID             your Discord user ID (required)
  UBI_AUTHORIZATION    a first ticket, e.g. Ubi_v1 t=... (optional; /ticket can set it instead)
  UBI_REMEMBER_TICKET  your remember-me ticket, for automatic renewal (optional, untested)
  NAME_GAP_SECONDS     pause between two lookups (default 3, never lower than 2)
  DATA_DIR             a Railway volume path such as /data, so /ticket survives restarts (optional)
  UBI_PLATFORM_APP_ID  optional extra header some lookups need
"""

import asyncio
import base64
import io
import json
import os
import re
import time
from datetime import datetime

import discord
import requests
from discord import app_commands

LOOKUP_URL = "https://public-ubiservices.ubi.com/v3/profiles"
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or "."
TICKET_FILE = os.path.join(DATA_DIR, "ticket.txt")
try:
    GAP_SECONDS = max(2.0, float(os.environ.get("NAME_GAP_SECONDS", "3")))
except ValueError:
    GAP_SECONDS = 3.0    # pause between two lookups
VERSION = "v9"
DEFAULT_APP_ID = os.environ.get("UBI_APP_ID", "").strip() or "e3d5ea9e-50bd-43b7-88bf-39794f4e3d40"  # Siege PC
MAX_NAMES = 300          # per run (300 names take about 15 minutes)
SESSIONS_URL = "https://public-ubiservices.ubi.com/v3/profiles/sessions"
REMEMBER_FILE = os.path.join(DATA_DIR, "remember.txt")
RENEW_EVERY = 5400       # seconds: renew the ticket every 90 minutes
MAIN_AUTH_APP_ID = "4391c956-8943-48eb-8859-07b0778f47b9"   # "Main Auth" in the docs


def stamp():
    return datetime.now().strftime("%H:%M:%S")


# ---------- the ticket ----------
def ticket_info(auth):
    """Reads the unencrypted first part of a ticket, which names its session and app IDs."""
    try:
        token = auth.split("t=", 1)[1] if "t=" in auth else auth
        head = token.split(".", 1)[0]
        head += "=" * (-len(head) % 4)
        data = json.loads(base64.urlsafe_b64decode(head.encode("ascii")))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def normalize_ticket(raw):
    """Cleans a pasted ticket. Returns (ticket, problem). The problem never contains the ticket."""
    text = "".join(str(raw).split()).strip("\"'")
    if text.lower().startswith("ubi_v1t="):
        text = "Ubi_v1 t=" + text[8:]
    elif text.startswith("t="):
        text = "Ubi_v1 " + text
    if not text.startswith("Ubi_v1 t="):
        return "", "That does not look like a ticket. It should start with Ubi_v1 t="
    info = ticket_info(text)
    if not info.get("sid") or not info.get("aid"):
        return "", ("I could not read a session out of that. Copy the WHOLE Authorization "
                    "value from your browser, including the dots.")
    return text, ""


def load_ticket():
    try:
        with open(TICKET_FILE, "r", encoding="utf-8") as f:
            text, problem = normalize_ticket(f.read())
            if not problem:
                return text
    except OSError:
        pass
    text, problem = normalize_ticket(os.environ.get("UBI_AUTHORIZATION", ""))
    return "" if problem else text


def save_ticket(ticket):
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        temp = TICKET_FILE + ".new"
        with open(temp, "w", encoding="utf-8") as f:
            f.write(ticket)
        os.replace(temp, TICKET_FILE)
        return True
    except OSError:
        return False


# ---------- renewing the ticket (UNTESTED) ----------
class RenewProblem(Exception):
    def __init__(self, message, blocked=False, temporary=False):
        super().__init__(message)
        self.message = message
        self.blocked = blocked       # Ubisoft's filter answered: never try again
        self.temporary = temporary   # network problem or Ubisoft busy: try again later


def read_remember():
    try:
        with open(REMEMBER_FILE, "r", encoding="utf-8") as f:
            return f.read().strip()
    except OSError:
        return os.environ.get("UBI_REMEMBER_TICKET", "").strip()


def save_remember(value):
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        temp = REMEMBER_FILE + ".new"
        with open(temp, "w", encoding="utf-8") as f:
            f.write(value)
        os.replace(temp, REMEMBER_FILE)
    except OSError:
        print(stamp() + "  Could not save remember.txt (check DATA_DIR).")


def renew(remember, app_id):
    """UNTESTED: swaps a remember-me ticket for a fresh ticket. Returns (ticket, new remember
    ticket). The docs say a rememberMeTicket is used "the same way you would a normal ticket
    exchange", so the FIRST try is POST /v3/profiles/sessions with "Ubi_v1 t=<remember>". Only if
    Ubisoft answers 401 to that is the other known format ("rm_v1 t=") tried, once. If both are
    refused, the remember-me ticket is treated as dead and renewal stops until you give a new one.
    A 403 web page from Ubisoft's filter stops renewal for good. Never prints a ticket."""
    last = 0
    # Docs: a remember-me login goes through Main Auth, so that app ID comes first. Then the
    # other known format on Main Auth, then (only if different) the ticket's own app ID.
    attempts = [("Ubi_v1 t=", MAIN_AUTH_APP_ID), ("rm_v1 t=", MAIN_AUTH_APP_ID)]
    if app_id and app_id != MAIN_AUTH_APP_ID:
        attempts.append(("Ubi_v1 t=", app_id))
    for scheme, try_app in attempts:
        headers = {
            "Authorization": scheme + remember,
            "Ubi-AppId": try_app,
            "Ubi-RequestedPlatformType": "uplay",
            "Ubi-LocaleCode": "en-US",
            "User-Agent": "Mozilla/5.0",
            "Content-Type": "application/json",
        }
        try:
            r = requests.post(SESSIONS_URL, json={"rememberMe": True},
                              headers={k: v for k, v in headers.items() if v}, timeout=20)
        except requests.RequestException:
            raise RenewProblem("Could not reach Ubisoft to renew the ticket.", temporary=True)
        if r.status_code == 429 or r.status_code >= 500:
            raise RenewProblem("Ubisoft is busy (HTTP " + str(r.status_code) + ").", temporary=True)
        if r.status_code == 403 and "json" not in r.headers.get("Content-Type", "").lower():
            raise RenewProblem("Ubisoft's filter blocked the renewal (HTTP 403, a web page). "
                               "Automatic renewal is switched off. Use /ticket.", blocked=True)
        last = r.status_code
        if r.status_code == 401:
            continue                      # wrong ticket or wrong format: try the next format
        if r.status_code != 200:
            raise RenewProblem("Ubisoft refused the remember-me ticket (HTTP " + str(r.status_code) + ").")
        try:
            data = r.json()
        except ValueError:
            raise RenewProblem("Ubisoft's renewal answer could not be read.", temporary=True)
        if not isinstance(data, dict) or not data.get("ticket"):
            raise RenewProblem("Ubisoft's renewal answer had no ticket.")
        return "Ubi_v1 t=" + str(data["ticket"]), str(data.get("rememberMeTicket") or remember)
    raise RenewProblem("Ubisoft rejected the remember-me ticket in both formats (HTTP " + str(last)
                       + "). It is probably expired or already replaced, so renewal is switched "
                       "off until you give it a new one.", blocked=True)


# ---------- the lookup ----------
class AuthRefused(Exception):
    pass


class Busy(Exception):
    pass


def lookup(name, ticket):
    """Returns "taken", "free" or "unknown" for one name. Raises AuthRefused or Busy.
    Runs in a worker thread."""
    info = ticket_info(ticket)
    headers = {
        "Authorization": ticket,
        "Ubi-SessionId": str(info.get("sid") or ""),
        "Ubi-AppId": str(info.get("aid") or ""),
        "Ubi-RequestedPlatformType": "uplay",
        "Ubi-LocaleCode": "en-US",
        "User-Agent": "Mozilla/5.0",
        "Content-Type": "application/json",
    }
    extra = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
    if extra:
        headers["x-platform-appid"] = extra
    headers = {k: v for k, v in headers.items() if v}
    try:
        r = requests.get(LOOKUP_URL, params={"nameOnPlatform": name, "platformType": "uplay"},
                         headers=headers, timeout=20)
    except requests.RequestException:
        raise Busy()
    print(stamp() + "  Lookup answered HTTP " + str(r.status_code) + ".")
    if r.status_code in (401, 403):
        raise AuthRefused()
    if r.status_code == 429 or r.status_code >= 500:
        raise Busy()
    if r.status_code != 200:
        return "unknown"
    try:
        data = r.json()
    except ValueError:
        return "unknown"
    profiles = data.get("profiles") if isinstance(data, dict) else None
    if not isinstance(profiles, list):
        return "unknown"
    wanted = name.lower()
    for item in profiles:
        if isinstance(item, dict) and str(item.get("nameOnPlatform") or "").lower() == wanted:
            return "taken"
    return "free"


# ---------- the bot ----------
class NameBot(discord.Client):
    def __init__(self):
        super().__init__(intents=discord.Intents.none())
        self.tree = app_commands.CommandTree(self)
        self.ticket = load_ticket()
        self.remember = read_remember()
        self.renew_off = False          # set when Ubisoft's filter blocked a renewal
        self.renew_note = ""
        self.ticket_seen = None         # the renewal clock counts from when a ticket first appears
        self.ticket_since = time.time()
        self.owner_id = int(os.environ.get("OWNER_ID", "0") or 0)
        self.lock = asyncio.Lock()
        self.stop_requested = False     # set by /stop; the running check ends after the current name
        self.tasks = set()              # keeps running checks from being garbage collected

    async def setup_hook(self):
        await self.tree.sync()
        asyncio.create_task(self.renew_loop())

    def can_renew(self):
        return bool(self.remember) and not self.renew_off

    async def renew_ticket(self):
        """Tries one renewal. Returns True if client.ticket is now a fresh ticket."""
        if not self.can_renew():
            return False
        app_id = str(ticket_info(self.ticket).get("aid") or "") or DEFAULT_APP_ID
        try:
            ticket, remember = await asyncio.to_thread(renew, self.remember, app_id)
        except RenewProblem as e:
            print(stamp() + "  Renewal failed: " + e.message)
            self.renew_note = e.message
            if e.blocked:
                self.renew_off = True
            return False
        _, problem = normalize_ticket(ticket)
        if problem:
            self.renew_note = "Ubisoft's renewed ticket could not be read."
            return False
        self.ticket, self.ticket_seen, self.ticket_since = ticket, ticket, time.time()
        self.renew_note = ""
        if remember and remember != self.remember:
            self.remember = remember
            save_remember(remember)
        save_ticket(ticket)
        print(stamp() + "  Renewed the ticket.")
        return True

    async def renew_loop(self):
        await self.wait_until_ready()
        while True:
            await asyncio.sleep(60)
            if self.ticket != self.ticket_seen:        # a pasted or new ticket restarts the clock
                self.ticket_seen, self.ticket_since = self.ticket, time.time()
                continue
            if self.can_renew() and time.time() - self.ticket_since > RENEW_EVERY:
                self.ticket_since = time.time()         # one try per 90 minutes, pass or fail
                async with self.lock:
                    await self.renew_ticket()

    async def on_ready(self):
        if not self.ticket and self.can_renew():
            await self.renew_ticket()       # no ticket yet, but a remember-me ticket: get one
        print(stamp() + "  Name check bot " + VERSION + " is online. Ticket loaded: "
              + ("yes" if self.ticket else "no") + ". Remember-me ticket: "
              + ("yes" if self.remember else "no") + ".")


client = NameBot()


def is_owner(user):
    return client.owner_id != 0 and user.id == client.owner_id


class TicketModal(discord.ui.Modal, title="Paste a fresh Ubisoft ticket"):
    ticket = discord.ui.TextInput(label="Ticket (starts with Ubi_v1 t=)",
                                  style=discord.TextStyle.paragraph, max_length=4000)

    async def on_error(self, interaction: discord.Interaction, error: Exception):
        print(stamp() + "  Form error: " + type(error).__name__ + ": " + str(error)[:300])
        try:
            await interaction.response.send_message("Something went wrong (" + type(error).__name__
                                                    + "). See the Railway logs.", ephemeral=True)
        except discord.HTTPException:
            pass

    async def on_submit(self, interaction: discord.Interaction):
        if not is_owner(interaction.user):
            await interaction.response.send_message("Only the owner can do this.", ephemeral=True)
            return
        text, problem = normalize_ticket(self.ticket.value)
        if problem:
            await interaction.response.send_message(problem, ephemeral=True)
            return
        client.ticket = text
        client.ticket_seen, client.ticket_since = text, time.time()
        saved = save_ticket(text)
        await interaction.response.send_message(
            "Ticket saved. It lasts roughly 3 hours." + ("" if saved else
            " (I could not save it to disk, so it is forgotten if the bot restarts.)"),
            ephemeral=True)


@client.tree.command(name="ticket", description="Owner only: paste a fresh Ubisoft ticket")
async def ticket_command(interaction: discord.Interaction):
    if not is_owner(interaction.user):
        await interaction.response.send_message("Only the owner can use this.", ephemeral=True)
        return
    await interaction.response.send_modal(TicketModal())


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


async def deliver(user, interaction, text, data=None):
    """Sends the results by private message (they can take longer than Discord lets a slash
    command reply). Falls back to the slash command's follow-up if DMs are closed."""
    file = (discord.File(io.BytesIO(data.encode("utf-8")), filename="name_results.txt")
            if data else None)
    try:
        await user.send(text[:1900], file=file) if file else await user.send(text[:1900])
        return
    except discord.HTTPException:
        pass
    try:
        file = (discord.File(io.BytesIO(data.encode("utf-8")), filename="name_results.txt")
                if data else None)
        if file:
            await interaction.followup.send(text[:1900], file=file, ephemeral=True)
        else:
            await interaction.followup.send(text[:1900], ephemeral=True)
    except discord.HTTPException:
        print(stamp() + "  Could not deliver the results (DMs closed and the reply expired).")


def progress_text(done, total, current, free, taken, unknown, last=""):
    """The live progress message: a bar, the counts, and the last name checked."""
    filled = int(20 * done / total) if total else 0
    text = ("\U0001F50E **Checking names...** " + str(done) + "/" + str(total) + "\n`"
            + "\u2588" * filled + "\u2591" * (20 - filled) + "`\n"
            "\u2705 free: " + str(len(free)) + "   \u274C taken: " + str(len(taken))
            + "   \u2753 unclear: " + str(len(unknown)))
    if last:
        text += "\nLast: " + last
    elif current:
        text += "\nNow checking: " + current
    if free:
        shown = ", ".join(free)
        text += "\nFree so far: " + (shown if len(shown) < 600 else "..." + shown[-600:])
    return text[:1900]


async def run_check(user, interaction, names, skipped):
    free, taken, unknown, stop = [], [], [], ""
    done = 0
    # A live progress message, in a private message if possible, otherwise in the command reply.
    progress = None
    try:
        progress = await user.send(progress_text(0, len(names), names[0], free, taken, unknown))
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
    async with client.lock:                       # one run at a time
        for i, name in enumerate(names):
            if client.stop_requested:
                stop = "You stopped the check with /stop."
                break
            if i:
                await asyncio.sleep(GAP_SECONDS)
            if client.stop_requested:
                stop = "You stopped the check with /stop."
                break
            result = None
            for attempt in range(2):
                try:
                    result = await asyncio.to_thread(lookup, name, client.ticket)
                    break
                except AuthRefused:
                    # The ticket may have run out: renew once and try this name again.
                    if attempt == 0 and await client.renew_ticket():
                        continue
                    stop = ("Ubisoft refused the ticket (401/403). It has probably expired: paste a "
                            "fresh one with /ticket"
                            + (" (renewal: " + client.renew_note + ")" if client.renew_note else "")
                            + ".")
                    break
                except Busy:
                    stop = "Ubisoft is busy or limiting requests, so I stopped. Try again in a few minutes."
                    break
            if stop:
                break
            done += 1
            (taken if result == "taken" else free if result == "free" else unknown).append(name)
            word = {"taken": "taken", "free": "FREE"}.get(result, "unclear")
            print(stamp() + "  [" + str(done) + "/" + str(len(names)) + "] " + name + ": " + word)
            await show(progress_text(done, len(names), "", free, taken, unknown,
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
    report = "\n".join(lines)
    head = "**Name check finished.** " + str(len(free)) + " free, " + str(len(taken)) + " taken"
    head += ", " + str(len(unknown)) + " unclear." if unknown else "."
    if stop:
        head += "\n\u26D4 " + stop
    if free:
        shown = ", ".join(free)
        head += "\n\u2705 Free: " + (shown if len(shown) < 1200 else shown[:1200] + " ... (see the file)")
    head += ("\n\u2139\uFE0F \"Free\" is not a promise you can use the name: Ubisoft can still refuse "
             "a name for its own rules. Confirm on Ubisoft's own page.")
    await deliver(user, interaction, head, report)


class NamesModal(discord.ui.Modal, title="Check Ubisoft usernames"):
    names = discord.ui.TextInput(label="Names (one per line, or use commas)",
                                 style=discord.TextStyle.paragraph, max_length=4000)

    async def on_error(self, interaction: discord.Interaction, error: Exception):
        print(stamp() + "  Form error: " + type(error).__name__ + ": " + str(error)[:300])
        try:
            await interaction.response.send_message("Something went wrong (" + type(error).__name__
                                                    + "). See the Railway logs.", ephemeral=True)
        except discord.HTTPException:
            pass

    async def on_submit(self, interaction: discord.Interaction):
        if not is_owner(interaction.user):
            await interaction.response.send_message("Only the owner can do this.", ephemeral=True)
            return
        names, skipped = parse_names(self.names.value)
        if not names:
            await interaction.response.send_message(
                "I found no usable names. Names are 3 to 15 letters, digits . _ -", ephemeral=True)
            return
        if not client.ticket and client.can_renew():
            await interaction.response.defer(ephemeral=True)
            got = await client.renew_ticket()
            if not got:
                await interaction.followup.send(
                    "I have no ticket and the renewal failed: " + (client.renew_note or "unknown")
                    + "\nUse **/ticket** and paste a fresh one.", ephemeral=True)
                return
            respond = interaction.followup.send
        else:
            respond = interaction.response.send_message
        if not client.ticket:
            await respond("I have no ticket yet. Use **/ticket** and paste a fresh one.",
                          ephemeral=True)
            return
        if client.lock.locked():
            await respond("A check is already running. Wait for its results first.",
                          ephemeral=True)
            return
        if len(names) > MAX_NAMES:
            skipped += ["(over the limit of " + str(MAX_NAMES) + ": " + str(len(names) - MAX_NAMES)
                        + " more names not checked)"]
            names = names[:MAX_NAMES]
        minutes = max(1, round(len(names) * (GAP_SECONDS + 0.5) / 60))
        await respond(
            "Checking **" + str(len(names)) + "** names. This takes about **" + str(minutes)
            + " min**. I will send you the results in a private message when it is done "
            "(open your DMs from this server, or I will reply here instead).", ephemeral=True)
        user = interaction.user
        task = asyncio.create_task(run_check(user, interaction, names, skipped))
        client.tasks.add(task)
        task.add_done_callback(client.tasks.discard)


@client.tree.command(name="checkname",
                     description="Owner only: paste a list of Ubisoft usernames and check them all")
async def checkname(interaction: discord.Interaction):
    if not is_owner(interaction.user):
        await interaction.response.send_message("Only the owner can use this.", ephemeral=True)
        return
    await interaction.response.send_modal(NamesModal())


@client.tree.command(name="stop", description="Owner only: stop the name check that is running")
async def stop_command(interaction: discord.Interaction):
    if not is_owner(interaction.user):
        await interaction.response.send_message("Only the owner can use this.", ephemeral=True)
        return
    if not client.lock.locked():
        await interaction.response.send_message("No check is running right now.", ephemeral=True)
        return
    client.stop_requested = True
    await interaction.response.send_message(
        "Stopping after the name being checked. You will get the results so far in a private "
        "message in a few seconds.", ephemeral=True)


@client.tree.error
async def on_command_error(interaction: discord.Interaction, error):
    """Without this, a crash inside a command only shows Discord's "did not respond"."""
    print(stamp() + "  Command error: " + type(error).__name__ + ": " + str(error)[:300])
    text = "Something went wrong (" + type(error).__name__ + "). The details are in the Railway logs."
    try:
        if interaction.response.is_done():
            await interaction.followup.send(text, ephemeral=True)
        else:
            await interaction.response.send_message(text, ephemeral=True)
    except discord.HTTPException:
        pass


def main():
    token = os.environ.get("DISCORD_BOT_TOKEN", "").strip()
    if not token or not os.environ.get("OWNER_ID", "").strip().isdigit():
        raise SystemExit("Set DISCORD_BOT_TOKEN and OWNER_ID in the Railway variables.")
    client.run(token)


if __name__ == "__main__":
    main()
