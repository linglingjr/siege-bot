"""Siege presence Discord bot (slash commands), with one status board PER CHANNEL.

Each channel that you /track someone in gets its own ONE message: a dark picture table with each
player's profile picture, name, state and activity. Under the picture there is one button per
tracked player ("\U0001F514 Name"). Anyone can press it to be pinged when that player starts
queuing (press again to turn it off). The ping is posted in that board's channel and deletes
itself after 30 seconds.

Boards are independent: every channel has its own list of players, its own message and its own
buttons. The same player can be tracked in several channels. The bot still sends only ONE Ubisoft
presence request per round, for every player on every board combined (each player once).

K/D AND W/L: every STATS_REFRESH seconds (10 minutes) the bot also asks Ubisoft's documented
ranked-skill route for the current ranked season (all tracked players in one or two requests)
and shows rank, K/D and win rate (W/L) on each player's row. This is UNTESTED against the real
service. That route wants a ticket made for Ubisoft's main-auth app (the docs say a ticket made
for another app gets a 401). If your ticket is for another app, the bot makes ONE documented
"ticket exchange" request (POST /v3/profiles/sessions with your ticket and the main-auth app ID)
and uses the result only for the rank route, in memory only. It repeats the exchange when that
ticket runs out (at most once every 10 minutes, and it switches itself off after 3 refusals in a
row). If Ubisoft's bot filter answers the exchange (a 403 with a non-JSON reply), the bot stops
trying until it is restarted. Either way, if the rank route does not work the rows simply show
no stats (the board footer says why) and presence tracking carries on as normal.
K/D = kills / deaths and W/L = wins / (wins + losses), both for the current ranked season only.

Type these in the channel you want to use:
    /track player [name]  -> player can be a Ubisoft username OR a profile ID.
                             The first /track in a channel posts that channel's status message;
                             later /track commands in the SAME channel add a person to it
    /untrack player       -> stops tracking in THIS channel (the message is deleted when nobody
                             is left in this channel)
    /tracking             -> lists what is tracked in THIS channel
    /ticket               -> OWNER ONLY (needs ALERT_USER_ID): opens a box where you paste a fresh
                             ticket from your browser. The bot saves it to ticket.txt and resumes
                             at once, with no redeploy. Nothing is posted in the channel.

The ticket lives in ticket.txt, next to this script, not in run_bot.bat. The first time you run
this, if ticket.txt does not exist yet, it is created from UBI_AUTHORIZATION in run_bot.bat (if
set). After that, ticket.txt is what the bot reads. When Ubisoft refuses the ticket (401/403),
every board shows "Tracking stopped" and the bot waits; paste a fresh ticket into ticket.txt
(replace the whole line, keep the "Ubi_v1 t=" start) and save, and tracking resumes on its own
within about 10 seconds, with no restart. The ticket is never sent anywhere but Ubisoft, never
printed, and never saved in tracked.json.

AUTOMATIC LOGIN (optional): if UBI_EMAIL and UBI_PASSWORD are set, the bot logs in by itself when
it starts (if there is no working ticket) and again every time Ubisoft refuses the ticket, so
nobody has to paste tickets. It never logs in more often than every 10 minutes, and it switches
itself off after 3 failed logins in a row (so a wrong password cannot hammer the account). It
cannot enter a 2-step verification code, so turn 2-step verification off for that account. The
ticket from a login is kept in memory only, never written to disk. ticket.txt / UBI_AUTHORIZATION
still work as a manual fallback.

Settings come from environment variables set in run_bot.bat:
    UBI_EMAIL           optional: the Ubisoft account email, for automatic login
    UBI_PASSWORD        optional: its password (treat it like the bot token; never share it)
    UBI_APP_ID          optional: app ID sent when logging in (default: the one inside your
                        ticket, else the Siege PC app ID)
    UBI_AUTHORIZATION   copied into ticket.txt the first time, and again whenever you CHANGE it
                        (on Railway: change the variable and redeploy, no file editing needed)
    ALERT_USER_ID       optional: your Discord user ID (a number). When the ticket expires the
                        bot posts an alert in the first board's channel and pings you
    DISCORD_BOT_TOKEN   your bot's token (it is a password; never share it)
    POLL_SECONDS        optional (default 25, never lower than 25)
    UBI_PLATFORM_APP_ID optional (sent as x-platform-appid, same as siege_presence.py)
    DATA_DIR            optional: folder for ticket.txt and tracked.json (use a Railway volume)

This file needs siege_presence.py in the same folder. It waits (no repeated retrying) on 401/403
until ticket.txt is updated. The list of boards and players is saved in tracked.json (no ticket
or token inside it). An old tracked.json from the one-channel version is converted automatically.
The script never prints the ticket or the bot token.
"""
import asyncio
import base64
import hashlib
import io
import json
import os
import sys
import time
import uuid
from datetime import datetime, timezone
from typing import Optional

import discord
import requests
from discord import app_commands
from PIL import Image, ImageDraw, ImageFont

import siege_presence as sp

MAX_BUTTONS = 25  # Discord allows at most 25 buttons under one message
# UNTESTED guess: Ubisoft's public profile picture address. If it is wrong, Discord simply shows no picture.
AVATAR_URL = "https://ubisoft-avatars.akamaized.net/{pid}/default_146_146.png"
NOTIFY_DELETE_AFTER = 30   # seconds before a queue ping deletes itself
MAX_NOTIFY = 20           # people who can subscribe to one player
MIN_GAP = 25      # seconds between Ubisoft requests, never lower
FOLDER = os.path.dirname(os.path.abspath(__file__))
# DATA_DIR is where ticket.txt and tracked.json live. Locally this is just the script's own
# folder. On a host like Railway, set DATA_DIR to a mounted volume's path so both files survive
# a restart or redeploy; otherwise a redeploy wipes the ticket and the /track list.
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or FOLDER
DATA_FILE = os.path.join(DATA_DIR, "tracked.json")
TICKET_FILE = os.path.join(DATA_DIR, "ticket.txt")
REMEMBER_FILE = os.path.join(DATA_DIR, "remember.txt")  # the long-lived "remember me" ticket
SEED_FILE = os.path.join(DATA_DIR, "ticket_seed.txt")  # fingerprint (not the ticket) of the last UBI_AUTHORIZATION used
TICKET_CHECK_GAP = 10  # seconds between checks of ticket.txt while waiting for a fresh one

NAME_LOOKUP_URL = "https://public-ubiservices.ubi.com/v3/profiles"

RENEW_EVERY = 5400        # seconds; renew the ticket before it runs out (every 90 minutes)
RELOGIN_GAP = 600         # seconds; the bot never starts a login more often than this
NETWORK_RETRY_GAP = 60    # after a login that failed only for network/Ubisoft-busy reasons
MAX_LOGIN_FAILURES = 3    # failed logins in a row, then automatic login is switched off
EARLY_REFUSAL = 300       # a ticket from a login that is refused within this many seconds counts as a failed login

TICKET_REMIND_AFTER = 9000   # seconds (2.5 hours) before the "ticket may run out" ping
STATS_REFRESH = 600       # seconds between K/D and W/L lookups (they change slowly)
STATS_CHUNK = 10          # players per rank request (the route accepts a comma-separated batch)
STATS_BACKOFF = 3600      # after Ubisoft refuses the rank route, wait this long before asking again


class StatsRefused(Exception):
    """Ubisoft answered the rank route with a refusal. Never contains the ticket."""


def fetch_season_stats(pids, auth, session_id, app_id):
    """Documented read-only route: current ranked season for up to STATS_CHUNK players at once.

    UNTESTED against the real service. Returns the parsed reply. Raises StatsRefused on
    401/403/other non-200 (the caller backs off for an hour) and sp.RetryLater on 429/5xx/network
    trouble (the caller waits). Runs in a worker thread."""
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
    url = sp.RANK_URL.format(space=sp.SIEGE_PRIMARY_SPACE_ID)
    try:
        r = requests.get(url, params={"platform_families": "pc", "profile_ids": ",".join(pids)},
                         headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise sp.RetryLater()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise sp.RetryLater(wait)
    if r.status_code >= 500:
        raise sp.RetryLater()
    if r.status_code != 200:
        raise StatsRefused("HTTP " + str(r.status_code) + "." + sp.reply_hint(r))
    try:
        return r.json()
    except ValueError:
        raise sp.RetryLater()


MAIN_AUTH_APP_ID = "4391c956-8943-48eb-8859-07b0778f47b9"   # the app the rank route expects
EXCHANGE_MIN_GAP = 600           # seconds; never exchange more often than this
MAX_EXCHANGE_FAILURES = 3        # refused exchanges in a row, then exchanging is switched off
EXCHANGED_DEFAULT_LIFE = 7200    # seconds, used when Ubisoft's reply has no readable expiry time
EXCHANGE_REFRESH_MARGIN = 600    # get a new exchanged ticket this long before it runs out


class ExchangeProblem(Exception):
    """The ticket exchange did not give a ticket. blocked=True means Ubisoft's bot filter (not the
    ticket) answered, so the bot must stop trying. The message never contains the ticket."""

    def __init__(self, message, blocked=False):
        super().__init__(message)
        self.message = message
        self.blocked = blocked


def parse_expiry(text):
    """ISO-8601 time from Ubisoft's reply -> unix seconds, or 0.0 if it cannot be read."""
    try:
        moment = datetime.fromisoformat(str(text).replace("Z", "+00:00"))
        if moment.tzinfo is None:
            moment = moment.replace(tzinfo=timezone.utc)
        return moment.timestamp()
    except (ValueError, TypeError):
        return 0.0


def exchange_ticket(auth, session_id, target_app_id):
    """Swaps the current ticket for one made for another app (the documented "ticket exchange":
    POST /v3/profiles/sessions with the existing ticket and a different Ubi-AppId).

    UNTESTED against the real service; the docs do not show the exact reply. Returns
    (auth header value, session id, expiry as unix seconds or 0.0). Raises ExchangeProblem, or
    sp.RetryLater on 429/5xx/network trouble. Nothing here is ever printed. Runs in a worker thread."""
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
    except requests.RequestException:
        raise sp.RetryLater()
    kind = str(r.headers.get("Content-Type", "")).lower()
    if r.status_code == 429:
        try:
            wait = int(r.headers.get("Retry-After", ""))
        except ValueError:
            wait = None
        raise sp.RetryLater(wait)
    if r.status_code >= 500:
        raise sp.RetryLater()
    if (r.status_code == 403 and "json" not in kind) or ("html" in kind and r.status_code in (401, 403)):
        raise ExchangeProblem("Ubisoft's filter blocked the ticket exchange (HTTP "
                              + str(r.status_code) + ", the reply was not Ubisoft's usual JSON).",
                              blocked=True)
    if r.status_code != 200:
        raise ExchangeProblem("Ubisoft did not accept the ticket exchange (HTTP "
                              + str(r.status_code) + ")." + sp.reply_hint(r))
    try:
        data = r.json()
    except ValueError:
        raise ExchangeProblem("Ubisoft sent an exchange reply the bot could not read.")
    if not isinstance(data, dict):
        raise ExchangeProblem("Ubisoft sent an exchange reply the bot could not read.")
    ticket = data.get("ticket")
    if not ticket:
        if data.get("twoFactorAuthenticationTicket"):
            raise ExchangeProblem("Ubisoft asked for 2-step verification, which the bot cannot enter.")
        raise ExchangeProblem("Ubisoft did not return a ticket from the exchange.")
    new_session = data.get("sessionId")
    if not new_session:
        raise ExchangeProblem("Ubisoft did not return a session ID from the exchange.")
    return "Ubi_v1 t=" + str(ticket), str(new_session), parse_expiry(data.get("expiration"))


def season_stats_for(payload, pids):
    """Reads a full_profiles reply and returns {profile id: stats} for the players it contains.

    stats = {"rank": name, "rank_num": int, "kd": float or None, "wl": percent or None,
             "wins": int, "losses": int}. The reply's exact shape is not documented, so this
    walks the reply looking for blocks that have a "profile" with a "rank" (same approach as
    siege_presence.rank_line) and matches them to players by profile.id. Players the reply does
    not mention (for example because they hide their stats) are simply left out."""
    found = sp.find_skill_profiles(payload)
    out = {}
    for pid in pids:
        mine = [i for i in found
                if str((i.get("profile") or {}).get("id") or "").lower() == pid.lower()]
        if not mine and len(pids) == 1:
            mine = found      # one player asked for: everything in the reply is theirs
        if not mine:
            continue
        pc = [i for i in mine
              if str(i["profile"].get("platform_family") or "pc").lower() == "pc"] or mine
        exact = [i for i in pc if str(i["profile"].get("board_id") or "").lower() == "ranked"]
        loose = [i for i in pc if "ranked" in str(i["profile"].get("board_id") or "").lower()]
        item = (exact or loose or pc)[0]
        profile = item["profile"]
        season = item.get("season_statistics") or {}
        outcomes = season.get("match_outcomes") or {}
        wins, losses = sp.to_int(outcomes.get("wins")), sp.to_int(outcomes.get("losses"))
        kills, deaths = sp.to_int(season.get("kills")), sp.to_int(season.get("deaths"))
        out[pid] = {
            "rank": sp.rank_name(profile.get("rank")),
            "rank_num": sp.to_int(profile.get("rank")),
            "kd": (kills / deaths) if deaths else None,
            "wl": (100.0 * wins / (wins + losses)) if (wins + losses) else None,
            "wins": wins,
            "losses": losses,
        }
    return out


def stats_text(entry, record=True):
    """One short line like 'Gold III  ·  K/D 1.07  ·  W/L 52.4% (120-109)'. '' when unknown.
    record=False drops the (wins-losses) part and rounds the win rate, for the compact picture."""
    if not entry:
        return ""
    parts = []
    if entry.get("rank"):
        parts.append(entry["rank"])
    if entry.get("kd") is not None:
        parts.append("K/D %.2f" % entry["kd"])
    if entry.get("wl") is not None:
        if record:
            parts.append("W/L %.1f%% (%d-%d)" % (entry["wl"], entry["wins"], entry["losses"]))
        else:
            parts.append("W/L %.0f%%" % entry["wl"])
    return "  ·  ".join(parts)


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

    def __init__(self, message, refused=True, blocked=False):
        super().__init__(message)
        self.message = message
        self.refused = refused
        self.blocked = blocked   # True: Ubisoft's bot filter answered (HTML / 403). Never retried.


def ubi_login(email, password, app_id):
    """Logs in with email + password and returns (authorization header value, session id).

    Same request as sp.login, but it never waits for typed input (a server has nobody to type a
    2-step code), so a 2-step prompt becomes a LoginProblem instead. UNTESTED against the real
    Ubisoft service. Runs in a worker thread."""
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
        r = requests.post(sp.SESSIONS_URL, json={}, headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise LoginProblem("Could not reach Ubisoft to log in.", refused=False)
    if r.status_code == 429 or r.status_code >= 500:
        raise LoginProblem("Ubisoft is busy (HTTP " + str(r.status_code) + ").", refused=False)
    if r.status_code == 403 and "json" not in r.headers.get("Content-Type", "").lower():
        raise LoginProblem("Ubisoft's bot filter blocks automatic login from a server (HTTP 403, "
                           "an HTML page). The bot will not try again. Use /ticket instead.",
                           blocked=True)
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
    return "Ubi_v1 t=" + str(ticket), str(session_id)


# ---------- remember-me ticket (UNTESTED; the same idea as in your other bot) ----------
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


def ubi_renew(remember, app_id):
    """UNTESTED: swaps a remember-me ticket for a fresh ticket, without a password.

    Returns (authorization header value, session id, new remember-me ticket). The "rm_v1 t="
    header and the "rememberMeTicket" field come from community knowledge, not from a page I
    could check. One plain request; if Ubisoft's filter answers (403 / an HTML page) it raises
    LoginProblem(blocked=True) and the bot never tries again. Runs in a worker thread."""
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
    if r.status_code == 403 and "json" not in r.headers.get("Content-Type", "").lower():
        raise LoginProblem("Ubisoft's filter blocked the ticket renewal (HTTP 403, an HTML page). "
                           "The bot will not try again. Use /ticket instead.", blocked=True)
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


def lookup_profile_by_name(name, auth, session_id, app_id):
    """UNTESTED: looks up a Ubisoft username and returns (profile_id, exact_name), or None.

    The route and field names are from reading other people's client code, not from a real
    reply. Returns None if the name is not found, Ubisoft refuses the route, or the reply has an
    unexpected shape. Only raises sp.AuthError / sp.RetryLater, like the other lookups.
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
    platform_app_id = os.environ.get("UBI_PLATFORM_APP_ID", "").strip()
    if platform_app_id:
        headers["x-platform-appid"] = platform_app_id
    try:
        r = requests.get(NAME_LOOKUP_URL,
                         params={"nameOnPlatform": name, "platformType": "uplay"},
                         headers=sp.clean(headers), timeout=20)
    except requests.RequestException:
        raise sp.RetryLater()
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
        return None
    try:
        data = r.json()
    except ValueError:
        return None
    profiles = data.get("profiles") if isinstance(data, dict) else None
    if not profiles or not isinstance(profiles, list):
        return None
    wanted = name.strip().lower()
    chosen = None
    for item in profiles:
        if isinstance(item, dict) and str(item.get("nameOnPlatform") or "").lower() == wanted:
            chosen = item
            break
    if chosen is None:
        return None
    raw_id = chosen.get("profileId") or chosen.get("userId")
    try:
        pid = str(uuid.UUID(str(raw_id)))
    except ValueError:
        return None
    return pid, str(chosen.get("nameOnPlatform") or name).strip()


def classify(status):
    """Sorts Ubisoft's activity text into match / queue / lobby / unknown / wait."""
    low = (status or "").lower()
    if not low or low.startswith("waiting"):
        return "wait"
    if low.startswith("unknown"):
        return "unknown"
    if low.startswith("in lobby") or "menu" in low:
        return "lobby"
    if "queu" in low or "looking for" in low or "searching" in low or "matchmaking" in low:
        return "queue"
    return "match"


# ---------- the status picture ----------
IMG_W = 820
HEAD_H = 60
ROW_H = 134
AVATAR_SIZE = 84
ACT_X = 410
BG = (8, 8, 10)
ROW_BG = (20, 20, 24)
HEAD_COLOUR = (230, 40, 55)
WHITE = (245, 245, 247)
SOFT = (205, 205, 210)
GREY = (135, 135, 142)
ACCENT = (200, 25, 40)
STATE_COLOUR = {"match": (235, 40, 55), "queue": (255, 150, 40), "lobby": (240, 240, 244),
                "unknown": (135, 135, 142), "wait": (135, 135, 142)}
STATE_LABEL = {"match": "in match", "queue": "queuing", "lobby": "in lobby",
               "unknown": "unknown", "wait": "waiting"}
FONT_FILES = {
    False: ("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/dejavu/DejaVuSans.ttf", "DejaVuSans.ttf", "arial.ttf"),
    True: ("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
           "/usr/share/fonts/dejavu/DejaVuSans-Bold.ttf", "DejaVuSans-Bold.ttf", "arialbd.ttf"),
}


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
        tile = Image.new("RGB", (size, size), (45, 18, 22))
        ImageDraw.Draw(tile).text((size // 2, size // 2), row["name"][:1].upper(),
                                  fill=WHITE, font=get_font(int(size * 0.48), True), anchor="mm")
    mask = Image.new("L", (size, size), 0)
    ImageDraw.Draw(mask).rounded_rectangle([0, 0, size - 1, size - 1], radius=radius, fill=255)
    img.paste(tile, (x, y), mask)


BIG_MAX_ROWS = 4     # up to this many players: the big, roomy table
CARD_W = 560         # compact layout: width of one column
CARD_H = 76
CARD_HEAD_H = 46


def build_big_image(rows, avatar_cache):
    # A taller row (room for one more line) only when somebody has stats to show.
    has_stats = any(r.get("stats") for r in rows)
    ROW_H = 158 if has_stats else 134
    shift = (ROW_H - 134) // 2          # keeps the name block centred in the taller row
    height = HEAD_H + ROW_H * len(rows) + 6
    img = Image.new("RGB", (IMG_W, height), BG)
    d = ImageDraw.Draw(img)
    head_font = get_font(26)
    d.text((30, 16), "Player", fill=HEAD_COLOUR, font=head_font)
    d.text((ACT_X, 16), "Activity", fill=HEAD_COLOUR, font=head_font)
    d.rectangle([0, HEAD_H - 4, IMG_W, HEAD_H - 2], fill=ACCENT)

    for i, row in enumerate(rows):
        top = HEAD_H + i * ROW_H
        bottom = top + ROW_H - 4
        colour = STATE_COLOUR[row["kind"]]
        d.rectangle([0, top, IMG_W, bottom], fill=ROW_BG)
        d.rectangle([0, top, 5, bottom], fill=colour)

        ax, ay = 24, top + (ROW_H - 4 - AVATAR_SIZE) // 2
        paste_avatar(img, ax, ay, AVATAR_SIZE, row, avatar_cache, 8)

        tx = ax + AVATAR_SIZE + 18
        name_font = fit_font(d, row["name"], 34, ACT_X - tx - 16, bold=True)
        d.text((tx, top + 26 + shift), row["name"], fill=WHITE, font=name_font)
        d.text((tx, top + 26 + 46 + shift), STATE_LABEL[row["kind"]], fill=colour,
               font=get_font(26))

        big, small = row["big"], row["small"]
        y = top + 14
        d.text((ACT_X, y), big, fill=WHITE,
               font=fit_font(d, big, 28, IMG_W - ACT_X - 20, bold=(row["kind"] != "unknown")))
        y += 40
        if small:
            d.text((ACT_X, y), small, fill=SOFT, font=fit_font(d, small, 24, IMG_W - ACT_X - 20))
        if row.get("stats"):
            room = IMG_W - ACT_X - 20
            for size in (24, 22, 20):               # the full line (with the W-L record) if it fits
                line, font = row["stats"], get_font(size, True)
                if d.textlength(line, font=font) <= room:
                    break
            else:                                    # otherwise the shorter line, at a bigger size
                line = row.get("stats_short") or row["stats"]
                font = fit_font(d, line, 24, room, bold=True)
            d.text((ACT_X, top + 88), line, fill=WHITE, font=font)
        d.text((ACT_X, bottom - 36), row["time"], fill=GREY, font=get_font(22))
    out = io.BytesIO()
    img.save(out, format="PNG")
    return out.getvalue()


def build_compact_image(rows, avatar_cache):
    """Many players: smaller cards in 2 (or 3) columns, so the picture is wide, not tall.
    Discord shrinks tall pictures a lot, which makes the text too small to read."""
    cols = 2 if len(rows) <= 16 else 3
    per_col = -(-len(rows) // cols)          # rows in each column, filled top to bottom
    width = CARD_W * cols
    # Taller cards (one more line) only when somebody has stats to show.
    CARD_H = 98 if any(r.get("stats_short") for r in rows) else 76
    shift = (CARD_H - 76) // 2          # keeps the name block centred in a taller card
    height = CARD_HEAD_H + per_col * CARD_H + 4
    img = Image.new("RGB", (width, height), BG)
    d = ImageDraw.Draw(img)
    head_font = get_font(22)
    av = 56
    name_x_off = 14 + av + 12
    act_off = 262
    for c in range(cols):
        x0 = c * CARD_W
        d.text((x0 + name_x_off, 11), "Player", fill=HEAD_COLOUR, font=head_font)
        d.text((x0 + act_off + 14, 11), "Activity", fill=HEAD_COLOUR, font=head_font)
    d.rectangle([0, CARD_HEAD_H - 4, width, CARD_HEAD_H - 2], fill=ACCENT)

    for i, row in enumerate(rows):
        c, r = divmod(i, per_col)
        x0 = c * CARD_W
        top = CARD_HEAD_H + r * CARD_H
        bottom = top + CARD_H - 4
        colour = STATE_COLOUR[row["kind"]]
        d.rectangle([x0, top, x0 + CARD_W - 6, bottom], fill=ROW_BG)
        d.rectangle([x0, top, x0 + 4, bottom], fill=colour)
        paste_avatar(img, x0 + 14, top + (CARD_H - 4 - av) // 2, av, row, avatar_cache, 6)

        nx = x0 + name_x_off
        d.text((nx, top + 8 + shift), row["name"], fill=WHITE,
               font=fit_font(d, row["name"], 26, act_off - name_x_off - 10, bold=True))
        d.text((nx, top + 42 + shift), STATE_LABEL[row["kind"]], fill=colour, font=get_font(21))

        ax_ = x0 + act_off + 14
        room = CARD_W - act_off - 30
        d.text((ax_, top + 6), row["big"], fill=WHITE,
               font=fit_font(d, row["big"], 22, room, bold=(row["kind"] != "unknown")))
        if row["small"]:
            d.text((ax_, top + 30), row["small"], fill=SOFT, font=fit_font(d, row["small"], 19, room))
        short = row.get("stats_short") or ""
        if short:
            d.text((ax_, top + 50), short, fill=WHITE, font=fit_font(d, short, 19, room, bold=True))
            d.text((ax_, top + 72), row["time"], fill=GREY, font=get_font(18))
        else:
            d.text((ax_, top + 50), row["time"], fill=GREY, font=get_font(18))
    out = io.BytesIO()
    img.save(out, format="PNG")
    return out.getvalue()


def build_board_image(rows, avatar_cache):
    """Draws the dark status table and returns it as PNG bytes. Runs in a worker thread."""
    if len(rows) <= BIG_MAX_ROWS:
        return build_big_image(rows, avatar_cache)
    return build_compact_image(rows, avatar_cache)


def local_time_text(ts):
    """Time like '4:57 PM EST' in the TIMEZONE setting (default America/New_York)."""
    name = os.environ.get("TIMEZONE", "").strip() or "America/New_York"
    try:
        from zoneinfo import ZoneInfo
        moment = datetime.fromtimestamp(ts, tz=ZoneInfo(name))
    except Exception:
        moment = datetime.fromtimestamp(ts).astimezone()
    return moment.strftime("%I:%M %p %Z").lstrip("0")


class Board:
    """One status message in one channel, with its own list of players.

    players: profile id -> {"name": str, "notify": set of Discord user ids}
    The live activity text of each player is NOT stored here; it is shared by all boards
    (SiegeBot.presence), so a player on two boards is only asked about once.
    """

    def __init__(self, channel_id, message_id):
        self.channel_id = int(channel_id)
        self.message_id = int(message_id)
        self.players = {}
        self.render_sig = None


class NotifyButton(discord.ui.Button):
    """One button per tracked player. Pressing it toggles a queue ping for whoever pressed."""

    def __init__(self, board, pid, name, count):
        label = name[:60] + ((" (" + str(count) + ")") if count else "")
        super().__init__(label=label, emoji="\U0001F514",
                         style=discord.ButtonStyle.primary if count else discord.ButtonStyle.secondary,
                         custom_id="notify:" + pid)
        self.board = board
        self.pid = pid

    async def callback(self, interaction):
        await client.toggle_notify(interaction, self.board, self.pid)


class SiegeBot(discord.Client):
    def __init__(self):
        super().__init__(intents=discord.Intents.default())  # no privileged intents needed
        self.tree = app_commands.CommandTree(self)
        self.boards = {}           # channel id -> Board (one status message per channel)
        self.presence = {}           # profile id -> {status, since, checked}, shared by all boards
        self.legacy = []           # old one-embed-per-player messages, deleted once at start
        self.avatars = {}          # profile id -> (picture bytes or None, time fetched)
        self.stats = {}            # profile id -> season stats (see season_stats_for)
        self.stats_checked = {}    # profile id -> when its stats were last asked for
        self.stats_note = ""       # why stats are not shown (empty when fine); shown in the footer
        self.stats_cred = None     # ticket exchanged for the rank route (memory only, never saved)
        self.last_exchange = 0.0   # when the last exchange attempt started
        self.exchange_failures = 0   # refused exchanges in a row
        self.exchange_disabled = False   # too many refusals: stop until a new ticket is pasted
        self.exchange_blocked = False    # Ubisoft's filter answered: stop until the bot restarts
        self.stats_off_until = 0.0  # no rank requests before this time (after a refusal / 429)
        self.stats_last_request = 0.0
        self.stats_wake = None
        self.alert = None          # {"channel_id", "message_id"} of the "ticket expired" alert
        self.stopped_reason = ""   # set when Ubisoft refuses; cleared once ticket.txt changes
        self.waiting_for_ticket = False
        self.wake = None
        self.poll = 25
        self.query_text = sp.GUESSED_QUERY
        self.ubi = None            # (auth, session id, app id)
        self.ticket_mtime = 0.0
        self.last_request = 0.0
        self.synced = False
        # automatic login (only used when UBI_EMAIL and UBI_PASSWORD are set)
        self.email = ""
        self.password = ""
        self.last_login = 0.0      # when the last login attempt started
        self.remember = read_remember()   # long-lived remember-me ticket (remember.txt)
        self.renew_seen = None     # the ticket the renewal clock is counting for
        self.renew_base = time.time()
        self.login_ok_at = 0.0     # when the current ticket came from a login (0 = it did not)
        self.login_failures = 0    # failed logins in a row
        self.login_disabled = False
        self.remember = read_remember()   # long-lived remember-me ticket (remember.txt)
        self.login_error = ""

    # ---------- shared player info ----------
    def ensure_status(self, pid):
        if pid not in self.presence:
            self.presence[pid] = {"status": None, "since": time.time(), "checked": None}
        return self.presence[pid]

    def status_for(self, pid):
        return self.presence.get(pid) or {"status": None, "since": time.time(), "checked": None}

    def all_pids(self):
        """Every tracked player on every board, each one once, in a steady order."""
        seen = {}
        for board in self.boards.values():
            for pid in board.players:
                seen.setdefault(pid, None)
        return list(seen)

    def name_for(self, pid):
        for board in self.boards.values():
            if pid in board.players:
                return board.players[pid]["name"]
        return "Player " + pid[:8]

    def prune_status(self):
        """Forgets the live status of players no board tracks any more."""
        keep = set(self.all_pids())
        for pid in list(self.presence):
            if pid not in keep:
                del self.presence[pid]
        for table in (self.stats, self.stats_checked):
            for pid in list(table):
                if pid not in keep:
                    del table[pid]

    def stopped_text(self):
        return self.stopped_reason if self.waiting_for_ticket else ""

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
                                      "notify": notify}
                self.ensure_status(pid)
            except (KeyError, ValueError, TypeError):
                continue

    def add_board(self, ref, players):
        """Registers a board from a saved {"channel_id", "message_id"}; returns it or None."""
        try:
            board = Board(ref["channel_id"], ref["message_id"])
        except (KeyError, ValueError, TypeError):
            return None
        if board.channel_id in self.boards:
            # Two saved boards for one channel (can only happen with old data): keep the first.
            self.legacy.append({"channel_id": board.channel_id, "message_id": board.message_id})
            return None
        self.read_players(players, board)
        self.boards[board.channel_id] = board
        return board

    def load(self):
        try:
            with open(DATA_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            return
        migrated = False
        if isinstance(data, dict):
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
                "boards": [{"channel_id": b.channel_id, "message_id": b.message_id,
                            "players": [{"profile_id": pid, "name": p["name"],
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
        self.stats_wake = asyncio.Event()
        self.load()
        asyncio.create_task(self.poll_loop())
        asyncio.create_task(self.stats_loop())
        asyncio.create_task(self.reminder_loop())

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
            for guild in self.guilds:
                await self.sync_commands(guild)
            print(sp.stamp() + "  Bot is online. " + str(len(self.boards)) + " board(s), tracking "
                  + str(len(self.all_pids())) + " player(s).")
            for ref in self.legacy:
                try:
                    channel = self.get_channel(ref["channel_id"]) or await self.fetch_channel(ref["channel_id"])
                    await channel.get_partial_message(ref["message_id"]).delete()
                except discord.HTTPException:
                    pass  # already gone, or no permission: not a problem
            self.legacy = []
            await self.render_all(force=True)
            if not self.waiting_for_ticket:
                await self.resolve_alert()

    async def on_guild_join(self, guild):
        await self.sync_commands(guild)

    # ---------- the boards ----------
    async def message_parts(self, board, stopped=""):
        """Returns (text, picture bytes or None) for one board's message."""
        rows = []
        for pid, p in board.players.items():
            st = self.status_for(pid)
            kind = classify(st["status"])
            big, small = activity_lines(st["status"], kind)
            entry = self.stats.get(pid)
            rows.append({"pid": pid, "name": p["name"], "kind": kind, "big": big, "small": small,
                         "time": local_time_text(st["since"]) if st["status"] else "",
                         "stats": stats_text(entry), "stats_short": stats_text(entry, record=False)})
        lines = []
        if stopped:
            lines.append("\u26D4 **Tracking stopped.** " + stopped)
        if not rows:
            lines.append("Nobody is being tracked. Use /track to add someone.")
        else:
            lines.append("-# Updates about every " + str(self.poll) + "s  \u00B7  Unknown does not mean "
                         "offline. Privacy settings can hide status.")
            if any(r["stats"] for r in rows):
                lines.append("-# K/D and W/L (wins / (wins + losses)) are for the current ranked "
                             "season, refreshed about every " + str(STATS_REFRESH // 60) + " minutes.")
            elif self.stats_note:
                lines.append("-# Rank / K/D / W/L not shown: " + self.stats_note)
        png = None
        if rows:
            png = await asyncio.to_thread(build_board_image, rows, self.avatars)
        return "\n".join(lines)[:1900], png

    def make_view(self, board):
        """The row of bell buttons (None when nobody is tracked on this board)."""
        if not board.players:
            return None
        view = discord.ui.View(timeout=None)
        for pid, p in list(board.players.items())[:MAX_BUTTONS]:
            view.add_item(NotifyButton(board, pid, p["name"], len(p["notify"])))
        return view

    async def toggle_notify(self, interaction, board, pid):
        entry = board.players.get(pid)
        if not entry or self.boards.get(board.channel_id) is not board:
            await interaction.response.send_message("That player is not tracked any more.",
                                                    ephemeral=True)
            return
        user_id = interaction.user.id
        if user_id in entry["notify"]:
            entry["notify"].discard(user_id)
            reply = "Okay, I won't ping you when " + entry["name"] + " starts queuing."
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

    async def notify_queue(self, board, entry):
        """Pings everyone subscribed to this player on this board. Deletes itself after 30 seconds."""
        if not entry["notify"]:
            return
        users = sorted(entry["notify"])
        text = ("\U0001F514 " + " ".join("<@" + str(u) + ">" for u in users)
                + " **" + entry["name"] + "** is queuing!")
        mentions = discord.AllowedMentions(users=[discord.Object(id=u) for u in users])
        try:
            channel = self.get_channel(board.channel_id) or await self.fetch_channel(board.channel_id)
            await channel.send(text[:1900], allowed_mentions=mentions,
                               delete_after=NOTIFY_DELETE_AFTER)
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the queue ping.")

    async def render_board(self, board, stopped="", force=False):
        """Edits one board's message, only when something on it changed. If the message was
        deleted, posts a fresh one in the same channel."""
        sig = (stopped, self.stats_note, tuple((pid, p["name"], self.status_for(pid)["status"],
                               int(self.status_for(pid)["since"]), len(p["notify"]),
                               stats_text(self.stats.get(pid)))
                              for pid, p in board.players.items()))
        if sig == board.render_sig and not force:
            return
        text, png = await self.message_parts(board, stopped)

        def files():
            return [discord.File(io.BytesIO(png), filename="status.png")] if png else []

        cid, mid = board.channel_id, board.message_id
        try:
            channel = self.get_channel(cid) or await self.fetch_channel(cid)
            await channel.get_partial_message(mid).edit(content=text, attachments=files(),
                                                        embeds=[], view=self.make_view(board))
            board.render_sig = sig
        except discord.NotFound:
            try:
                channel = self.get_channel(cid) or await self.fetch_channel(cid)
                message = await channel.send(content=text, files=files(), view=self.make_view(board))
                board.message_id = message.id
                board.render_sig = sig
                self.save()
                print(sp.stamp() + "  A status message was deleted, so a new one was posted.")
            except discord.HTTPException:
                print(sp.stamp() + "  A status message or its channel is gone. Removing that board; "
                      "use /track in the channel to post a new one.")
                if self.boards.get(cid) is board:
                    del self.boards[cid]
                    self.prune_status()
                    self.save()
        except discord.Forbidden:
            print(sp.stamp() + "  No permission to edit a status message.")
        except discord.HTTPException as e:
            print(sp.stamp() + "  Could not update a status message (HTTP " + str(e.status) + ").")

    async def render_all(self, stopped=None, force=False):
        """Refreshes every board (each one only if it changed)."""
        if stopped is None:
            stopped = self.stopped_text()
        for board in list(self.boards.values()):
            await self.render_board(board, stopped=stopped, force=force)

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
            tail = (" Tracking is paused; the bot will try the automatic renewal again by itself. "
                    "You can also paste a fresh ticket with **/ticket**.")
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
        return (self.has_credentials() or bool(self.remember)) and not self.login_disabled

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
        Never starts a login less than RELOGIN_GAP seconds after the previous one.
        If Ubisoft's filter answers (403 / HTML), everything automatic is switched off for good."""
        if not self.can_auto_login():
            return False
        if time.time() - self.last_login < RELOGIN_GAP:
            return False
        self.last_login = time.time()
        app_id = self.login_app_id()
        auth = session_id = None
        problem = None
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
        if auth is None and self.has_credentials() and not (problem and problem.blocked):
            try:
                auth, session_id, rm = await asyncio.to_thread(
                    ubi_login, self.email, self.password, app_id)
                problem = None
                if rm:
                    self.remember = rm
                    save_remember(rm)
            except LoginProblem as e:
                problem = e
        if auth is None:
            e = problem or LoginProblem("No login method available.")
            print(sp.stamp() + "  Automatic login failed: " + e.message)
            self.login_error = e.message
            if e.blocked:
                self.login_disabled = True   # the filter will not change its mind: stop for good
                print(sp.stamp() + "  Automatic renewal switched off (blocked by Ubisoft's filter).")
            elif e.refused:
                self.register_login_failure(e.message)
            else:
                # Only a network/Ubisoft-busy problem: try again sooner, and do not count it.
                self.last_login = time.time() - RELOGIN_GAP + NETWORK_RETRY_GAP
            return False
        self.ubi = (auth, session_id, app_id)
        self.login_ok_at = time.time()
        self.login_error = ""
        self.login_failures = 0
        self.reset_stats_credentials()
        print(sp.stamp() + "  Got a fresh ticket automatically.")
        return True

    def refusal_reason(self):
        """The 'Tracking stopped' text after Ubisoft refuses a ticket. When automatic login is set
        up, it also says what went wrong with the login, so you do not need the server logs."""
        text = "Ubisoft refused the ticket (401/403). It may have expired."
        if self.has_credentials() and self.login_error:
            text += " Automatic login problem: " + self.login_error
        elif self.has_credentials() and self.login_disabled:
            text += " Automatic login is switched off."
        if self.has_credentials() and self.login_disabled and self.login_error:
            text += " Automatic login problem: " + self.login_error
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
        self.stats_off_until = 0.0     # a new ticket gets one fresh try at the rank route
        self.reset_stats_credentials()
        if self.stats_wake is not None:
            self.stats_wake.set()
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
        self.reset_stats_credentials()
        if self.waiting_for_ticket:
            await self.resume("New ticket pasted with /ticket. Resuming.")
        else:
            print(sp.stamp() + "  New ticket pasted with /ticket. Using it from the next round.")
            self.wake.set()
            self.stats_off_until = 0.0
            self.stats_wake.set()
        return "Saved. The bot is using the new ticket now."

    # ---------- K/D and W/L ----------
    def reset_stats_credentials(self):
        """A new main ticket arrived: forget the exchanged one and allow exchanging again.
        (exchange_blocked is NOT reset: if Ubisoft's filter answered, a new ticket will not help.)"""
        self.stats_cred = None
        self.last_exchange = 0.0
        self.exchange_failures = 0
        self.exchange_disabled = False

    async def stats_credentials(self):
        """Returns (auth, session_id, app_id) to use for the rank route, or None when there is
        nothing usable right now (a note is set and the next try is scheduled).

        The rank route wants a ticket made for the main-auth app. If the current ticket already is
        one, it is used as it is. Otherwise it is exchanged once and the result is reused until
        shortly before it runs out. The exchanged ticket lives in memory only."""
        auth, session_id, app_id = self.ubi
        if app_id == MAIN_AUTH_APP_ID:
            return self.ubi
        now = time.time()
        cred = self.stats_cred
        if (cred and cred["from"] == auth and now < cred["expires"] - EXCHANGE_REFRESH_MARGIN):
            return cred["auth"], cred["sid"], MAIN_AUTH_APP_ID
        if self.exchange_blocked:
            self.stats_off_until = now + 86400
            return None
        if self.exchange_disabled:
            self.stats_off_until = now + STATS_BACKOFF
            return None
        if now - self.last_exchange < EXCHANGE_MIN_GAP:
            self.stats_off_until = self.last_exchange + EXCHANGE_MIN_GAP
            return None
        self.last_exchange = now
        try:
            new_auth, new_sid, expires = await asyncio.to_thread(
                exchange_ticket, auth, session_id, MAIN_AUTH_APP_ID)
        except ExchangeProblem as e:
            if e.blocked:
                self.exchange_blocked = True
                self.stats_off_until = now + 86400
                self.stats_note = (e.message + " Ranks cannot be shown from this server. "
                                   "(Presence tracking is not affected.)")
                print(sp.stamp() + "  " + e.message + " The bot will not try the exchange again "
                      "until it is restarted. Presence tracking is not affected.")
            else:
                self.exchange_failures += 1
                if self.exchange_failures >= MAX_EXCHANGE_FAILURES:
                    self.exchange_disabled = True
                self.stats_off_until = now + STATS_BACKOFF
                self.stats_note = e.message[:200]
                print(sp.stamp() + "  " + e.message + " (attempt " + str(self.exchange_failures)
                      + " of " + str(MAX_EXCHANGE_FAILURES) + ").")
            return None
        except sp.RetryLater as e:
            self.stats_off_until = now + (e.wait or 120)
            self.stats_note = "Ubisoft was busy; will try the ticket exchange again shortly."
            print(sp.stamp() + "  Ubisoft is busy; trying the ticket exchange again later.")
            return None
        self.exchange_failures = 0
        life = (expires - now) if expires > now else EXCHANGED_DEFAULT_LIFE
        self.stats_cred = {"from": auth, "auth": new_auth, "sid": new_sid, "obtained": now,
                           "expires": now + life}
        print(sp.stamp() + "  Got a ticket for the rank route (good for about "
              + str(int(life // 60)) + " minutes).")
        return new_auth, new_sid, MAIN_AUTH_APP_ID

    async def refresh_stats(self):
        """One pass: asks for the stats of every tracked player that is due, a few at a time."""
        now = time.time()
        due = [pid for pid in self.all_pids()
               if now - self.stats_checked.get(pid, 0.0) >= STATS_REFRESH - 5]
        any_found = False
        for start in range(0, len(due), STATS_CHUNK):
            chunk = due[start:start + STATS_CHUNK]
            gap = MIN_GAP - (time.time() - self.stats_last_request)
            if gap > 0:
                await asyncio.sleep(gap)
            if self.waiting_for_ticket or self.ubi is None:
                return
            self.stats_last_request = time.time()
            creds = await self.stats_credentials()
            if creds is None:
                await self.render_all()
                return
            auth, session_id, app_id = creds
            try:
                payload = await asyncio.to_thread(fetch_season_stats, chunk, auth, session_id, app_id)
            except StatsRefused as e:
                cred = self.stats_cred
                if (cred and str(e).startswith("HTTP 401") and cred["auth"] == auth
                        and time.time() - cred["obtained"] >= 120):
                    # The exchanged ticket worked for a while and has probably just run out:
                    # drop it and get a fresh one on the next round.
                    self.stats_cred = None
                    self.stats_off_until = time.time() + EXCHANGE_MIN_GAP
                    self.stats_note = "the ticket for the rank route ran out; getting a new one shortly."
                    print(sp.stamp() + "  The ticket for the rank route ran out. Getting a new one soon.")
                    await self.render_all()
                    return
                self.stats_off_until = time.time() + STATS_BACKOFF
                self.stats_note = ("Ubisoft refused the rank route (" + str(e)[:100].strip()
                                   + "). Trying again in " + str(STATS_BACKOFF // 60) + " min.")
                print(sp.stamp() + "  Ubisoft refused the rank/stats route (" + str(e)[:120]
                      + "). Stats are off for " + str(STATS_BACKOFF // 60) + " minutes; presence "
                      "tracking is not affected.")
                await self.render_all()
                return
            except sp.RetryLater as e:
                self.stats_off_until = time.time() + (e.wait or 120)
                self.stats_note = "Ubisoft was busy; will try again shortly."
                print(sp.stamp() + "  Ubisoft is busy; trying the stats again later.")
                await self.render_all()
                return
            found = season_stats_for(payload, chunk)
            any_found = any_found or bool(found)
            for pid in chunk:
                self.stats_checked[pid] = time.time()
                if pid in found:
                    self.stats[pid] = found[pid]
                else:
                    self.stats.pop(pid, None)   # nothing came back (stats hidden, or unknown shape)
            if chunk and not found:
                print(sp.stamp() + "  The rank route answered but no stats could be read for "
                      + str(len(chunk)) + " player(s). Stats may be hidden, or the reply has a "
                      "shape the bot does not know.")
        if due:
            self.stats_note = "" if any_found else (
                "the rank route answered, but no stats could be read (hidden, or an unknown "
                "reply shape).")
        await self.render_all()

    async def stats_loop(self):
        """Background task: refreshes K/D and W/L every STATS_REFRESH seconds, and soon after a
        new player is tracked or a new ticket arrives. A failure here never stops presence."""
        await self.wait_until_ready()
        await asyncio.sleep(15)       # let the first presence round go first
        while True:
            try:
                if (not self.waiting_for_ticket and self.ubi is not None
                        and time.time() >= self.stats_off_until):
                    await self.refresh_stats()
            except Exception as e:     # never let stats take the bot down
                print(sp.stamp() + "  Stats update failed (" + type(e).__name__ + "). Will retry.")
            try:
                await asyncio.wait_for(self.stats_wake.wait(), timeout=STATS_REFRESH)
            except asyncio.TimeoutError:
                pass
            self.stats_wake.clear()

    async def reminder_loop(self):
        """Pings the owner once per ticket, about 2.5 hours after the bot first saw it (tickets
        last roughly 3 hours; this is a guess from a blog, not a documented number). Only a
        reminder: nothing is renewed automatically."""
        await self.wait_until_ready()
        seen, since, warned = None, time.time(), False
        while True:
            await asyncio.sleep(60)
            current = self.ubi[0] if self.ubi else None
            if current != seen:
                seen, since, warned = current, time.time(), False
                continue
            if (warned or current is None or self.waiting_for_ticket or not self.boards
                    or self.can_auto_login()):
                continue
            if time.time() - since < TICKET_REMIND_AFTER:
                continue
            warned = True
            owner = os.environ.get("ALERT_USER_ID", "").strip()
            if not owner.isdigit():
                continue
            try:
                first = next(iter(self.boards.values()))
                channel = self.get_channel(first.channel_id) or await self.fetch_channel(first.channel_id)
                await channel.send("<@" + owner + "> \u23F0 The ticket is about 2.5 hours old and may "
                                   "run out soon. Paste a fresh one with **/ticket**.",
                                   allowed_mentions=discord.AllowedMentions(
                                       users=[discord.Object(id=int(owner))]))
            except discord.HTTPException:
                pass

    async def poll_loop(self):
        await self.wait_until_ready()
        wait_next = 1
        fail_wait = self.poll
        if self.ubi is None and self.can_auto_login():
            # No usable ticket in ticket.txt: get one by logging in.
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
                    await self.resume("New ticket found in ticket.txt. Resuming.")

            wait_next = self.poll
            ids = self.all_pids()      # every player on every board, each one once
            if not ids or self.ubi is None:
                continue
            gap = MIN_GAP - (time.time() - self.last_request)
            if gap > 0:
                await asyncio.sleep(gap)
            self.last_request = time.time()

            ids = self.all_pids()      # the boards may have changed while waiting
            if not ids:
                continue
            # Renew the ticket before it expires. The clock starts when the bot first sees a ticket
            # (a pasted one counts as new), so a fresh paste is not renewed straight away.
            if self.ubi and self.ubi[0] != self.renew_seen:
                self.renew_seen, self.renew_base = self.ubi[0], time.time()
            if (self.can_auto_login() and self.ubi
                    and time.time() - max(self.renew_base, self.last_login) > RENEW_EVERY):
                await self.auto_login()
                if not self.ubi:
                    continue
            auth, session_id, app_id = self.ubi
            try:
                payload = await asyncio.to_thread(sp.fetch_query, ids, auth, session_id, app_id,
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
                print(sp.stamp() + "  Ubisoft rejected the query (" + problem[:100]
                      + "). Will try again next round.")
                continue

            now = time.time()
            started_queue = []
            for pid in ids:
                st = self.presence.get(pid)
                if st is None:
                    continue  # removed while the request was running
                status = sp.describe_state(sp.pick_status(payload, pid, sp.SIEGE_SPACE_IDS))
                if status != st["status"]:
                    if (st["status"] is not None and classify(status) == "queue"
                            and classify(st["status"]) != "queue"):
                        started_queue.append(pid)
                    st["status"] = status
                    st["since"] = now
                    print(sp.stamp() + "  " + self.name_for(pid) + ": " + status)
                st["checked"] = now
            await self.render_all()
            for pid in started_queue:
                for board in list(self.boards.values()):
                    entry = board.players.get(pid)
                    if entry:
                        await self.notify_queue(board, entry)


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

    if pid is None:
        # Not a profile ID, so treat it as a username and try to look it up.
        if not text or client.ubi is None:
            await interaction.followup.send(
                "I need a Ubisoft username or a profile ID, and a working ticket.", ephemeral=True)
            return
        auth, session_id, app_id = client.ubi
        try:
            found = await asyncio.to_thread(lookup_profile_by_name, text, auth, session_id, app_id)
        except sp.AuthError:
            await interaction.followup.send(
                "Ubisoft refused the name lookup (401/403). The ticket may have expired, or this "
                "route may not be allowed with it. You can still use the profile ID instead.",
                ephemeral=True)
            return
        except sp.RetryLater:
            await interaction.followup.send("Ubisoft is busy right now. Try again shortly.",
                                            ephemeral=True)
            return
        if not found:
            await interaction.followup.send(
                "I could not find a player called \"" + text[:40] + "\". Check the spelling, or use "
                "the profile ID instead (the name lookup is untested and may not work).",
                ephemeral=True)
            return
        pid, looked_up_name = found

    channel_id = interaction.channel.id
    board = client.boards.get(channel_id)
    if board and pid in board.players:
        await interaction.followup.send("That player is already tracked in this channel.",
                                        ephemeral=True)
        return
    if board and len(board.players) >= MAX_BUTTONS:
        await interaction.followup.send(
            "This channel's status message is full (" + str(MAX_BUTTONS) + " players, the most "
            "Discord allows buttons for). Use another channel for more.", ephemeral=True)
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
    entry = {"name": display, "notify": set()}

    if board is None:
        # First player in this channel: post this channel's own status message.
        new_board = Board(channel_id, 0)
        new_board.players[pid] = entry
        try:
            msg_text, png = await client.message_parts(new_board)
            message = await interaction.channel.send(
                content=msg_text, view=client.make_view(new_board),
                files=[discord.File(io.BytesIO(png), filename="status.png")] if png else [])
        except discord.HTTPException:
            client.prune_status()
            await interaction.followup.send(
                "I could not post here. Check that the bot has View Channel, Send Messages and "
                "Attach Files in this channel.", ephemeral=True)
            return
        new_board.message_id = message.id
        client.boards[channel_id] = new_board
        client.save()
        client.wake.set()
        client.stats_wake.set()
        await interaction.followup.send(
            "Tracking " + display + " in this channel. The status will update about every "
            + str(client.poll) + " seconds.", ephemeral=True)
        return

    board.players[pid] = entry
    client.save()
    await client.render_board(board)
    client.wake.set()
    client.stats_wake.set()
    await interaction.followup.send(
        "Added " + display + " to the status message in <#" + str(channel_id) + ">.", ephemeral=True)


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
    if not board.players:
        # Nobody left in this channel: remove this channel's message too.
        del client.boards[board.channel_id]
        try:
            channel = client.get_channel(board.channel_id) or await client.fetch_channel(board.channel_id)
            await channel.get_partial_message(board.message_id).delete()
        except discord.HTTPException:
            pass  # already gone, or no permission: not a problem
        client.prune_status()
        client.save()
    else:
        client.prune_status()
        client.save()
        await client.render_board(board)
    await interaction.response.send_message("Stopped tracking " + entry["name"] + " in this channel.",
                                            ephemeral=True)


last_match_call = 0.0


@client.tree.command(name="match", description="EXPERIMENTAL: try to see who is in the current match")
@app_commands.describe(player="A player tracked in this channel, or a profile ID")
@app_commands.autocomplete(player=tracked_name_choices)
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def match(interaction: discord.Interaction, player: str):
    global last_match_call
    if client.waiting_for_ticket or client.ubi is None:
        await interaction.response.send_message(
            "No working ticket right now. " + (client.stopped_reason or ""), ephemeral=True)
        return
    pid = find_tracked(client.boards.get(interaction.channel_id), player)
    if not pid:
        try:
            pid = str(uuid.UUID(player.strip()))
        except ValueError:
            await interaction.response.send_message(
                "That's not a name tracked in this channel or a profile ID.", ephemeral=True)
            return
    now = time.time()
    if now - last_match_call < MIN_GAP:
        await interaction.response.send_message(
            "Please wait a few seconds before trying /match again.", ephemeral=True)
        return
    last_match_call = now

    await interaction.response.defer(ephemeral=True)
    auth, session_id, app_id = client.ubi
    try:
        payload = await asyncio.to_thread(sp.fetch_match_state, pid, auth, session_id, app_id)
    except sp.AuthError:
        await interaction.followup.send(
            "Ubisoft refused this route (401/403). This may not be allowed with a browser "
            "ticket, separately from the regular tracking, which still works.", ephemeral=True)
        return
    except sp.RetryLater:
        await interaction.followup.send("Ubisoft is busy right now. Try again shortly.",
                                        ephemeral=True)
        return
    except RuntimeError as e:
        await interaction.followup.send("Unexpected reply from Ubisoft: " + str(e)[:200],
                                        ephemeral=True)
        return

    guesses = sp.guess_match_players(payload)
    lines = ["**EXPERIMENTAL** -- the shape of this reply is not documented, so this is a best "
             "guess, not a confirmed roster."]
    if guesses:
        seen = set()
        for gname, pid_found in guesses:
            if pid_found in seen:
                continue
            seen.add(pid_found)
            lines.append("- " + gname)
    else:
        lines.append("No player names were recognized in the reply (may still be in there "
                     "under different field names -- see the attached file).")

    path = os.path.join(FOLDER, "match_state_" + pid[:8] + ".json")
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
        await interaction.followup.send("\n".join(lines)[:1900],
                                        file=discord.File(path), ephemeral=True)
    except OSError:
        await interaction.followup.send("\n".join(lines)[:1900], ephemeral=True)


@client.tree.command(name="tracking", description="List the players tracked in this channel")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def tracking(interaction: discord.Interaction):
    board = client.boards.get(interaction.channel_id)
    if board is None or not board.players:
        await interaction.response.send_message("Nothing is being tracked in this channel.",
                                                ephemeral=True)
        return
    text = "\n".join(p["name"] for p in board.players.values())
    text += "\n\nShown in one message in <#" + str(board.channel_id) + ">."
    if client.stopped_reason:
        text += "\n\nTracking is stopped: " + client.stopped_reason
    await interaction.response.send_message(text[:1900], ephemeral=True)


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


def main():
    token = os.environ.get("DISCORD_BOT_TOKEN", "").strip()
    if not token:
        sys.exit("Missing setting: DISCORD_BOT_TOKEN (check run_bot.bat)")

    client.email = os.environ.get("UBI_EMAIL", "").strip()
    client.password = os.environ.get("UBI_PASSWORD", "")
    if bool(client.email) != bool(client.password):
        print(sp.stamp() + "  Only one of UBI_EMAIL / UBI_PASSWORD is set. Automatic login is off.")
        client.email = client.password = ""
    # A first remember-me ticket: remember.txt (already read) or the UBI_REMEMBER_TICKET variable.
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
            print(sp.stamp() + "  Automatic renewal is on: it renews the ticket every 90 minutes "
                  "and takes over when it expires.")
    elif client.can_auto_login():
        print(sp.stamp() + "  No ticket in ticket.txt. Automatic login is on: the bot will log in "
              "with UBI_EMAIL / UBI_PASSWORD once it is connected to Discord.")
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
        client.poll = max(MIN_GAP, int(os.environ.get("POLL_SECONDS", "25")))
    except ValueError:
        client.poll = 25

    try:
        client.run(token)
    except discord.LoginFailure:
        sys.exit("Discord refused the bot token. Check DISCORD_BOT_TOKEN in run_bot.bat "
                 "(or click Reset Token on the Bot tab and copy the new one).")


if __name__ == "__main__":
    main()
