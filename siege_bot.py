"""Siege presence Discord bot (slash commands).

Everything is shown as ONE picture in ONE message (a dark table with each player's profile
picture, name, state and activity). Under the picture there is one button per tracked player ("\U0001F514 Name"). Anyone can press it to be
pinged when that player starts queuing (press again to turn it off). The ping is posted in the
embed's channel and deletes itself after 30 seconds.

Type these in a server channel:
    /track player [name]  -> player can be a Ubisoft username OR a profile ID.
                             Everyone is shown in ONE embed message. The first /track posts it
                             in that channel; later /track commands add a person to the same
                             message and keep editing it
    /untrack player           -> stops tracking (profile ID or name) and removes them from the
                             embed (the message is deleted when nobody is left)
    /tracking                 -> lists what is being tracked

The ticket lives in ticket.txt, next to this script, not in run_bot.bat. The first time you run
this, if ticket.txt does not exist yet, it is created from UBI_AUTHORIZATION in run_bot.bat (if
set). After that, ticket.txt is what the bot reads. When Ubisoft refuses the ticket (401/403),
every tracked embed shows "Ticket expired" and the bot waits; paste a fresh ticket into ticket.txt
(replace the whole line, keep the "Ubi_v1 t=" start) and save, and tracking resumes on its own
within about 10 seconds, with no restart. The ticket is never sent anywhere but Ubisoft, never
printed, and never saved in tracked.json.

Settings come from environment variables set in run_bot.bat:
    UBI_AUTHORIZATION   copied into ticket.txt the first time, and again whenever you CHANGE it
                        (on Railway: change the variable and redeploy, no file editing needed)
    ALERT_USER_ID       optional: your Discord user ID (a number). When the ticket expires the
                        bot posts an alert in the embed's channel and pings you
    DISCORD_BOT_TOKEN   your bot's token (it is a password; never share it)
    POLL_SECONDS        optional (default 25, never lower than 25)
    UBI_PLATFORM_APP_ID optional (sent as x-platform-appid, same as siege_presence.py)

This file needs siege_presence.py in the same folder. It sends ONE Ubisoft request per round for
all tracked players, never more often than every 25 seconds, and waits (no repeated retrying) on
401/403 until ticket.txt is updated. The list of tracked players is saved in tracked.json (no
ticket or token inside it). The script never prints the ticket or the bot token.
"""
import asyncio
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
SEED_FILE = os.path.join(DATA_DIR, "ticket_seed.txt")  # fingerprint (not the ticket) of the last UBI_AUTHORIZATION used
TICKET_CHECK_GAP = 10  # seconds between checks of ticket.txt while waiting for a fresh one

NAME_LOOKUP_URL = "https://public-ubiservices.ubi.com/v3/profiles"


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
        d.text((tx, top + 26), row["name"], fill=WHITE, font=name_font)
        d.text((tx, top + 26 + 46), STATE_LABEL[row["kind"]], fill=colour, font=get_font(26))

        big, small = row["big"], row["small"]
        y = top + 14
        d.text((ACT_X, y), big, fill=WHITE,
               font=fit_font(d, big, 28, IMG_W - ACT_X - 20, bold=(row["kind"] != "unknown")))
        y += 40
        if small:
            d.text((ACT_X, y), small, fill=SOFT, font=fit_font(d, small, 24, IMG_W - ACT_X - 20))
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
        d.text((nx, top + 8), row["name"], fill=WHITE,
               font=fit_font(d, row["name"], 26, act_off - name_x_off - 10, bold=True))
        d.text((nx, top + 42), STATE_LABEL[row["kind"]], fill=colour, font=get_font(21))

        ax_ = x0 + act_off + 14
        room = CARD_W - act_off - 30
        d.text((ax_, top + 6), row["big"], fill=WHITE,
               font=fit_font(d, row["big"], 22, room, bold=(row["kind"] != "unknown")))
        if row["small"]:
            d.text((ax_, top + 30), row["small"], fill=SOFT, font=fit_font(d, row["small"], 19, room))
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



class NotifyButton(discord.ui.Button):
    """One button per tracked player. Pressing it toggles a queue ping for whoever pressed."""

    def __init__(self, pid, name, count):
        label = name[:60] + ((" (" + str(count) + ")") if count else "")
        super().__init__(label=label, emoji="\U0001F514",
                         style=discord.ButtonStyle.primary if count else discord.ButtonStyle.secondary,
                         custom_id="notify:" + pid)
        self.pid = pid

    async def callback(self, interaction):
        await client.toggle_notify(interaction, self.pid)


class SiegeBot(discord.Client):
    def __init__(self):
        super().__init__(intents=discord.Intents.default())  # no privileged intents needed
        self.tree = app_commands.CommandTree(self)
        self.tracked = {}          # profile id -> {name, status, since, checked}
        self.board = None          # {"channel_id", "message_id"} of the ONE shared embed
        self.legacy = []           # old one-embed-per-player messages, deleted once at start
        self.avatars = {}          # profile id -> (picture bytes or None, time fetched)
        self.render_sig = None     # what the message showed last time, so it is only edited on a change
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

    # ---------- saving ----------
    def load(self):
        try:
            with open(DATA_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            return
        players = []
        if isinstance(data, dict):
            players = data.get("players") or []
            alert = data.get("alert")
            if isinstance(alert, dict):
                try:
                    self.alert = {"channel_id": int(alert["channel_id"]),
                                  "message_id": int(alert["message_id"])}
                except (KeyError, ValueError, TypeError):
                    self.alert = None
            board = data.get("board")
            if isinstance(board, dict):
                try:
                    self.board = {"channel_id": int(board["channel_id"]),
                                  "message_id": int(board["message_id"])}
                except (KeyError, ValueError, TypeError):
                    self.board = None
        elif isinstance(data, list):
            # Old format: one message per player. The first message becomes the shared embed,
            # the rest are deleted when the bot starts.
            players = data
            for item in data:
                try:
                    ref = {"channel_id": int(item["channel_id"]), "message_id": int(item["message_id"])}
                except (KeyError, ValueError, TypeError):
                    continue
                if self.board is None:
                    self.board = ref
                else:
                    self.legacy.append(ref)
        for item in players if isinstance(players, list) else []:
            try:
                pid = str(uuid.UUID(str(item["profile_id"])))
                self.tracked[pid] = {
                    "name": str(item.get("name") or "Tracked player")[:40],
                    "status": None, "since": time.time(), "checked": None,
                    "notify": set(),
                }
                for user_id in item.get("notify") or []:
                    try:
                        self.tracked[pid]["notify"].add(int(user_id))
                    except (ValueError, TypeError):
                        pass
            except (KeyError, ValueError, TypeError):
                continue
        if isinstance(data, list):
            self.save()

    def save(self):
        data = {"board": self.board, "alert": self.alert,
                "players": [{"profile_id": pid, "name": e["name"], "notify": sorted(e["notify"])}
                            for pid, e in self.tracked.items()]}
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
            print(sp.stamp() + "  Bot is online. Tracking " + str(len(self.tracked)) + " player(s).")
            for ref in self.legacy:
                try:
                    channel = self.get_channel(ref["channel_id"]) or await self.fetch_channel(ref["channel_id"])
                    await channel.get_partial_message(ref["message_id"]).delete()
                except discord.HTTPException:
                    pass  # already gone, or no permission: not a problem
            self.legacy = []
            await self.render_board(stopped=self.stopped_reason if self.waiting_for_ticket else "", force=True)
            if not self.waiting_for_ticket:
                await self.resolve_alert()

    async def on_guild_join(self, guild):
        await self.sync_commands(guild)

    # ---------- the embed ----------
    async def message_parts(self, stopped=""):
        """Returns (text, picture bytes or None) for the one shared message."""
        rows = []
        for pid, e in self.tracked.items():
            kind = classify(e["status"])
            big, small = activity_lines(e["status"], kind)
            rows.append({"pid": pid, "name": e["name"], "kind": kind, "big": big, "small": small,
                         "time": local_time_text(e["since"]) if e["status"] else ""})
        lines = []
        if stopped:
            lines.append("\u26D4 **Tracking stopped.** " + stopped)
        if not rows:
            lines.append("Nobody is being tracked. Use /track to add someone.")
        else:
            lines.append("-# Updates about every " + str(self.poll) + "s  \u00B7  Unknown does not mean "
                         "offline. Privacy settings can hide status.")
        png = None
        if rows:
            png = await asyncio.to_thread(build_board_image, rows, self.avatars)
        return "\n".join(lines)[:1900], png

    def make_view(self):
        """The row of bell buttons (None when nobody is tracked)."""
        if not self.tracked:
            return None
        view = discord.ui.View(timeout=None)
        for pid, e in list(self.tracked.items())[:MAX_BUTTONS]:
            view.add_item(NotifyButton(pid, e["name"], len(e["notify"])))
        return view

    async def toggle_notify(self, interaction, pid):
        entry = self.tracked.get(pid)
        if not entry:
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
        await self.render_board(stopped=self.stopped_reason if self.waiting_for_ticket else "")

    async def notify_queue(self, entry):
        """Pings everyone subscribed to this player. The ping deletes itself after 30 seconds."""
        if not self.board or not entry["notify"]:
            return
        users = sorted(entry["notify"])
        text = ("\U0001F514 " + " ".join("<@" + str(u) + ">" for u in users)
                + " **" + entry["name"] + "** is queuing!")
        mentions = discord.AllowedMentions(users=[discord.Object(id=u) for u in users])
        try:
            channel = self.get_channel(self.board["channel_id"]) or await self.fetch_channel(self.board["channel_id"])
            await channel.send(text[:1900], allowed_mentions=mentions,
                               delete_after=NOTIFY_DELETE_AFTER)
        except discord.HTTPException:
            print(sp.stamp() + "  Could not post the queue ping.")

    async def render_board(self, stopped="", force=False):
        """Edits the one shared message, only when something on it changed. If the message was
        deleted, posts a fresh one in the same channel."""
        if not self.board:
            return
        sig = (stopped, tuple((pid, e["name"], e["status"], int(e["since"]), len(e["notify"]))
                              for pid, e in self.tracked.items()))
        if sig == self.render_sig and not force:
            return
        text, png = await self.message_parts(stopped)

        def files():
            return [discord.File(io.BytesIO(png), filename="status.png")] if png else []

        cid, mid = self.board["channel_id"], self.board["message_id"]
        try:
            channel = self.get_channel(cid) or await self.fetch_channel(cid)
            await channel.get_partial_message(mid).edit(content=text, attachments=files(),
                                                        embeds=[], view=self.make_view())
            self.render_sig = sig
        except discord.NotFound:
            try:
                channel = self.get_channel(cid) or await self.fetch_channel(cid)
                message = await channel.send(content=text, files=files(), view=self.make_view())
                self.board = {"channel_id": message.channel.id, "message_id": message.id}
                self.render_sig = sig
                self.save()
                print(sp.stamp() + "  The status message was deleted, so a new one was posted.")
            except discord.HTTPException:
                print(sp.stamp() + "  The status message or channel is gone. Use /track to "
                      "post a new one.")
                self.board = None
                self.save()
        except discord.Forbidden:
            print(sp.stamp() + "  No permission to edit the status message.")
        except discord.HTTPException as e:
            print(sp.stamp() + "  Could not update the status message (HTTP " + str(e.status) + ").")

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
        if self.alert or not self.board:
            return  # already alerted, or there is no channel to post in yet
        user_id = os.environ.get("ALERT_USER_ID", "").strip()
        ping = "<@" + user_id + "> " if user_id.isdigit() else ""
        mentions = (discord.AllowedMentions(users=[discord.Object(id=int(user_id))])
                    if user_id.isdigit() else discord.AllowedMentions.none())
        text = (ping + "\u26A0\uFE0F **Siege tracker needs a fresh ticket.** " + reason
                + " Tracking is paused until you put in a new one (on Railway: change "
                "UBI_AUTHORIZATION and redeploy).")
        try:
            channel = self.get_channel(self.board["channel_id"]) or await self.fetch_channel(self.board["channel_id"])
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

    # ---------- the Ubisoft polling ----------
    async def stop_all(self, reason):
        self.stopped_reason = reason
        self.waiting_for_ticket = True
        print(sp.stamp() + "  " + reason + " Waiting for a fresh ticket in ticket.txt.")
        await self.render_board(stopped=reason + " Paste a fresh ticket into ticket.txt and save it.")
        await self.send_alert(reason)

    async def poll_loop(self):
        await self.wait_until_ready()
        wait_next = 1
        fail_wait = self.poll
        while True:
            try:
                await asyncio.wait_for(self.wake.wait(), timeout=wait_next)
            except asyncio.TimeoutError:
                pass
            self.wake.clear()

            if self.waiting_for_ticket:
                wait_next = TICKET_CHECK_GAP
                mtime = self.ticket_file_mtime()
                if mtime <= self.ticket_mtime:
                    continue  # ticket.txt has not changed yet
                self.ticket_mtime = mtime
                fresh = self.read_ticket()
                if not fresh:
                    continue  # changed but still empty/placeholder/unreadable
                self.ubi = fresh
                self.waiting_for_ticket = False
                self.stopped_reason = ""
                print(sp.stamp() + "  New ticket found in ticket.txt. Resuming.")
                await self.render_board()
                await self.resolve_alert()

            wait_next = self.poll
            if not self.tracked or self.ubi is None:
                continue
            gap = MIN_GAP - (time.time() - self.last_request)
            if gap > 0:
                await asyncio.sleep(gap)
            self.last_request = time.time()

            ids = list(self.tracked)
            auth, session_id, app_id = self.ubi
            try:
                payload = await asyncio.to_thread(sp.fetch_query, ids, auth, session_id, app_id,
                                                  self.query_text)
            except sp.AuthError:
                await self.stop_all("Ubisoft refused the ticket (401/403). It may have expired.")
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

            problem = sp.graphql_error(payload)
            if problem:
                print(sp.stamp() + "  Ubisoft rejected the query (" + problem[:100]
                      + "). Will try again next round.")
                continue

            now = time.time()
            started_queue = []
            for pid in ids:
                entry = self.tracked.get(pid)
                if not entry:
                    continue
                status = sp.describe_state(sp.pick_status(payload, pid, sp.SIEGE_SPACE_IDS))
                if status != entry["status"]:
                    if (entry["status"] is not None and classify(status) == "queue"
                            and classify(entry["status"]) != "queue"):
                        started_queue.append(entry)
                    entry["status"] = status
                    entry["since"] = now
                    print(sp.stamp() + "  " + entry["name"] + ": " + status)
                entry["checked"] = now
            await self.render_board()
            for entry in started_queue:
                await self.notify_queue(entry)


client = SiegeBot()


# ---------- the slash commands ----------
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
            + " Paste a fresh ticket into ticket.txt and save it; this will start working on its own.",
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

    if pid in client.tracked:
        await interaction.followup.send("That player is already being tracked.", ephemeral=True)
        return

    display = (name or "").strip()[:40] or looked_up_name[:40]
    if not display and client.ubi:
        auth, session_id, app_id = client.ubi
        try:
            looked_up = await asyncio.to_thread(sp.fetch_profile_name, pid, auth, session_id, app_id)
            if looked_up:
                display = looked_up[:40]
        except (sp.AuthError, sp.RetryLater):
            pass  # not fatal here: fall through to the "Player xxxxxxxx" fallback below
    display = display or ("Player " + pid[:8])
    client.tracked[pid] = {"name": display, "status": None, "since": time.time(), "checked": None,
                           "notify": set()}

    if client.board is None:
        # First player (or the old embed is gone): post the one shared embed in this channel.
        try:
            text, png = await client.message_parts()
            message = await interaction.channel.send(
                content=text, view=client.make_view(),
                files=[discord.File(io.BytesIO(png), filename="status.png")] if png else [])
        except discord.HTTPException:
            client.tracked.pop(pid, None)
            await interaction.followup.send(
                "I could not post here. Check that the bot has View Channel, Send Messages and "
                "Attach Files in this channel.", ephemeral=True)
            return
        client.board = {"channel_id": message.channel.id, "message_id": message.id}
        client.render_sig = None
        client.save()
        client.wake.set()
        await interaction.followup.send(
            "Tracking " + display + ". The status will update about every " + str(client.poll)
            + " seconds.", ephemeral=True)
        return

    client.save()
    await client.render_board()
    client.wake.set()
    await interaction.followup.send(
        "Added " + display + " to the status message in <#" + str(client.board["channel_id"]) + ">.",
        ephemeral=True)


def find_tracked(text):
    text = text.strip().lower()
    for pid, entry in client.tracked.items():
        if pid == text or entry["name"].lower() == text:
            return pid
    return None


async def tracked_name_choices(interaction: discord.Interaction, current: str):
    current = current.strip().lower()
    matches = [(pid, e) for pid, e in client.tracked.items() if current in e["name"].lower()]
    return [app_commands.Choice(name=e["name"][:100], value=pid) for pid, e in matches[:25]]


@client.tree.command(name="untrack", description="Stop tracking a player and remove them from the status")
@app_commands.describe(player="Pick from the list of currently tracked players")
@app_commands.autocomplete(player=tracked_name_choices)
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def untrack(interaction: discord.Interaction, player: str):
    pid = find_tracked(player)
    if not pid:
        await interaction.response.send_message("I am not tracking that player. Try /tracking.",
                                                ephemeral=True)
        return
    entry = client.tracked.pop(pid)
    if not client.tracked and client.board:
        # Nobody left: remove the embed message too.
        board = client.board
        client.board = None
        try:
            channel = client.get_channel(board["channel_id"]) or await client.fetch_channel(board["channel_id"])
            await channel.get_partial_message(board["message_id"]).delete()
        except discord.HTTPException:
            pass  # already gone, or no permission: not a problem
        client.save()
    else:
        client.save()
        await client.render_board()
    await interaction.response.send_message("Stopped tracking " + entry["name"] + ".", ephemeral=True)


last_match_call = 0.0


@client.tree.command(name="match", description="EXPERIMENTAL: try to see who is in the current match")
@app_commands.describe(player="A tracked player's name, or a profile ID")
@app_commands.autocomplete(player=tracked_name_choices)
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def match(interaction: discord.Interaction, player: str):
    global last_match_call
    if client.waiting_for_ticket or client.ubi is None:
        await interaction.response.send_message(
            "No working ticket right now. " + (client.stopped_reason or ""), ephemeral=True)
        return
    pid = find_tracked(player)
    if not pid:
        try:
            pid = str(uuid.UUID(player.strip()))
        except ValueError:
            await interaction.response.send_message(
                "That's not a tracked name or a profile ID.", ephemeral=True)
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
        for name, pid_found in guesses:
            if pid_found in seen:
                continue
            seen.add(pid_found)
            lines.append("- " + name)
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


@client.tree.command(name="tracking", description="List the players being tracked")
@app_commands.default_permissions(manage_guild=True)
@app_commands.guild_only()
async def tracking(interaction: discord.Interaction):
    if not client.tracked:
        await interaction.response.send_message("Nothing is being tracked.", ephemeral=True)
        return
    lines = [e["name"] for e in client.tracked.values()]
    text = "\n".join(lines)
    if client.board:
        text += "\n\nShown in one message in <#" + str(client.board["channel_id"]) + ">."
    if client.stopped_reason:
        text += "\n\nTracking is stopped: " + client.stopped_reason
    await interaction.response.send_message(text[:1900], ephemeral=True)


def main():
    token = os.environ.get("DISCORD_BOT_TOKEN", "").strip()
    if not token:
        sys.exit("Missing setting: DISCORD_BOT_TOKEN (check run_bot.bat)")

    client.ensure_ticket_file(os.environ.get("UBI_AUTHORIZATION", "").strip())
    client.ticket_mtime = client.ticket_file_mtime()
    fresh = client.read_ticket()
    if fresh:
        client.ubi = fresh
        print(sp.stamp() + "  Using the ticket from ticket.txt.")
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
