"""Siege presence Discord bot (slash commands).

Under the embed there is one button per tracked player ("\U0001F514 Name"). Anyone can press it to be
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
import json
import os
import re
import sys
import time
import uuid
from datetime import datetime, timezone
from typing import Optional

import discord
import requests
from discord import app_commands

import siege_presence as sp

MAX_TRACKED = 5   # keeps the Ubisoft request small and the channel tidy
# UNTESTED guess: Ubisoft's public profile picture address. If it is wrong, Discord simply shows no picture.
AVATAR_URL = "https://ubisoft-avatars.akamaized.net/{pid}/default_146_146.png"
RANK_REFRESH = 600          # seconds between rank/stat lookups per player (they change slowly)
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
USER_OWN_PROFILE = os.environ.get("UBI_OWN_PROFILE_ID", "").strip()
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


STATE_EMOJI = {"match": "\U0001F534", "queue": "\U0001F7E0", "lobby": "\U0001F7E2",
               "unknown": "\u26AB", "wait": "\u23F3"}
ROUND_RE = re.compile(r"round\s*(\d+)\s*/\s*(\d+)", re.IGNORECASE)


def classify(status):
    """Sorts Ubisoft's activity text into match / queue / lobby / unknown / wait."""
    low = (status or "").lower()
    if not low or low.startswith("waiting"):
        return "wait"
    if low.startswith("unknown"):
        return "unknown"
    if low.startswith("in lobby") or "menu" in low or low.startswith("in lobby"):
        return "lobby"
    if "queu" in low or "looking for" in low or "searching" in low or "matchmaking" in low:
        return "queue"
    return "match"


def progress_bar(text):
    """'Ranked - Round 3/6' -> '\u25B0\u25B0\u25B0\u25B1\u25B1\u25B1', or '' if there is no round number."""
    found = ROUND_RE.search(text or "")
    if not found:
        return ""
    now, total = int(found.group(1)), int(found.group(2))
    if total <= 0 or total > 20:
        return ""
    now = min(max(now, 0), total)
    return "\u25B0" * now + "\u25B1" * (total - now)


def pretty_status(text):
    """Bolds the first part (like the game mode) and tidies the dash."""
    parts = [p.strip() for p in str(text).split(" - ") if p.strip()]
    if not parts:
        return str(text)
    parts[0] = "**" + parts[0] + "**"
    return " \u00B7 ".join(parts)


def parse_rank(payload):
    """Turns Ubisoft's rank reply into (rank line, stats line), or None if it has no rank block.
    UNTESTED against a real reply: the field names come from the PC tool's rank code."""
    found = sp.find_skill_profiles(payload)
    if not found:
        return None

    def prof(item):
        return item.get("profile") or {}

    pc = [i for i in found if str(prof(i).get("platform_family") or "pc").lower() == "pc"] or found
    exact = [i for i in pc if str(prof(i).get("board_id") or "").lower() == "ranked"]
    loose = [i for i in pc if "ranked" in str(prof(i).get("board_id") or "").lower()]
    item = (exact or loose or pc)[0]
    profile = prof(item)
    stats = item.get("season_statistics") or {}
    outcomes = stats.get("match_outcomes") or {}

    rank = sp.to_int(profile.get("rank"))
    points = sp.to_int(profile.get("rank_points"))
    if rank <= 0:
        rank_line = "\U0001F3C5 **Unranked**"
    else:
        rank_line = ("\U0001F3C5 **" + sp.rank_name(rank) + "** \u00B7 " + format(points, ",")
                     + " RP  *(rank " + str(rank) + ")*")
    parts = []
    wins, losses = sp.to_int(outcomes.get("wins")), sp.to_int(outcomes.get("losses"))
    if wins + losses:
        parts.append("%.0f%% win" % (100.0 * wins / (wins + losses)))
    kills, deaths = sp.to_int(stats.get("kills")), sp.to_int(stats.get("deaths"))
    if deaths:
        parts.append("K/D %.2f" % (kills / deaths))
    if wins + losses:
        parts.append("%d games" % (wins + losses))
    return rank_line, ("\U0001F4CA " + " \u00B7 ".join(parts)) if parts else ""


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
        self.rank_off_until = 0.0  # if the rank route is refused, wait until this time to retry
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
                    "notify": set(), "rank_lines": None, "rank_time": 0.0,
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
            await self.render_board(stopped=self.stopped_reason if self.waiting_for_ticket else "")
            if not self.waiting_for_ticket:
                await self.resolve_alert()

    async def on_guild_join(self, guild):
        await self.sync_commands(guild)

    # ---------- the embed ----------
    def make_embeds(self, stopped=""):
        """One header card plus one small card per player (their picture sits left of the name).
        They all live in the same single message."""
        entries = list(self.tracked.values())
        pids = list(self.tracked.keys())
        kinds = [classify(e["status"]) for e in entries]
        colours = {"match": 0xE74C3C, "queue": 0xF39C12, "lobby": 0x2ECC71,
                   "unknown": 0x95A5A6, "wait": 0x95A5A6}
        if stopped:
            head_colour = 0x7F8C8D
        elif "match" in kinds:
            head_colour = 0xE74C3C
        elif "queue" in kinds:
            head_colour = 0xF39C12
        elif "lobby" in kinds:
            head_colour = 0x2ECC71
        elif entries:
            head_colour = 0x95A5A6
        else:
            head_colour = 0x5865F2
        head = discord.Embed(title="\U0001F3AE  Rainbow Six Siege  \u00B7  Live Status",
                             colour=discord.Colour(head_colour))

        lines = []
        summary = []
        for kind, label in (("match", "in a match"), ("queue", "queuing"), ("lobby", "in lobby")):
            count = kinds.count(kind)
            if count:
                summary.append(STATE_EMOJI[kind] + " **" + str(count) + "** " + label)
        if summary:
            lines.append("   ".join(summary))
        if not entries:
            lines.append("Nobody is being tracked. Use /track to add someone.")
        if "unknown" in kinds:
            lines.append("*Unknown does not mean offline. Privacy settings can hide status.*")
        if stopped:
            lines.append("\u26D4 **Tracking stopped.** " + stopped)
        if lines:
            head.description = "\n".join(lines)[:4000]
        embeds = [head]

        for pid, e, kind in zip(pids, entries, kinds):
            status = e["status"]
            if not status:
                value = "Waiting for the first check..."
            elif kind == "unknown":
                value = "Unknown (no active Siege activity found)"
            else:
                value = pretty_status(status)
                bar = progress_bar(status)
                if bar:
                    value += "\n" + bar
            rank_lines = e.get("rank_lines")
            if rank_lines:
                value += "\n" + "\n".join(x for x in rank_lines if x)
            if status:
                value += "\n\u23F1  since <t:%d:R>" % int(e["since"])
            card = discord.Embed(description=value[:4000], colour=discord.Colour(colours[kind]))
            card.set_author(name=STATE_EMOJI[kind] + "  " + e["name"][:200],
                            icon_url=AVATAR_URL.format(pid=pid))
            embeds.append(card)

        last = embeds[-1]
        checked = [e["checked"] for e in entries if e["checked"]]
        if checked:
            last.timestamp = datetime.fromtimestamp(max(checked), tz=timezone.utc)
        last.set_footer(text="Updates about every " + str(self.poll) + "s  \u00B7  Last checked")
        return embeds

    def make_view(self):
        """The row of bell buttons (None when nobody is tracked)."""
        if not self.tracked:
            return None
        view = discord.ui.View(timeout=None)
        for pid, e in self.tracked.items():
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

    async def render_board(self, stopped=""):
        """Edits the one shared embed. If its message was deleted, posts a fresh one there."""
        if not self.board:
            return
        embeds = self.make_embeds(stopped)
        cid, mid = self.board["channel_id"], self.board["message_id"]
        try:
            channel = self.get_channel(cid) or await self.fetch_channel(cid)
            await channel.get_partial_message(mid).edit(embeds=embeds, view=self.make_view())
        except discord.NotFound:
            try:
                channel = self.get_channel(cid) or await self.fetch_channel(cid)
                message = await channel.send(embeds=embeds, view=self.make_view())
                self.board = {"channel_id": message.channel.id, "message_id": message.id}
                self.save()
                print(sp.stamp() + "  The embed was deleted, so a new one was posted.")
            except discord.HTTPException:
                print(sp.stamp() + "  The embed's message or channel is gone. Use /track to "
                      "post a new one.")
                self.board = None
                self.save()
        except discord.Forbidden:
            print(sp.stamp() + "  No permission to edit the embed.")
        except discord.HTTPException as e:
            print(sp.stamp() + "  Could not update the embed (HTTP " + str(e.status) + ").")

    def note_ticket(self, auth):
        """Prints which field NAMES the ticket has (never the values). If the ticket names the
        account's own profile ID, uses it for the rank lookup's profile header (a guess that may
        help Ubisoft accept the rank route). A UBI_OWN_PROFILE_ID you set yourself always wins."""
        info = sp.ticket_info(auth)
        used = "no"
        if USER_OWN_PROFILE:
            used = "yes (from UBI_OWN_PROFILE_ID)"
        else:
            os.environ.pop("UBI_OWN_PROFILE_ID", None)
            for key in ("pid", "sub", "uid", "profileId", "profile_id"):
                try:
                    os.environ["UBI_OWN_PROFILE_ID"] = str(uuid.UUID(str(info.get(key) or "")))
                    used = "yes (from the ticket)"
                    break
                except ValueError:
                    continue
        print(sp.stamp() + "  Ticket fields: " + (", ".join(sorted(str(k) for k in info)) or "none")
              + ". Own profile ID for rank lookups: " + used + ".")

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

    async def refresh_ranks(self, auth, session_id, app_id):
        """Looks up rank, win rate and K/D for each player at most every 10 minutes."""
        if time.time() < self.rank_off_until:
            return
        for pid, entry in list(self.tracked.items()):
            now = time.time()
            if now - entry.get("rank_time", 0.0) < RANK_REFRESH:
                continue
            entry["rank_time"] = now
            try:
                payload = await asyncio.to_thread(sp.fetch_rank, pid, auth, session_id, app_id)
            except sp.RankRefused as e:
                print(sp.stamp() + "  " + str(e) + " Rank and stats are skipped for the next hour.")
                self.rank_off_until = time.time() + 3600
                return
            if payload is None:
                entry["rank_time"] = now - RANK_REFRESH + 60  # busy: try again in a minute
                continue
            lines = parse_rank(payload)
            if lines is None:
                print(sp.stamp() + "  Rank reply for " + entry["name"] + " was not recognized "
                      "(or they hide their stats).")
            entry["rank_lines"] = lines
            await asyncio.sleep(1)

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
                self.note_ticket(fresh[0])
                self.rank_off_until = 0.0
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
            await self.refresh_ranks(auth, session_id, app_id)
            await self.render_board()
            for entry in started_queue:
                await self.notify_queue(entry)


client = SiegeBot()


# ---------- the slash commands ----------
@client.tree.command(name="track", description="Track a Rainbow Six Siege player's status in this channel")
@app_commands.describe(player="The player's Ubisoft username, or their profile ID (a UUID)",
                       name="Name to show on the embed (optional; the username is used if left blank)")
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
    if len(client.tracked) >= MAX_TRACKED:
        await interaction.response.send_message(
            "The limit is " + str(MAX_TRACKED) + " tracked players. Use /untrack first.", ephemeral=True)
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
                           "notify": set(), "rank_lines": None, "rank_time": 0.0}

    if client.board is None:
        # First player (or the old embed is gone): post the one shared embed in this channel.
        try:
            message = await interaction.channel.send(embeds=client.make_embeds(), view=client.make_view())
        except discord.HTTPException:
            client.tracked.pop(pid, None)
            await interaction.followup.send(
                "I could not post here. Check that the bot has View Channel, Send Messages and "
                "Embed Links in this channel.", ephemeral=True)
            return
        client.board = {"channel_id": message.channel.id, "message_id": message.id}
        client.save()
        client.wake.set()
        await interaction.followup.send(
            "Tracking " + display + ". The embed will update about every " + str(client.poll)
            + " seconds.", ephemeral=True)
        return

    client.save()
    await client.render_board()
    client.wake.set()
    await interaction.followup.send(
        "Added " + display + " to the embed in <#" + str(client.board["channel_id"]) + ">.",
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


@client.tree.command(name="untrack", description="Stop tracking a player and delete their embed")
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
        text += "\n\nShown in one embed in <#" + str(client.board["channel_id"]) + ">."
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
        client.note_ticket(fresh[0])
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
