#!/usr/bin/env python3
"""
Intro-бот: запись на интро прямо в Telegram.

Участник открывает бота, коротко рассказывает о себе (необязательно),
выбирает слот (или промежуток, если они заданы в конфиге) либо экстра; экстра бот назначает сам,
напоминает за N минут до начала и после интро присылает короткий опрос.

Запуск:  python bot.py config.yaml
"""
from __future__ import annotations

import asyncio
import csv
import html
import io
import logging
import re
import secrets
import sqlite3
import sys
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Optional
from zoneinfo import ZoneInfo

import yaml
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.types import (
    BotCommand,
    BufferedInputFile,
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)

log = logging.getLogger("intro-bot")

MONTHS_RU = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля",
             "августа", "сентября", "октября", "ноября", "декабря"]


# --------------------------------------------------------------------------- #
# Утилиты
# --------------------------------------------------------------------------- #
def utcnow() -> datetime:
    return datetime.now(timezone.utc)


def iso(dt: Optional[datetime] = None) -> str:
    return (dt or utcnow()).isoformat(timespec="seconds")


def norm_text(s: Any) -> str:
    """Нормализация для сравнения вариантов слотов: регистр, тире, пробелы."""
    s = str(s or "").lower().replace("ё", "е")
    s = re.sub(r"[‐‑‒–—―−]", "-", s)
    s = re.sub(r"\s*-\s*", "-", s)
    s = re.sub(r"\s+", " ", s)
    return s.strip(" .")


class _SafeDict(dict):
    def __missing__(self, key):  # неизвестные {плейсхолдеры} остаются как есть
        return "{" + key + "}"


# --------------------------------------------------------------------------- #
# Конфиг
# --------------------------------------------------------------------------- #
@dataclass(eq=False)
class Extra:
    name: str
    username: str = ""  # без @
    about: str = ""

    @property
    def mention(self) -> str:
        return f"@{self.username}" if self.username else ""


@dataclass
class Slot:
    id: str
    title: str
    start: datetime
    meeting_point: str = ""
    extras: list[Extra] = field(default_factory=list)

    @property
    def time(self) -> str:
        return self.start.strftime("%H:%M")


@dataclass(eq=False)
class Range:
    """Промежуток времени, который выбирает участник. Внутри — несколько слотов;
    конкретный слот и экстра бот назначает сам."""
    id: str
    title: str
    slots: list[Slot]


class Config:
    def __init__(self, path: str):
        raw = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
        tg = raw["telegram"]
        self.bot_token: str = tg["bot_token"]
        self.admin_ids: list[int] = [int(x) for x in (tg.get("admin_chat_ids") or [])]
        # Групповой чат организаторов: сюда идут уведомления и карточки переполнений
        self.admin_chat_id: Optional[int] = int(tg["admin_group_chat_id"]) if tg.get("admin_group_chat_id") else None
        # Чат команды: только счёт записанных за час до слота. Команды и прочие уведомления сюда не идут.
        self.team_chat_id: Optional[int] = int(tg["team_chat_id"]) if tg.get("team_chat_id") else None
        self.team_notice_before: int = 60
        self.notify_new: bool = bool(tg.get("notify_admins_on_new", True))
        self.forward_replies: bool = bool(tg.get("forward_replies_to_admins", True))

        self.tz = ZoneInfo(raw.get("timezone", "Europe/Moscow"))
        self.db_path: str = raw.get("db_path", "intro_bot.sqlite3")
        self.group_size: int = int(raw.get("group_size", 6))
        self.remind_before: int = int(raw.get("remind_before_minutes", 30))
        self.slot_minutes: int = int(raw.get("slot_minutes", 30))               # длительность интро
        fb = raw.get("feedback") or {}
        self.feedback_on: bool = bool(fb.get("enabled", True))
        self.feedback_after: int = int(fb.get("after_minutes", 10))           # через сколько после конца слота
        self.feedback_window_h: int = int(fb.get("send_within_hours", 12))    # позже уже не шлём
        # Опрос: список вопросов (scale 1–5 | single | multi | text)
        self.survey: list[dict] = []
        for i, q in enumerate(raw.get("survey") or []):
            qtype = str(q.get("type", "text"))
            if qtype not in ("scale", "single", "multi", "text"):
                raise ValueError(f"Опрос, вопрос {i + 1}: неизвестный type {qtype}")
            opts = [(str(o["text"]), str(o.get("btn") or o["text"])) if isinstance(o, dict) else (str(o), str(o))
                    for o in (q.get("options") or [])]
            if qtype in ("single", "multi") and not opts:
                raise ValueError(f"Опрос, вопрос {i + 1}: нет вариантов (options)")
            qid = str(q.get("id") or f"q{i + 1}")
            self.survey.append({"id": qid, "type": qtype, "text": str(q.get("text") or "").strip(),
                                "short": str(q.get("short") or qid), "options": opts})
        if len({q["id"] for q in self.survey}) != len(self.survey):
            raise ValueError("Опрос: повторяющиеся id вопросов")
        ci = raw.get("checkin") or {}
        self.checkin_payload: str = str(ci.get("payload", "here"))           # t.me/<bot>?start=here
        self.checkin_early: int = int(ci.get("early_minutes", 45))           # отметка открыта за N мин до слота
        self.noshow_after: int = int(ci.get("noshow_after_minutes", 15))     # через N мин после начала — «не пришёл»
        self.noshow_message: bool = bool(ci.get("noshow_message", True))
        self.checkin_notify: bool = bool(ci.get("notify_admins", True))
        self.offline_extra_limit: int = int(ci.get("offline_extra_limit", 10))

        # Одноразовая рассылка. Пустой блок — ничего не шлём.
        # id помнит, кому уже ушло: успешная отправка этому id больше не повторяется.
        ann = raw.get("announce") or {}
        self.announce_id: str = str(ann.get("id") or "").strip()
        self.announce_text: str = str(ann.get("text") or "").strip()
        self.announce_opened: str = str(ann.get("opened") or "").strip()
        self.announce_booked: str = str(ann.get("booked") or "").strip()
        self.announce_at: Optional[datetime] = None
        self.announce_until: Optional[datetime] = None
        if self.announce_id:
            try:
                self.announce_at = datetime.strptime(str(ann["at"]), "%Y-%m-%d %H:%M").replace(tzinfo=self.tz)
                self.announce_until = datetime.strptime(str(ann["until"]), "%Y-%m-%d %H:%M").replace(tzinfo=self.tz)
            except (KeyError, TypeError, ValueError) as e:
                raise ValueError(f"announce: нужны at и until в формате YYYY-MM-DD HH:MM ({e})") from e
            if self.announce_until <= self.announce_at:
                raise ValueError("announce: until должен быть позже at")
            # text — одно сообщение всем, без кнопок. Иначе два текста и кнопки записи.
            if not self.announce_text and (not self.announce_opened or not self.announce_booked):
                raise ValueError("announce: нужен text либо оба текста, opened и booked")

        self.messages: dict = raw["messages"]

        # Справочник экстра (имя -> ник, описание)
        self.extras: list[Extra] = []
        for e in raw.get("extras") or []:
            self._extra(e)

        default_date = str(raw.get("date") or "")
        default_point = str(raw.get("meeting_point") or "")
        self.slots: list[Slot] = []
        seen = set()
        for s in raw["slots"]:
            sid = str(s["id"])
            if sid in seen:
                raise ValueError(f"Повторяющийся id слота: {sid}")
            seen.add(sid)
            title = str(s.get("title") or sid)
            extras = [self._extra(e) for e in (s.get("extras") or [])]
            if not extras:
                raise ValueError(f"В слоте {sid} нет ни одного экстра")
            start_raw = str(s["start"])
            if len(start_raw) <= 5:  # только время -> берём общую дату
                start_raw = f"{default_date} {start_raw}"
            start = datetime.strptime(start_raw, "%Y-%m-%d %H:%M").replace(tzinfo=self.tz)
            self.slots.append(Slot(sid, title, start, str(s.get("meeting_point") or default_point), extras))
        self.slots.sort(key=lambda s: s.start)
        self.slot_by_id = {s.id: s for s in self.slots}

        # Промежутки времени. Если в конфиге их нет — каждый слот сам себе промежуток.
        self.ranges: list[Range] = []
        for r in raw.get("ranges") or []:
            rid = str(r["id"])
            if ":" in rid or rid in {x.id for x in self.ranges}:
                raise ValueError(f"Некорректный или повторяющийся id промежутка: {rid}")
            ids = [str(x) for x in (r.get("slots") or [])]
            missing = [x for x in ids if x not in self.slot_by_id]
            if missing or not ids:
                raise ValueError(f"Промежуток {rid}: нет слотов или неизвестные id {missing}")
            slots = sorted((self.slot_by_id[x] for x in ids), key=lambda s: s.start)
            title = str(r.get("title") or
                        f"{slots[0].title.split('–')[0]}–{slots[-1].title.split('–')[-1]}")
            self.ranges.append(Range(rid, title, slots))
        if not self.ranges:
            self.ranges = [Range(s.id, s.title, [s]) for s in self.slots]
        self.ranges.sort(key=lambda r: r.slots[0].start)
        self.range_by_id = {r.id: r for r in self.ranges}

    def _extra(self, item: Any) -> Extra:
        """Найти экстра в справочнике по имени или добавить нового."""
        d = {"name": item} if isinstance(item, str) else dict(item)
        name = str(d["name"]).strip()
        ex = next((e for e in self.extras if norm_text(e.name) == norm_text(name)), None)
        if ex is None:
            ex = Extra(name=name)
            self.extras.append(ex)
        if d.get("username"):
            ex.username = str(d["username"]).strip().lstrip("@")
        if d.get("about"):
            ex.about = str(d["about"]).strip()
        return ex

    def extra_by_name(self, name: Optional[str]) -> Optional[Extra]:
        n = norm_text(name)
        return next((e for e in self.extras if norm_text(e.name) == n), None) if n else None

# --------------------------------------------------------------------------- #
# База
# --------------------------------------------------------------------------- #
SCHEMA = """
CREATE TABLE IF NOT EXISTS registrations(
    answer_key     TEXT PRIMARY KEY,
    received_at    TEXT NOT NULL,
    name           TEXT,
    tg_raw         TEXT,
    username       TEXT,
    slot_raw       TEXT,
    slot_id        TEXT,
    extra_username TEXT,
    extra_name     TEXT,
    chat_id        INTEGER,
    status         TEXT NOT NULL DEFAULT 'active',   -- active | declined | replaced
    sent_at        TEXT,
    confirmed_at   TEXT,
    declined_at    TEXT,
    reminded_at    TEXT
);
CREATE INDEX IF NOT EXISTS ix_reg_username ON registrations(username);
CREATE TABLE IF NOT EXISTS survey_answers(
    answer_key TEXT NOT NULL,
    qid        TEXT NOT NULL,
    value      TEXT,                                 -- scale: 1..5; single: номер варианта; multi: «1,3»; text: текст
    at         TEXT,
    PRIMARY KEY(answer_key, qid)
);
CREATE TABLE IF NOT EXISTS users(
    chat_id          INTEGER PRIMARY KEY,
    username         TEXT,
    claimed_username TEXT,
    first_name       TEXT,
    started_at       TEXT,
    awaiting_nick    INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS announcements(
    id      TEXT NOT NULL,
    chat_id INTEGER NOT NULL,    -- кому уже ушло; 0 — админам отправлена сводка
    sent_at TEXT NOT NULL,
    PRIMARY KEY(id, chat_id)
);
CREATE TABLE IF NOT EXISTS slot_notices(
    slot_id TEXT PRIMARY KEY,    -- счёт слота в чат команды уже отправлен
    sent_at TEXT NOT NULL
);
"""


MIGRATIONS = {
    "extra_raw": "ALTER TABLE registrations ADD COLUMN extra_raw TEXT",
    # NULL — назначен (или слот не распознан); choose — выбрать время у экстра; full — мест нет
    "pending": "ALTER TABLE registrations ADD COLUMN pending TEXT",
    "req_slot_id": "ALTER TABLE registrations ADD COLUMN req_slot_id TEXT",
    "req_extra": "ALTER TABLE registrations ADD COLUMN req_extra TEXT",
    "req_range_id": "ALTER TABLE registrations ADD COLUMN req_range_id TEXT",
    # form — старые записи из Яндекс Формы, bot — записался в Telegram
    "source": "ALTER TABLE registrations ADD COLUMN source TEXT NOT NULL DEFAULT 'form'",
    "moves": "ALTER TABLE registrations ADD COLUMN moves INTEGER NOT NULL DEFAULT 0",
    "nudged_at": "ALTER TABLE registrations ADD COLUMN nudged_at TEXT",
    # опрос после интро
    "feedback_sent_at": "ALTER TABLE registrations ADD COLUMN feedback_sent_at TEXT",
    "feedback_score": "ALTER TABLE registrations ADD COLUMN feedback_score INTEGER",   # 1..5
    "feedback_text": "ALTER TABLE registrations ADD COLUMN feedback_text TEXT",
    "feedback_at": "ALTER TABLE registrations ADD COLUMN feedback_at TEXT",
    "attended": "ALTER TABLE registrations ADD COLUMN attended TEXT",                  # yes | no
    "about": "ALTER TABLE registrations ADD COLUMN about TEXT",                        # рассказ о себе
    # отметка на стенде (QR ?start=here или /here); source: offline — пришёл без записи, manual — отметил организатор
    "checked_in_at": "ALTER TABLE registrations ADD COLUMN checked_in_at TEXT",
    "noshow_sent_at": "ALTER TABLE registrations ADD COLUMN noshow_sent_at TEXT",      # написали «мы тебя не видим»
    "fb_step": "ALTER TABLE registrations ADD COLUMN fb_step INTEGER",   # текущий вопрос опроса; -1 — опрос пройден
    "from_slot_id": "ALTER TABLE registrations ADD COLUMN from_slot_id TEXT",  # ушёл раньше со своего слота
}

USER_MIGRATIONS = {
    "start_payload": "ALTER TABLE users ADD COLUMN start_payload TEXT",   # метка первой ссылки (?start=...)
    "blocked_at": "ALTER TABLE users ADD COLUMN blocked_at TEXT",         # заблокировал бота
    "nudged_at": "ALTER TABLE users ADD COLUMN nudged_at TEXT",           # когда напоминали записаться
    "awaiting_feedback": "ALTER TABLE users ADD COLUMN awaiting_feedback TEXT",  # answer_key, ждём текст отзыва
    "about": "ALTER TABLE users ADD COLUMN about TEXT",                          # рассказ о себе
    "about_asked_at": "ALTER TABLE users ADD COLUMN about_asked_at TEXT",        # когда спросили «о себе»
    "awaiting_about": "ALTER TABLE users ADD COLUMN awaiting_about INTEGER NOT NULL DEFAULT 0",
    "checked_in_at": "ALTER TABLE users ADD COLUMN checked_in_at TEXT",          # первый скан QR на стенде
}


class DB:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path)
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(SCHEMA)
        cols = {r[1] for r in self.conn.execute("PRAGMA table_info(registrations)")}
        for col, sql in MIGRATIONS.items():
            if col not in cols:
                self.conn.execute(sql)
        ucols = {r[1] for r in self.conn.execute("PRAGMA table_info(users)")}
        for col, sql in USER_MIGRATIONS.items():
            if col not in ucols:
                self.conn.execute(sql)
        # раньше отказ не менял статус — чиним старые записи
        self.conn.execute("UPDATE registrations SET status='declined' "
                          "WHERE status='active' AND declined_at IS NOT NULL")
        self.conn.commit()

    def q(self, sql: str, *args) -> list[sqlite3.Row]:
        return self.conn.execute(sql, args).fetchall()

    def one(self, sql: str, *args) -> Optional[sqlite3.Row]:
        return self.conn.execute(sql, args).fetchone()

    def x(self, sql: str, *args) -> None:
        self.conn.execute(sql, args)
        self.conn.commit()


# --------------------------------------------------------------------------- #
# Логика
# --------------------------------------------------------------------------- #
class IntroService:
    def __init__(self, cfg: Config, db: DB, bot: Optional[Bot]):
        self.cfg = cfg
        self.db = db
        self.bot = bot
        self._lock = asyncio.Lock()

    # ---------- отправка ----------
    async def send(self, chat_id: int, text: str, markup: Optional[InlineKeyboardMarkup] = None,
                   *, preview: bool = False) -> bool:
        try:
            await self.bot.send_message(chat_id, text, reply_markup=markup,
                                        disable_web_page_preview=not preview)
            return True
        except TelegramForbiddenError:
            log.warning("Пользователь %s заблокировал бота", chat_id)
            self.db.x("UPDATE users SET blocked_at=COALESCE(blocked_at, ?) WHERE chat_id=?", iso(), chat_id)
        except TelegramBadRequest as e:
            log.error("Не удалось отправить %s: %s", chat_id, e)
        return False

    async def notify_admins(self, text: str, markup: Optional[InlineKeyboardMarkup] = None) -> None:
        if self.cfg.admin_chat_id:
            await self.send(self.cfg.admin_chat_id, text, markup)
            return
        for a in self.cfg.admin_ids:
            await self.send(a, text, markup)

    def is_admin(self, user_id: int, chat_id: Optional[int] = None) -> bool:
        """Личка (chat_id == user_id): только telegram.admin_chat_ids.
        Группа: только админ-чат telegram.admin_group_chat_id — в любых других группах команды
        организаторов не работают даже у админов, чтобы данные участников не утекли в общий чат."""
        if chat_id is None or chat_id == user_id:
            return user_id in self.cfg.admin_ids
        return self.cfg.admin_chat_id is not None and chat_id == self.cfg.admin_chat_id

    # ---------- шаблоны ----------
    def render(self, key: str, row: Optional[sqlite3.Row] = None, _tpl: Optional[str] = None, **extra) -> str:
        tpl = _tpl if _tpl is not None else self.cfg.messages.get(key, "")
        ctx: dict[str, Any] = {"remind_minutes": self.cfg.remind_before}
        if row is not None:
            slot = self.cfg.slot_by_id.get(row["slot_id"]) if row["slot_id"] else None
            user = self.db.one("SELECT first_name FROM users WHERE chat_id=?", row["chat_id"]) \
                if row["chat_id"] else None
            name = (row["name"] or "").strip() or (user["first_name"] if user else "") or "друг"
            ctx.update(name=name.split()[0] if name else "друг",
                       full_name=name,
                       tg_username=f"@{row['username']}" if row["username"] else "")
            req_slot = self.cfg.slot_by_id.get(row["req_slot_id"]) if row["req_slot_id"] else None
            req_range = self.cfg.range_by_id.get(row["req_range_id"]) if row["req_range_id"] else None
            req_extra = self.cfg.extra_by_name(row["req_extra"])
            req_title = req_range.title if req_range else req_slot.title if req_slot else (row["slot_raw"] or "")
            ctx.update(requested=req_title,
                       requested_extra=req_extra.name if req_extra else (row["extra_raw"] or ""))
            if slot:
                ex = self.cfg.extra_by_name(row["extra_name"])
                uname = row["extra_username"] or (ex.username if ex else "")
                ctx.update(slot=slot.title,
                           time=slot.time,
                           date=f"{slot.start.day} {MONTHS_RU[slot.start.month - 1]}",
                           meeting_point=slot.meeting_point,
                           extra_name=row["extra_name"] or "",
                           extra_about=ex.about if ex else "",
                           extra_username=f"@{uname}" if uname else "",
                           extra_contact=f" (@{uname})" if uname else "")
        ctx.update(extra)
        safe = _SafeDict({k: html.escape(str(v)) for k, v in ctx.items()})
        text = tpl.format_map(safe).strip()
        return re.sub(r"\n{3,}", "\n\n", text)

    def buttons(self, key: str) -> InlineKeyboardMarkup:
        m = self.cfg.messages
        return InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text=m.get("btn_confirm", "✅ Подтверждаю"), callback_data=f"c:{key}")],
            [InlineKeyboardButton(text=m.get("btn_reschedule", "🔁 Другое время"), callback_data=f"r:{key}"),
             InlineKeyboardButton(text=m.get("btn_decline", "❌ Не смогу"), callback_data=f"d:{key}")],
        ])

    # ---------- места и распределение ----------
    def counts_as_participant(self, chat_id: Optional[int]) -> bool:
        """Админ не занимает место в шестёрке и не входит в статистику. Запись без chat id — участник."""
        return not chat_id or not self.is_admin(chat_id)

    def participant_filter(self, column: str = "chat_id") -> tuple[str, list]:
        ids = self.cfg.admin_ids
        if not ids:
            return "1=1", []
        return f"({column} IS NULL OR {column} NOT IN ({','.join('?' * len(ids))}))", list(ids)

    def load(self, slot: Slot, extra: Extra, exclude_key: str = "") -> int:
        clause, args = self.participant_filter()
        return self.db.one(
            "SELECT COUNT(*) c FROM registrations WHERE status='active' AND declined_at IS NULL "
            "AND slot_id=? AND extra_name=? AND answer_key<>? AND " + clause,
            slot.id, extra.name, exclude_key, *args)["c"]

    def offline_load(self, slot: Slot, extra: Extra, exclude_key: str = "") -> int:
        """Новые люди со стенда: QR без своей записи и /here без записи. Перенос онлайн-записи сюда не входит."""
        clause, args = self.participant_filter()
        return self.db.one(
            "SELECT COUNT(*) c FROM registrations WHERE status='active' AND declined_at IS NULL "
            "AND slot_id=? AND extra_name=? AND source IN ('offline','manual') AND answer_key<>? AND " + clause,
            slot.id, extra.name, exclude_key, *args)["c"]

    def overbook_suffix(self, over: int, over_cap: int) -> str:
        """Хвост к заполненности: сколько новых людей со стенда уже сидит у экстра из лимита 10."""
        return f" · овербукинг {over}/{over_cap}" if over else ""

    def offline_free_extra(self, slot: Slot, only: Optional[Extra] = None,
                           exclude_key: str = "") -> Optional[Extra]:
        """Наименее заполненный экстра слота, которому со стенда можно добавить ещё человека."""
        cands = [only] if only else slot.extras
        cands = [e for e in cands if e in slot.extras
                 and self.offline_load(slot, e, exclude_key) < self.cfg.offline_extra_limit]
        return min(cands, key=lambda e: self.load(slot, e, exclude_key)) if cands else None

    def free_extra(self, slot: Slot, only: Optional[Extra] = None, exclude_key: str = "") -> Optional[Extra]:
        """Наименее загруженный экстра слота со свободным местом (или None)."""
        cands = [only] if only else slot.extras
        cands = [e for e in cands if e in slot.extras and self.load(slot, e, exclude_key) < self.cfg.group_size]
        return min(cands, key=lambda e: self.load(slot, e, exclude_key)) if cands else None

    def is_future(self, slot: Slot) -> bool:
        return slot.start > utcnow()

    def best_in(self, slots: list[Slot], prefer: Optional[Extra] = None, exclude_key: str = "",
                exclude_slot: Optional[str] = None, ignore_limit: bool = False,
                only: Optional[Extra] = None) -> Optional[tuple[Slot, Extra]]:
        """Куда посадить человека среди слотов: к наименее загруженному экстра
        (желаемый экстра — в приоритете, при равенстве — более ранний слот)."""
        cands = []
        for s in slots:
            if s.id == exclude_slot or not self.is_future(s):
                continue
            for e in s.extras:
                if only is not None and e is not only:
                    continue
                n = self.load(s, e, exclude_key)
                if ignore_limit or n < self.cfg.group_size:
                    cands.append(((prefer is not None and e is not prefer), n, s.start, s, e))
        if not cands:
            return None
        best = min(cands, key=lambda c: c[:3])
        return best[3], best[4]

    def free_ranges(self, row: Optional[sqlite3.Row] = None) -> list[Range]:
        """Промежутки, где ещё есть места (для записи впервые или переноса)."""
        key = row["answer_key"] if row else ""
        cur = row["slot_id"] if row else None
        return [r for r in self.cfg.ranges if self.best_in(r.slots, exclude_key=key, exclude_slot=cur)]

    def options(self, row: sqlite3.Row) -> list[Range]:
        return self.free_ranges(row)

    def insert(self, key: str, name: str, tg_raw: str, username: Optional[str], slot_raw: str,
               extra_raw: str, res: dict, chat_id: Optional[int], source: str, confirmed: bool = False) -> None:
        self.db.x(
            "INSERT INTO registrations(answer_key, received_at, name, tg_raw, username, slot_raw, extra_raw,"
            " slot_id, extra_username, extra_name, pending, req_slot_id, req_extra, req_range_id, chat_id,"
            " source, confirmed_at)"
            " VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            key, iso(), name, tg_raw, username, slot_raw, extra_raw,
            res["slot_id"], res["extra_username"], res["extra_name"], res["pending"],
            res["req_slot_id"], res["req_extra"], res.get("req_range_id"), chat_id, source,
            iso() if confirmed and res["slot_id"] else None)

    # ---------- запись в боте ----------
    def active_row(self, chat_id: int) -> Optional[sqlite3.Row]:
        return self.db.one("SELECT * FROM registrations WHERE chat_id=? AND status='active' "
                           "ORDER BY received_at DESC LIMIT 1", chat_id)

    def signup_markup(self, row: Optional[sqlite3.Row] = None) -> Optional[InlineKeyboardMarkup]:
        """Кнопки слотов (или промежутков) + «выбрать экстра».
        Без записи — s:<range> (новая запись), с записью — p:<key>:<range> (перенос)."""
        ranges = self.free_ranges(row)
        extras = self.free_extras(row)
        if not ranges and not extras:
            return None
        data = (lambda r: f"p:{row['answer_key']}:{r.id}") if row else (lambda r: f"s:{r.id}")
        btns = [InlineKeyboardButton(text=f"🕐 {r.title}", callback_data=data(r)) for r in ranges]
        per_row = 2 if len(btns) > 4 else 1  # много слотов — по два в ряд, чтобы список был короче
        kb = [btns[i:i + per_row] for i in range(0, len(btns), per_row)]
        if extras:
            kb.append([InlineKeyboardButton(text=self.cfg.messages.get("btn_choose_extra", "👤 Выбрать экстра"),
                                            callback_data="x")])
        return InlineKeyboardMarkup(inline_keyboard=kb)

    async def begin_signup(self, chat_id: int, first_name: str) -> None:
        """Новая запись: сначала необязательный вопрос «о себе» (один раз), потом выбор времени."""
        name = first_name or "друг"
        user = self.db.one("SELECT about_asked_at, awaiting_about FROM users WHERE chat_id=?", chat_id)
        if user and (not user["about_asked_at"] or user["awaiting_about"]) and self.signup_markup():
            self.db.x("UPDATE users SET awaiting_about=1, about_asked_at=? WHERE chat_id=?", iso(), chat_id)
            skip = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
                text=self.cfg.messages.get("btn_skip", "Пропустить"), callback_data="ab")]])
            await self.send(chat_id, self.render("ask_about", None, name=name), skip)
            return
        await self.offer_signup(chat_id, "signup_start", name=name)

    async def save_about(self, chat_id: int, first_name: str, text: Optional[str]) -> None:
        """Ответ на «о себе» (text=None — нажали «Пропустить»), затем выбор времени."""
        self.db.x("UPDATE users SET awaiting_about=0 WHERE chat_id=?", chat_id)
        if text:
            about = text.strip()[:1000]
            self.db.x("UPDATE users SET about=? WHERE chat_id=?", about, chat_id)
            # если запись уже есть (например, выбрал время, не дописав), обновим и её
            self.db.x("UPDATE registrations SET about=? WHERE chat_id=? AND status='active'", about, chat_id)
        if self.active_row(chat_id):
            return
        await self.offer_signup(chat_id, "signup_after_about" if text else "signup_after_skip",
                                name=first_name or "друг")

    async def offer_signup(self, chat_id: int, template: str, **ctx) -> None:
        markup = self.signup_markup()
        if markup:
            await self.send(chat_id, self.render(template, None, **ctx), markup)
        else:
            await self.send(chat_id, self.render("signup_no_places", None, **ctx))

    # ---- выбор экстра
    def extra_free_slots(self, extra: Extra, row: Optional[sqlite3.Row] = None) -> list[Slot]:
        key = row["answer_key"] if row else ""
        cur = (row["slot_id"], row["extra_name"]) if row else (None, None)
        return [s for s in self.cfg.slots
                if extra in s.extras and self.is_future(s) and (s.id, extra.name) != cur
                and self.load(s, extra, key) < self.cfg.group_size]

    def free_extras(self, row: Optional[sqlite3.Row] = None) -> list[tuple[Extra, list[Slot]]]:
        out = []
        for e in self.cfg.extras:
            free = self.extra_free_slots(e, row)
            if free:
                out.append((e, free))
        return out

    async def show_extras(self, chat_id: int) -> str:
        row = self.active_row(chat_id)
        extras = self.free_extras(row)
        if not extras:
            return "Свободных мест у экстра нет"
        idx = {e.name: i for i, e in enumerate(self.cfg.extras)}
        lines = []
        for e, slots in extras:
            about = f" — {html.escape(e.about)}" if e.about else ""
            lines.append(f"<b>{html.escape(e.name)}</b>{about}\n🕐 " + ", ".join(html.escape(s.title) for s in slots))
        kb = [[InlineKeyboardButton(text=e.name, callback_data=f"e:{idx[e.name]}")] for e, _ in extras]
        kb.append([InlineKeyboardButton(text=self.cfg.messages.get("btn_back", "← К выбору времени"),
                                        callback_data="b")])
        text = self.render("signup_extras", row) + "\n\n" + "\n\n".join(lines)
        await self.send(chat_id, text, InlineKeyboardMarkup(inline_keyboard=kb))
        return "Готово"

    async def show_times(self, chat_id: int, first_name: str) -> str:
        """Кнопка «назад»: снова показать промежутки."""
        row = self.active_row(chat_id)
        if row:
            return await self.reschedule(chat_id, row["answer_key"])
        await self.offer_signup(chat_id, "signup_start", name=first_name or "друг")
        return "Готово"

    async def pick_extra(self, chat_id: int, username: Optional[str], full_name: str, extra_idx: int,
                         slot_id: Optional[str] = None) -> str:
        """Человек выбрал экстра (и, если у экстра несколько слотов, — время)."""
        extra = self.cfg.extras[extra_idx] if 0 <= extra_idx < len(self.cfg.extras) else None
        if not extra:
            return "Вариант не найден"
        row = self.active_row(chat_id)
        free = self.extra_free_slots(extra, row)
        if slot_id:
            free = [s for s in free if s.id == slot_id]
        if not free:
            await self.send(chat_id, self.render("extra_full", row, extra_name=extra.name),
                            self.signup_markup(row))
            return "Мест нет"
        if len(free) > 1:
            kb = [[InlineKeyboardButton(text=f"🕐 {s.title}", callback_data=f"e:{extra_idx}:{s.id}")] for s in free]
            kb.append([InlineKeyboardButton(text=self.cfg.messages.get("btn_back", "← К выбору времени"),
                                            callback_data="b")])
            await self.send(chat_id, self.render("signup_extra_time", row, extra_name=extra.name),
                            InlineKeyboardMarkup(inline_keyboard=kb))
            return "Готово"
        target = free[0]
        return await self.place(
            chat_id, username, full_name,
            lambda cur: (target, extra) if self.load(target, extra, cur["answer_key"] if cur else "")
            < self.cfg.group_size and self.is_future(target) else None,
            req_extra=extra.name, label=f"экстра {extra.name}")

    async def signup(self, chat_id: int, username: Optional[str], full_name: str, range_id: str,
                     key: Optional[str] = None) -> str:
        """Человек выбрал промежуток кнопкой (новая запись или перенос)."""
        rng = self.cfg.range_by_id.get(range_id)
        if not rng:
            return "Вариант не найден"

        def choose(cur):
            want = self.cfg.extra_by_name(cur["req_extra"]) if cur else None
            return self.best_in(rng.slots, prefer=want, exclude_key=cur["answer_key"] if cur else "",
                                exclude_slot=cur["slot_id"] if cur else None)
        return await self.place(chat_id, username, full_name, choose, req_range=rng.id,
                                label=f"{'слот' if len(rng.slots) == 1 else 'промежуток'} {rng.title}", key=key)

    async def place(self, chat_id: int, username: Optional[str], full_name: str, choose,
                    req_range: Optional[str] = None, req_extra: Optional[str] = None, label: str = "",
                    key: Optional[str] = None) -> str:
        """Записать человека или перенести его запись. choose(cur_row) -> (slot, extra) | None
        вызывается под блокировкой, поэтому двое не займут одно последнее место."""
        uname = (username or "").lower() or None
        async with self._lock:
            if key:
                cur = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
                if not cur or cur["chat_id"] != chat_id:
                    return "Запись не найдена"
                if cur["status"] != "active":
                    return "Эта запись устарела — смотри последнее сообщение"
            else:
                cur = self.active_row(chat_id)
            hit = choose(cur)
            old = self.cfg.slot_by_id.get(cur["slot_id"]) if cur and cur["slot_id"] else None
            if hit:
                slot, extra = hit
                if cur:
                    key = cur["answer_key"]
                    self.db.x("UPDATE registrations SET slot_id=?, extra_name=?, extra_username=?, pending=NULL, "
                              "req_range_id=?, req_extra=?, confirmed_at=?, declined_at=NULL, reminded_at=NULL, "
                              "noshow_sent_at=NULL, attended=CASE WHEN checked_in_at IS NULL THEN NULL ELSE attended END, "
                              "moves=moves+? WHERE answer_key=?",
                              slot.id, extra.name, extra.username or None, req_range, req_extra, iso(),
                              1 if old else 0, key)
                else:
                    key = f"tg{chat_id}-{int(utcnow().timestamp())}{secrets.token_hex(2)}"
                    if uname:
                        self.db.x("UPDATE registrations SET status='replaced' WHERE username=? AND status='active'",
                                  uname)
                    res = {"slot_id": slot.id, "extra_name": extra.name, "extra_username": extra.username or None,
                           "pending": None, "req_slot_id": None, "req_extra": req_extra, "req_range_id": req_range}
                    rng = self.cfg.range_by_id.get(req_range) if req_range else None
                    self.insert(key, full_name, f"@{uname}" if uname else f"tg id {chat_id}", uname,
                                rng.title if rng else "", req_extra or "", res, chat_id, "bot", confirmed=True)
                    u = self.db.one("SELECT about FROM users WHERE chat_id=?", chat_id)
                    if u and u["about"]:
                        self.db.x("UPDATE registrations SET about=? WHERE answer_key=?", u["about"], key)
                self.db.x("UPDATE users SET awaiting_about=0 WHERE chat_id=?", chat_id)
        if not hit:
            if cur:
                markup = self.options_markup(cur)
                await self.send(chat_id, self.render("option_taken" if markup else "no_free_slots", cur), markup)
            else:
                await self.offer_signup(chat_id, "option_taken")
            return "Место только что заняли"
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        await self.send(chat_id, self.render("picked", row), self.after_pick_buttons(key))
        if not row["sent_at"]:
            self.db.x("UPDATE registrations SET sent_at=? WHERE answer_key=?", iso(), key)
        lbl = f", {html.escape(label)}" if label else ""
        if not cur:
            log.info("Запись через бота %s: %s -> %s / %s", key, uname or chat_id, slot.id, extra.name)
            if self.cfg.notify_new:
                how = f" ({html.escape(label)})" if label else ""
                about = f"\n💬 {html.escape(row['about'])}" if row["about"] else ""
                await self.notify_admins(f"🆕 {self.who(row)} → {self.place_text(row)}{how}{about}")
        else:
            moved = f", перенос с {html.escape(old.title)}" if old else ""
            await self.notify_admins(f"🔁 {self.who(row)} → {self.place_text(row)} ({lbl.lstrip(', ')}{moved}) ✅")
        return "Готово"

    def after_pick_buttons(self, key: str) -> InlineKeyboardMarkup:
        m = self.cfg.messages
        return InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text=m.get("btn_reschedule", "🔁 Другое время"), callback_data=f"r:{key}"),
            InlineKeyboardButton(text=m.get("btn_decline", "❌ Не смогу"), callback_data=f"d:{key}")]])

    def who(self, row: sqlite3.Row) -> str:
        if row["username"]:
            s = f"@{row['username']}"
        else:
            s = row["tg_raw"] or "без ника"
        if row["name"]:
            s = f"{row['name']} {s}"
        return html.escape(s)

    def place_text(self, row: sqlite3.Row) -> str:
        slot = self.cfg.slot_by_id.get(row["slot_id"])
        ex = self.cfg.extra_by_name(row["extra_name"])
        if not slot:
            return "?"
        n = self.load(slot, ex) if ex else 0
        return f"{html.escape(slot.title)}, экстра {html.escape(row['extra_name'] or '?')} ({n}/{self.cfg.group_size})"

    def requested_text(self, row: sqlite3.Row) -> str:
        rng = self.cfg.range_by_id.get(row["req_range_id"]) if row["req_range_id"] else None
        slot = self.cfg.slot_by_id.get(row["req_slot_id"]) if row["req_slot_id"] else None
        return " / ".join(html.escape(x) for x in (
            rng.title if rng else slot.title if slot else "",
            f"экстра {row['req_extra']}" if row["req_extra"] else "") if x)

    def options_markup(self, row: sqlite3.Row) -> Optional[InlineKeyboardMarkup]:
        return self.signup_markup(row)

    async def deliver(self, key: str, force: bool = False) -> None:
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        if not row or not row["chat_id"] or row["status"] != "active":
            return
        if row["sent_at"] and not force:
            return
        if row["slot_id"]:
            done = row["confirmed_at"] or row["declined_at"]
            text = self.render("registered", row)
            if done:
                text += "\n\n" + self.render("confirmed" if row["confirmed_at"] else "declined", row)
            markup = None if done else self.buttons(key)
        elif row["pending"]:
            markup = self.options_markup(row)
            tpl = "choose_slot" if row["pending"] == "choose" else "slot_full"
            text = self.render(tpl if markup else "no_free_slots", row)
        else:
            return
        if await self.send(row["chat_id"], text, markup):
            if not row["sent_at"]:
                self.db.x("UPDATE registrations SET sent_at=? WHERE answer_key=?", iso(), key)

    async def deliver_pending(self) -> None:
        for r in self.db.q("SELECT answer_key FROM registrations WHERE status='active' AND chat_id IS NOT NULL "
                           "AND (slot_id IS NOT NULL OR pending IS NOT NULL) AND sent_at IS NULL"):
            await self.deliver(r["answer_key"])

    # ---------- выбор / перенос / сверх лимита ----------
    async def pick_option(self, chat_id: int, key: str, range_id: str) -> str:
        """Кнопка промежутка под конкретной записью (перенос)."""
        return await self.signup(chat_id, None, "", range_id, key=key)

    async def reschedule(self, chat_id: int, key: str) -> str:
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        if not row or row["chat_id"] != chat_id:
            return "Запись не найдена"
        if row["status"] != "active":
            return "Эта запись устарела — смотри последнее сообщение"
        markup = self.options_markup(row)
        await self.send(chat_id, self.render("reschedule" if markup else "no_free_slots", row), markup)
        return "Готово"

    async def force_assign(self, admin: str, key: str) -> str:
        async with self._lock:
            row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
            if not row or row["status"] != "active":
                return "Запись устарела"
            if row["slot_id"]:
                return "Уже записан(а): " + self.cfg.slot_by_id[row["slot_id"]].title
            want = self.cfg.extra_by_name(row["req_extra"])
            rng = self.cfg.range_by_id.get(row["req_range_id"]) if row["req_range_id"] else None
            slot = self.cfg.slot_by_id.get(row["req_slot_id"]) if row["req_slot_id"] else None
            pool = rng.slots if rng else [slot] if slot else \
                [s for s in self.cfg.slots if want in s.extras] if want else []
            hit = self.best_in(pool, prefer=want, ignore_limit=True)
            if not hit:
                return "Не знаю, в какой слот записать"
            slot, extra = hit
            self.db.x("UPDATE registrations SET slot_id=?, extra_name=?, extra_username=?, pending=NULL, "
                      "sent_at=NULL WHERE answer_key=?", slot.id, extra.name, extra.username or None, key)
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        await self.notify_admins(f"➕ {html.escape(admin)} записал(а) {self.who(row)} сверх лимита → {self.place_text(row)}")
        await self.deliver(key, force=True)
        return "Записано"

    # ---------- события Telegram ----------
    async def handle_start(self, chat_id: int, username: Optional[str], first_name: str,
                           payload: str = "", full_name: str = "") -> None:
        uname = (username or "").lower() or None
        self.db.x(
            "INSERT INTO users(chat_id, username, first_name, started_at, start_payload) VALUES(?,?,?,?,?) "
            "ON CONFLICT(chat_id) DO UPDATE SET username=excluded.username, first_name=excluded.first_name, "
            "start_payload=COALESCE(users.start_payload, excluded.start_payload), blocked_at=NULL",
            chat_id, uname, first_name, iso(), payload or None)

        if uname:  # подхватить запись, сделанную раньше по нику (старые заявки)
            self.db.x("UPDATE registrations SET chat_id=? WHERE username=? AND status='active' "
                      "AND (chat_id IS NULL OR chat_id=?)", chat_id, uname, chat_id)
        rows = self.db.q("SELECT * FROM registrations WHERE chat_id=? AND status='active'", chat_id)

        if payload == self.cfg.checkin_payload:  # QR на стенде
            await self.handle_checkin(chat_id, username, first_name, full_name or first_name)
            return

        if rows:
            self.db.x("UPDATE users SET awaiting_about=0 WHERE chat_id=?", chat_id)
            for r in rows:
                if r["slot_id"] or r["pending"]:
                    await self.deliver(r["answer_key"], force=True)
                else:
                    await self.send(chat_id, self.render("waiting_slot", r))
            return

        await self.begin_signup(chat_id, first_name)

    async def handle_signup_cmd(self, chat_id: int, first_name: str) -> None:
        """/signup: записаться (или перенести запись, если она уже есть)."""
        row = self.db.one("SELECT * FROM registrations WHERE chat_id=? AND status='active' "
                          "ORDER BY received_at DESC LIMIT 1", chat_id)
        if row:
            await self.reschedule(chat_id, row["answer_key"])
        else:
            await self.begin_signup(chat_id, first_name)

    async def handle_text(self, chat_id: int, username: Optional[str], first_name: str, text: str) -> None:
        user = self.db.one("SELECT * FROM users WHERE chat_id=?", chat_id)
        if user and user["awaiting_feedback"]:
            await self.handle_feedback_text(chat_id, user["awaiting_feedback"], text)
            return
        if user and user["awaiting_about"]:
            await self.save_about(chat_id, first_name, text)
            return

        if self.cfg.forward_replies:
            await self.notify_admins(f"💬 {self._who(username, first_name, chat_id)}:\n{html.escape(text)}")
        if not self.active_row(chat_id) and not self.is_admin(chat_id):
            await self.send(chat_id, self.render("text_hint"))

    @staticmethod
    def _who(username, first_name, chat_id) -> str:
        return html.escape(f"@{username}" if username else f"{first_name} (id {chat_id})")

    async def handle_answer(self, chat_id: int, key: str, confirm: bool) -> str:
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        if not row or row["chat_id"] != chat_id:
            return "Запись не найдена"
        if row["status"] != "active":
            return "Эта запись устарела — смотри последнее сообщение"
        if confirm:
            self.db.x("UPDATE registrations SET confirmed_at=?, declined_at=NULL WHERE answer_key=?", iso(), key)
        else:
            self.db.x("UPDATE registrations SET status='declined', declined_at=?, confirmed_at=NULL "
                      "WHERE answer_key=?", iso(), key)
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        await self.send(chat_id, self.render("confirmed" if confirm else "declined", row))
        slot = self.cfg.slot_by_id.get(row["slot_id"])
        who = html.escape(f"@{row['username']}" if row["username"] else (row["name"] or str(chat_id)))
        mark = "✅ подтвердил(а)" if confirm else "❌ отказался(-ась) от записи на"
        await self.notify_admins(f"{who} {mark} {html.escape(slot.title if slot else '?')}, "
                                 f"экстра {html.escape(row['extra_name'] or '?')}")
        return "Готово"

    # ---------- отметка на стенде ----------
    def checkin_window(self, now: Optional[datetime] = None, exclude: Optional[str] = None) -> list[Slot]:
        """Слоты, которые сейчас идут со стенда: за checkin_early мин до начала и noshow_after мин после."""
        now = now or utcnow()
        return [s for s in self.cfg.slots if s.id != exclude
                and s.start - timedelta(minutes=self.cfg.checkin_early) <= now
                < s.start + timedelta(minutes=self.cfg.noshow_after)]

    def checkin_slot(self, now: Optional[datetime] = None, exclude: Optional[str] = None) -> Optional[Slot]:
        """Ближайший слот окна, куда ещё можно добавить человека со стенда."""
        free = [s for s in self.checkin_window(now, exclude) if self.offline_free_extra(s)]
        return free[0] if free else None

    def in_own_window(self, slot: Slot, now: datetime) -> bool:
        return slot.start - timedelta(minutes=self.cfg.checkin_early) <= now < self.slot_end(slot)

    async def handle_checkin(self, chat_id: int, username: Optional[str], first_name: str, full_name: str,
                             now: Optional[datetime] = None) -> None:
        """Человек отсканировал QR на стенде (или нажал «Я тут»). Отмечаем сразу, где можно."""
        now = now or utcnow()
        name = first_name or "друг"
        self.db.x("UPDATE users SET checked_in_at=COALESCE(checked_in_at, ?), awaiting_about=0 WHERE chat_id=?",
                  iso(), chat_id)
        cur = self.active_row(chat_id)
        own = self.cfg.slot_by_id.get(cur["slot_id"]) if cur and cur["slot_id"] else None
        if own:
            if cur["checked_in_at"] and cur["attended"] == "yes":
                await self.send(chat_id, self.render("checkin_again", cur))
                return
            if self.in_own_window(own, now):
                ex = self.cfg.extra_by_name(cur["extra_name"])
                await self.checkin_place(chat_id, username, full_name, own, ex)
                return
        target = self.checkin_slot(now, exclude=own.id if own else None)
        m = self.cfg.messages
        if own and target:
            kb = [[InlineKeyboardButton(text=f"{m.get('btn_go_now', '🚶 Иду сейчас')} ({target.title})",
                                        callback_data=f"h:{target.id}:a")]]
            if own.start > now:
                kb.append([InlineKeyboardButton(text=f"{m.get('btn_stay', '🕐 Приду в своё время')} ({own.time})",
                                                callback_data="hs")])
            tpl = "checkin_other_time" if own.start > now else "checkin_missed"
            await self.send(chat_id, self.render(tpl, cur, now_slot=target.title), InlineKeyboardMarkup(inline_keyboard=kb))
            return
        if own and own.start > now:
            await self.send(chat_id, self.render("checkin_later", cur))
            return
        if not target:
            if self.checkin_window(now, exclude=own.id if own else None):
                await self.send_offline_full(chat_id, name, cur)
                return
            markup = self.signup_markup(cur)
            await self.send(chat_id, self.render("checkin_no_slot" if markup else "signup_no_places", cur, name=name),
                            markup)
            return
        if len(target.extras) == 1:
            if await self.checkin_place(chat_id, username, full_name, target, target.extras[0]) is None:
                await self.send_offline_full(chat_id, name, cur)
            return
        open_extras = [e for e in target.extras
                       if self.offline_load(target, e) < self.cfg.offline_extra_limit]
        if not open_extras:
            await self.send_offline_full(chat_id, name, cur)
            return
        idx = {e.name: i for i, e in enumerate(self.cfg.extras)}
        kb = [[InlineKeyboardButton(text=f"{e.name} · {self.load(target, e)}",
                                    callback_data=f"h:{target.id}:{idx[e.name]}")] for e in open_extras]
        kb.append([InlineKeyboardButton(text=m.get("btn_any_extra", "🤷 Всё равно, подбери сам"),
                                        callback_data=f"h:{target.id}:a")])
        lines = [f"• <b>{html.escape(e.name)}</b>" + (f" — {html.escape(e.about)}" if e.about else "")
                 for e in open_extras]
        await self.send(chat_id, self.render("checkin_choose", None, name=name, slot=target.title,
                                             meeting_point=target.meeting_point) + "\n\n" + "\n".join(lines),
                        InlineKeyboardMarkup(inline_keyboard=kb))

    async def checkin_pick(self, chat_id: int, username: Optional[str], full_name: str, slot_id: str,
                           extra: str, now: Optional[datetime] = None) -> str:
        """Кнопка со стенда: h:<slot>:<номер экстра | a>."""
        now = now or utcnow()
        slot = self.cfg.slot_by_id.get(slot_id)
        if not slot or not (slot.start - timedelta(minutes=self.cfg.checkin_early) <= now < self.slot_end(slot)):
            return "Это время уже прошло — отсканируй QR ещё раз"
        ex = None
        cur = self.active_row(chat_id)
        if extra != "a":
            try:
                ex = self.cfg.extras[int(extra)]
            except (ValueError, IndexError):
                return "Вариант не найден"
            if ex not in slot.extras:
                return "Вариант не найден"
            if cur is None and self.offline_load(slot, ex) >= self.cfg.offline_extra_limit:
                return "У этого экстра офлайн-места закончились"
        elif cur is None and self.offline_free_extra(slot) is None:
            return "Офлайн-места на это интро уже разобрали"
        if await self.checkin_place(chat_id, username, full_name, slot, ex) is None:
            return "Офлайн-места на это интро уже разобрали"
        return "Готово"

    async def send_offline_full(self, chat_id: int, name: str, cur: Optional[sqlite3.Row]) -> None:
        markup = self.signup_markup(cur)
        key = "checkin_offline_full" if markup else "signup_no_places"
        await self.send(chat_id, self.render(key, cur, name=name), markup)

    async def checkin_place(self, chat_id: Optional[int], username: Optional[str], full_name: str, slot: Slot,
                            extra: Optional[Extra], source: str = "offline", by: str = "") -> Optional[sqlite3.Row]:
        """Отметить «пришёл» и посадить в slot к extra.
        Есть активная запись — переносим её, источник не меняется и офлайн-лимит не тратится.
        Нет записи — создаём офлайн-запись, но не больше offline_extra_limit таких людей у экстра."""
        uname = (username or "").lower() or None
        now = iso()
        async with self._lock:
            cur = self.active_row(chat_id) if chat_id else None
            was = self.cfg.slot_by_id.get(cur["slot_id"]) if cur and cur["slot_id"] else None
            excl = cur["answer_key"] if cur else ""
            if cur:
                if extra is None or extra not in slot.extras:
                    extra = self.free_extra(slot, exclude_key=excl) or \
                        min(slot.extras, key=lambda e: self.load(slot, e, excl))
                key = cur["answer_key"]
                moved = 1 if cur["slot_id"] and cur["slot_id"] != slot.id else 0
                early_from = was.id if was and was.id != slot.id and slot.start < was.start else None
                self.db.x("UPDATE registrations SET slot_id=?, extra_name=?, extra_username=?, pending=NULL, "
                          "confirmed_at=COALESCE(confirmed_at, ?), declined_at=NULL, reminded_at=COALESCE(reminded_at, ?), "
                          "attended='yes', checked_in_at=?, moves=moves+?, "
                          "from_slot_id=CASE WHEN ? IS NULL THEN from_slot_id ELSE ? END WHERE answer_key=?",
                          slot.id, extra.name, extra.username or None, now, now, now, moved,
                          early_from, early_from, key)
            else:
                if (extra is not None and extra in slot.extras
                        and self.offline_load(slot, extra) >= self.cfg.offline_extra_limit):
                    return None
                if extra is None or extra not in slot.extras:
                    extra = self.offline_free_extra(slot)
                if extra is None:
                    return None
                key = f"{'tg' if chat_id else 'of'}{chat_id or ''}-{int(utcnow().timestamp())}{secrets.token_hex(2)}"
                if uname:
                    self.db.x("UPDATE registrations SET status='replaced' WHERE username=? AND status='active'", uname)
                res = {"slot_id": slot.id, "extra_name": extra.name, "extra_username": extra.username or None,
                       "pending": None, "req_slot_id": None, "req_extra": None, "req_range_id": None}
                self.insert(key, full_name, f"@{uname}" if uname else (f"tg id {chat_id}" if chat_id else ""),
                            uname, "", "", res, chat_id, source, confirmed=True)
                self.db.x("UPDATE registrations SET attended='yes', checked_in_at=?, reminded_at=?, sent_at=? "
                          "WHERE answer_key=?", now, now, now, key)
                u = self.db.one("SELECT about FROM users WHERE chat_id=?", chat_id) if chat_id else None
                if u and u["about"]:
                    self.db.x("UPDATE registrations SET about=? WHERE answer_key=?", u["about"], key)
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        log.info("Отметка %s: %s -> %s / %s (%s)", key, uname or chat_id or full_name, slot.id, extra.name,
                 row["source"])
        if chat_id:
            await self.send(chat_id, self.render("checkin_ok", row))
        if self.cfg.checkin_notify:
            if cur:
                how = f"запись: {self.source_label(row['source'])}"
                if was and was.id != slot.id:
                    old_ex = self.cfg.extra_by_name(cur["extra_name"])
                    left = self.load(was, old_ex) if old_ex else None
                    free = f", место освободилось — сейчас {left}/{self.cfg.group_size}" if left is not None else ", место освободилось"
                    if slot.start < was.start:
                        how += (f", пришёл раньше чем был записан на {html.escape(was.title)}"
                                f" ({html.escape(cur['extra_name'] or '')}){free}")
                    else:
                        how += f", перенос с {html.escape(was.title)}{free}"
            else:
                how = "без записи, " + self.source_label(row["source"])
            if by:
                how += f", отметил(а) {html.escape(by)}"
            await self.notify_admins(f"🙋 Пришёл(-ла): {self.who(row)} → {self.place_text(row)} ({how})")
        return row

    async def checkin_stay(self, chat_id: int) -> str:
        cur = self.active_row(chat_id)
        if cur and cur["slot_id"]:
            await self.send(chat_id, self.render("checkin_later", cur))
            if self.cfg.checkin_notify:
                await self.notify_admins(f"🕐 {self.who(cur)} у стенда, но придёт в своё время → {self.place_text(cur)}")
        return "Готово"

    async def admin_here(self, arg: str, now: Optional[datetime] = None, by: str = "") -> str:
        """/here @ник или /here Имя Фамилия — отметить человека без Telegram-скана."""
        arg = arg.strip()
        if not arg:
            return ("Формат: /here @ник — отметить записанного (или записать офлайн)\n"
                    "/here Имя Фамилия — записать офлайн без Telegram")
        now = now or utcnow()
        uname = arg[1:].strip().lower() if arg.startswith("@") else None
        if uname:
            row = self.db.one("SELECT * FROM registrations WHERE status='active' AND username=? "
                              "ORDER BY received_at DESC LIMIT 1", uname)
            if row and row["slot_id"]:
                self.db.x("UPDATE registrations SET attended='yes', checked_in_at=?, "
                          "confirmed_at=COALESCE(confirmed_at, ?) WHERE answer_key=?", iso(), iso(), row["answer_key"])
                row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", row["answer_key"])
                if self.cfg.checkin_notify:
                    await self.notify_admins(f"🙋 Пришёл(-ла): {self.who(row)} → {self.place_text(row)} "
                                             f"(запись: {self.source_label(row['source'])}, "
                                             f"отметил(а) {html.escape(by or 'организатор')})")
                return f"🙋 Отметил: {self.who(row)} → {self.place_text(row)}"
        slot = self.checkin_slot(now)
        if not slot:
            if self.checkin_window(now):
                return "Офлайн-места на текущее интро уже разобрали. Можно записать на другое время через бота."
            return (f"Сейчас нет слота, куда записать: отметка открыта за {self.cfg.checkin_early} мин до начала "
                    f"и до {self.cfg.noshow_after} мин после")
        row = await self.checkin_place(None, uname, "" if uname else arg, slot, None, source="manual",
                                       by=by or "организатор")
        if row is None:
            return "Офлайн-места на текущее интро уже разобрали."
        return f"🙋 Записал офлайн: {self.who(row)} → {self.place_text(row)}"

    def noshow_markup(self, key: str) -> InlineKeyboardMarkup:
        m = self.cfg.messages
        return InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text=m.get("btn_here", "🙋 Я уже тут"), callback_data="hm")],
            [InlineKeyboardButton(text=m.get("btn_reschedule", "🔁 Другое время"), callback_data=f"r:{key}"),
             InlineKeyboardButton(text=m.get("btn_decline", "❌ Не смогу"), callback_data=f"d:{key}")]])

    async def noshow_tick(self, now: Optional[datetime] = None) -> int:
        """Через noshow_after мин после начала слота: кто не отметился — «не пришёл» + сообщение."""
        now = now or utcnow()
        sent = 0
        missed: dict[str, list[str]] = {}
        for r in self.db.q("SELECT * FROM registrations WHERE status='active' AND slot_id IS NOT NULL "
                           "AND attended IS NULL AND checked_in_at IS NULL ORDER BY extra_name, received_at"):
            if not self.counts_as_participant(r["chat_id"]):
                continue
            slot = self.cfg.slot_by_id.get(r["slot_id"])
            if not slot:
                continue
            due = slot.start.astimezone(timezone.utc) + timedelta(minutes=self.cfg.noshow_after)
            if now < due:
                continue
            self.db.x("UPDATE registrations SET attended='no' WHERE answer_key=? AND attended IS NULL",
                      r["answer_key"])
            missed.setdefault(slot.id, []).append(f"• {self.who(r)} — {html.escape(r['extra_name'] or '?')}"
                                                  + ("" if r["chat_id"] else " (бота не открывал)"))
            # сообщение — только пока слот идёт (если бот был выключен, задним числом не пишем)
            if self.cfg.noshow_message and r["chat_id"] and not r["noshow_sent_at"] and now < self.slot_end(slot):
                sent += await self.send(r["chat_id"], self.render("noshow", r), self.noshow_markup(r["answer_key"]))
                self.db.x("UPDATE registrations SET noshow_sent_at=? WHERE answer_key=?", iso(), r["answer_key"])
                await asyncio.sleep(0.05)
        for sid, lines in missed.items():
            slot = self.cfg.slot_by_id[sid]
            msg = " — им написал «мы тебя не видим»" if self.cfg.noshow_message and now < self.slot_end(slot) else ""
            await self.notify_admins(f"🚫 Не отметились через {self.cfg.noshow_after} мин после начала "
                                     f"<b>{html.escape(slot.title)}</b> ({len(lines)}){msg}:\n" + "\n".join(lines))
        return sent

    @staticmethod
    def source_label(source: Optional[str]) -> str:
        return {"bot": "бот", "form": "форма", "offline": "офлайн (QR)",
                "manual": "офлайн (вручную)"}.get(source or "", source or "")

    # ---------- напоминания ----------
    async def reminder_tick(self, now: Optional[datetime] = None) -> int:
        now = now or utcnow()
        sent = 0
        for r in self.db.q("SELECT * FROM registrations WHERE status='active' AND chat_id IS NOT NULL "
                           "AND slot_id IS NOT NULL AND declined_at IS NULL AND reminded_at IS NULL"):
            if not self.counts_as_participant(r["chat_id"]):
                continue
            slot = self.cfg.slot_by_id.get(r["slot_id"])
            if not slot:
                continue
            start = slot.start.astimezone(timezone.utc)
            if start - timedelta(minutes=self.cfg.remind_before) <= now < start + timedelta(minutes=10):
                if await self.send(r["chat_id"], self.render("reminder", r)):
                    sent += 1
                self.db.x("UPDATE registrations SET reminded_at=? WHERE answer_key=?", iso(), r["answer_key"])
        return sent

    # ---------- опрос после интро ----------
    def slot_end(self, slot: Slot) -> datetime:
        return slot.start + timedelta(minutes=self.cfg.slot_minutes)

    # Опрос — цепочка вопросов из config.survey. Текущий вопрос — registrations.fb_step,
    # ответы — в survey_answers. Кнопки: sv:<key>:<номер вопроса>:<значение | t<вариант> | done | skip>.
    def survey_answers(self, key: str) -> dict[str, str]:
        return {r["qid"]: r["value"] for r in
                self.db.q("SELECT qid, value FROM survey_answers WHERE answer_key=?", key)}

    def save_answer(self, key: str, qid: str, value: str) -> None:
        self.db.x("INSERT INTO survey_answers(answer_key, qid, value, at) VALUES(?,?,?,?) "
                  "ON CONFLICT(answer_key, qid) DO UPDATE SET value=excluded.value, at=excluded.at",
                  key, qid, value, iso())

    @staticmethod
    def picked(value: Optional[str]) -> list[int]:
        return [int(x) for x in (value or "").split(",") if x.strip().isdigit()]

    def answer_label(self, q: dict, value: Optional[str], full: bool = False) -> str:
        """Ответ человеческим текстом (для лога, /export)."""
        if value is None or value == "":
            return ""
        if q["type"] in ("single", "multi"):
            idx = 0 if full else 1
            return " | ".join(q["options"][j - 1][idx] for j in self.picked(value) if 0 < j <= len(q["options"]))
        return value

    def survey_markup(self, key: str, qi: int, chosen: Optional[list[int]] = None) -> InlineKeyboardMarkup:
        q, m = self.cfg.survey[qi], self.cfg.messages

        def cb(v: Any) -> str:
            return f"sv:{key}:{qi}:{v}"
        if q["type"] == "scale":
            kb = [[InlineKeyboardButton(text=str(i), callback_data=cb(i)) for i in range(1, 6)]]
        elif q["type"] == "single":
            kb = [[InlineKeyboardButton(text=f"{j}. {b}", callback_data=cb(j))]
                  for j, (_, b) in enumerate(q["options"], 1)]
        elif q["type"] == "multi":
            chosen = chosen or []
            kb = [[InlineKeyboardButton(text=("✅ " if j in chosen else "▫️ ") + f"{j}. {b}", callback_data=cb(f"t{j}"))]
                  for j, (_, b) in enumerate(q["options"], 1)]
            kb.append([InlineKeyboardButton(text=m.get("btn_done", "Готово ➡️"), callback_data=cb("done"))])
        else:
            kb = [[InlineKeyboardButton(text=m.get("btn_skip", "Пропустить"), callback_data=cb("skip"))]]
        return InlineKeyboardMarkup(inline_keyboard=kb)

    def survey_question(self, row: sqlite3.Row, qi: int) -> str:
        q = self.cfg.survey[qi]
        text = f"<i>Вопрос {qi + 1} из {len(self.cfg.survey)}</i>\n\n" + self.render("", row, _tpl=q["text"])
        if q["type"] in ("single", "multi"):
            text += "\n\n" + "\n".join(f"{j}. {html.escape(t)}" for j, (t, _) in enumerate(q["options"], 1))
        return text

    async def ask_question(self, row: sqlite3.Row, qi: int) -> bool:
        key, q = row["answer_key"], self.cfg.survey[qi]
        self.db.x("UPDATE registrations SET fb_step=? WHERE answer_key=?", qi, key)
        self.db.x("INSERT OR IGNORE INTO users(chat_id, started_at) VALUES(?,?)", row["chat_id"], iso())
        self.db.x("UPDATE users SET awaiting_feedback=? WHERE chat_id=?",
                  key if q["type"] == "text" else None, row["chat_id"])
        chosen = self.picked(self.survey_answers(key).get(q["id"])) if q["type"] == "multi" else None
        return await self.send(row["chat_id"], self.survey_question(row, qi), self.survey_markup(key, qi, chosen))

    async def send_feedback(self, row: sqlite3.Row) -> bool:
        self.db.x("UPDATE registrations SET feedback_sent_at=? WHERE answer_key=?", iso(), row["answer_key"])
        if not self.cfg.survey:
            return False
        return await self.ask_question(row, 0)

    async def feedback_tick(self, now: Optional[datetime] = None) -> int:
        """Опрос — только тем, кто отметился «пришёл»."""
        if not self.cfg.feedback_on or not self.cfg.survey:
            return 0
        now = now or utcnow()
        sent = 0
        for r in self.db.q("SELECT * FROM registrations WHERE status='active' AND chat_id IS NOT NULL "
                           "AND slot_id IS NOT NULL AND feedback_sent_at IS NULL AND attended='yes'"):
            if not self.counts_as_participant(r["chat_id"]):
                continue
            slot = self.cfg.slot_by_id.get(r["slot_id"])
            if not slot:
                continue
            due = self.slot_end(slot).astimezone(timezone.utc) + timedelta(minutes=self.cfg.feedback_after)
            if due <= now < due + timedelta(hours=self.cfg.feedback_window_h):
                sent += await self.send_feedback(r)
                await asyncio.sleep(0.05)
        return sent

    async def survey_cb(self, chat_id: int, key: str, qi: int, val: str) -> tuple[str, Any]:
        """Кнопка опроса. Возвращает (подсказка, действие): ("", markup) — обновить кнопки (multi),
        ("", "текст") — выбор принят, убрать кнопки и показать выбранное, (подсказка, None) — просто убрать кнопки."""
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        if not row or row["chat_id"] != chat_id or not 0 <= qi < len(self.cfg.survey):
            return "Опрос не найден", None
        if row["fb_step"] != qi:
            return "На этот вопрос ты уже ответил(а) 👍", None
        q = self.cfg.survey[qi]
        n = len(q["options"])
        if q["type"] == "multi" and val.startswith("t"):
            j = int(val[1:]) if val[1:].isdigit() else 0
            if not 0 < j <= n:
                return "Вариант не найден", None
            cur = self.picked(self.survey_answers(key).get(q["id"]))
            cur = [x for x in cur if x != j] if j in cur else sorted(cur + [j])
            self.save_answer(key, q["id"], ",".join(map(str, cur)))
            return "", self.survey_markup(key, qi, cur)
        if val == "skip":
            chosen = self.cfg.messages.get("btn_skip", "Пропустить")
        elif val == "done" and q["type"] == "multi":
            value = self.survey_answers(key).get(q["id"]) or ""
            chosen = self.answer_label(q, value) or "ничего не выбрано"
            self.save_answer(key, q["id"], value)
        elif q["type"] == "scale" and val.isdigit() and 1 <= int(val) <= 5:
            self.save_answer(key, q["id"], val)
            chosen = f"{val} из 5"
            if q is next(x for x in self.cfg.survey if x["type"] == "scale"):  # первая шкала — «оценка» в /stats
                self.db.x("UPDATE registrations SET feedback_score=? WHERE answer_key=?", int(val), key)
        elif q["type"] == "single" and val.isdigit() and 1 <= int(val) <= n:
            self.save_answer(key, q["id"], val)
            chosen = q["options"][int(val) - 1][1]
        else:
            return "Вариант не найден", None
        self.db.x("UPDATE registrations SET feedback_at=? WHERE answer_key=?", iso(), key)
        await self.survey_next(key, qi)
        return "", chosen

    async def handle_feedback_text(self, chat_id: int, key: str, text: str) -> None:
        """Текстовый ответ на открытый вопрос опроса."""
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        qi = row["fb_step"] if row else None
        if not row or qi is None or not 0 <= qi < len(self.cfg.survey) or self.cfg.survey[qi]["type"] != "text":
            self.db.x("UPDATE users SET awaiting_feedback=NULL WHERE chat_id=?", chat_id)
            return
        q = self.cfg.survey[qi]
        self.save_answer(key, q["id"], text.strip()[:2000])
        if q["id"] == self.cfg.survey[-1]["id"] or not row["feedback_text"]:
            self.db.x("UPDATE registrations SET feedback_text=? WHERE answer_key=?", text.strip()[:2000], key)
        self.db.x("UPDATE registrations SET feedback_at=? WHERE answer_key=?", iso(), key)
        await self.survey_next(key, qi)

    async def survey_next(self, key: str, qi: int) -> None:
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        if qi + 1 < len(self.cfg.survey):
            await self.ask_question(row, qi + 1)
            return
        self.db.x("UPDATE registrations SET fb_step=-1 WHERE answer_key=?", key)
        self.db.x("UPDATE users SET awaiting_feedback=NULL WHERE chat_id=?", row["chat_id"])
        await self.send(row["chat_id"], self.render("feedback_thanks", row))
        if row["status"] == "test":  # /testsurvey: сводку видит только тот, кто проверял
            await self.send(row["chat_id"], "🧪 <b>Тест опроса</b> — так организаторы увидят ответы:\n\n"
                            + self.survey_summary(row))
        else:
            await self.notify_admins(self.survey_summary(row))

    def survey_summary(self, row: sqlite3.Row) -> str:
        """Ответы одного человека — в лог организаторам."""
        ans = self.survey_answers(row["answer_key"])
        slot = self.cfg.slot_by_id.get(row["slot_id"])
        low = any(q["type"] == "scale" and ans.get(q["id"], "9").isdigit() and int(ans.get(q["id"], "9")) <= 3
                  for q in self.cfg.survey)
        L = [("⚠️ " if low else "") + f"📝 <b>Опрос</b>: {self.who(row)} — экстра "
             f"{html.escape(row['extra_name'] or '?')}, {html.escape(slot.title if slot else '?')}"]
        for q in self.cfg.survey:
            v = self.answer_label(q, ans.get(q["id"]))
            if q["type"] == "scale" and v:
                v = f"{v}/5"
            L.append(f"<b>{html.escape(q['short'])}</b>: {html.escape(v) if v else '—'}")
        return "\n".join(L)

    async def test_feedback(self, chat_id: int) -> str:
        """/testsurvey: прислать опрос себе без записи на слот. Создаётся скрытая запись status='test'
        (не занимает место, не видна в /stats, /feedback, /export); сводку ответов получает только проверяющий."""
        if not self.cfg.survey:
            return "В config.yaml нет вопросов (блок survey)"
        key = f"test{chat_id}"
        user = self.db.one("SELECT first_name FROM users WHERE chat_id=?", chat_id)
        slot = self.cfg.slots[0]
        self.db.x("DELETE FROM survey_answers WHERE answer_key=?", key)
        self.db.x("DELETE FROM registrations WHERE answer_key=?", key)
        self.db.x("INSERT INTO registrations(answer_key, received_at, name, chat_id, status, source, slot_id, "
                  "extra_name) VALUES(?,?,?,?,'test','test',?,?)",
                  key, iso(), (user["first_name"] if user else "") or "Тест", chat_id, slot.id, slot.extras[0].name)
        row = self.db.one("SELECT * FROM registrations WHERE answer_key=?", key)
        await self.send_feedback(row)
        return ""

    def feedback_text(self) -> str:
        rows = self.db.q("SELECT * FROM registrations WHERE status='active' AND feedback_sent_at IS NOT NULL")
        rows = [r for r in rows if self.counts_as_participant(r["chat_id"])]
        if not rows:
            return ("Опрос ещё никому не уходил: он приходит тем, кто отметился на стенде, через "
                    f"{self.cfg.feedback_after} мин после конца слота. Проверить на себе — /testsurvey")
        keys = [r["answer_key"] for r in rows]
        answers = {k: self.survey_answers(k) for k in keys}
        started = sum(1 for k in keys if answers[k])
        done = sum(1 for r in rows if r["fb_step"] == -1)
        L = ["📝 <b>Опрос после интро</b>", "",
             f"Отправлено: {len(rows)} · начали: {started} ({self.pct(started, len(rows))}) · "
             f"прошли до конца: {done} ({self.pct(done, len(rows))})"]
        for qi, q in enumerate(self.cfg.survey, 1):
            vals = [answers[k][q["id"]] for k in keys if answers[k].get(q["id"])]
            L += ["", f"<b>{qi}. {html.escape(q['short'])}</b> (ответов: {len(vals)})"]
            if not vals:
                continue
            if q["type"] == "scale":
                nums = [int(v) for v in vals if v.isdigit()]
                L.append(f"   средняя <b>{sum(nums) / len(nums):.1f}</b> · " +
                         " · ".join(f"{i}: {nums.count(i)}" for i in range(5, 0, -1)))
            elif q["type"] in ("single", "multi"):
                cnt = [0] * len(q["options"])
                for v in vals:
                    for j in self.picked(v):
                        if 0 < j <= len(cnt):
                            cnt[j - 1] += 1
                for j in sorted(range(len(cnt)), key=lambda j: -cnt[j]):
                    if cnt[j]:
                        L.append(f"   {cnt[j]} ({self.pct(cnt[j], len(vals))}) — {html.escape(q['options'][j][1])}")
            else:
                for v in vals[-5:]:
                    L.append(f"   • {html.escape(v[:150] + ('…' if len(v) > 150 else ''))}")
                if len(vals) > 5:
                    L.append("   …остальные — в /export")
        first = next((q for q in self.cfg.survey if q["type"] == "scale"), None)
        if first:
            L += ["", f"<b>По экстра</b> ({html.escape(first['short'])}: средняя · ответов)"]
            for e in self.cfg.extras:
                es = [int(answers[r["answer_key"]][first["id"]]) for r in rows
                      if r["extra_name"] == e.name and answers[r["answer_key"]].get(first["id"], "").isdigit()]
                if es:
                    L.append(f"   {html.escape(e.name)}: {sum(es) / len(es):.1f} · {len(es)}")
        out, size = [], 0
        for line in L:  # лимит Telegram — 4096 символов; режем по строкам, чтобы не сломать HTML
            if size + len(line) > 3900:
                out.append("…(не влезло, полностью — в /export)")
                break
            out.append(line)
            size += len(line) + 1
        return "\n".join(out)

    def announce_pending(self) -> list[sqlite3.Row]:
        """Открыли бота, не блокировали, не админы, это сообщение ещё не получали."""
        aid = self.cfg.announce_id
        admins = self.cfg.admin_ids
        sql = ("SELECT * FROM users u WHERE u.blocked_at IS NULL "
               "AND NOT EXISTS (SELECT 1 FROM announcements a WHERE a.id=? AND a.chat_id=u.chat_id) ")
        args: list[Any] = [aid]
        if admins:
            sql += f"AND u.chat_id NOT IN ({','.join('?' * len(admins))}) "
            args.extend(admins)
        sql += "ORDER BY u.started_at"
        return self.db.q(sql, *args)

    async def announce_tick(self, now: Optional[datetime] = None) -> int:
        """Один раз каждому, кто открыл бота. Успешная отправка записывается и больше не повторяется."""
        cfg = self.cfg
        if not cfg.announce_id or not cfg.announce_at or not cfg.announce_until:
            return 0
        now = now or utcnow()
        start = cfg.announce_at.astimezone(timezone.utc)
        end = cfg.announce_until.astimezone(timezone.utc)
        if not (start <= now < end):
            return 0
        sent = 0
        for u in self.announce_pending():
            if cfg.announce_text:
                text, markup = cfg.announce_text, None
            else:
                row = self.active_row(u["chat_id"])
                booked = bool(row and row["slot_id"] and cfg.slot_by_id.get(row["slot_id"]))
                if booked:
                    text = self.render("", row, _tpl=cfg.announce_booked)
                    markup = self.signup_markup(row)
                else:
                    raw_name = (u["first_name"] or "").strip()
                    name = raw_name.split()[0] if raw_name else "друг"
                    text = self.render("", None, _tpl=cfg.announce_opened, name=name)
                    markup = self.signup_markup(None)
            if await self.send(u["chat_id"], text, markup, preview=bool(cfg.announce_text)):
                # только после того, как Telegram принял сообщение
                self.db.x("INSERT OR IGNORE INTO announcements(id, chat_id, sent_at) VALUES(?,?,?)",
                          cfg.announce_id, u["chat_id"], iso())
                sent += 1
            await asyncio.sleep(0.05)
        if sent:
            log.info("Рассылка %s: отправлено %s", cfg.announce_id, sent)
        await self.announce_summary(now, end)
        return sent

    async def announce_summary(self, now: datetime, end: datetime) -> None:
        """Один итог админам: когда некому больше писать или окно сейчас закроется."""
        aid = self.cfg.announce_id
        if self.db.one("SELECT 1 FROM announcements WHERE id=? AND chat_id=0", aid):
            return
        left = len(self.announce_pending())
        last = now + timedelta(seconds=45) >= end
        if left and not last:
            return
        n = self.db.one("SELECT COUNT(*) c FROM announcements WHERE id=? AND chat_id<>0", aid)["c"]
        self.db.x("INSERT OR IGNORE INTO announcements(id, chat_id, sent_at) VALUES(?,?,?)", aid, 0, iso())
        await self.notify_admins(
            "📣 <b>Рассылка закончилась.</b>\n"
            f"Отправлено: {n}\n"
            f"Не дошло: {left}\n"
            "Каждому, кому сообщение ушло, повторно его не пишу.")
        log.info("Рассылка %s: итог админам, отправлено %s, не дошло %s", aid, n, left)

    def slot_notice_text(self, slot: Slot, now: datetime) -> str:
        start = slot.start.astimezone(timezone.utc)
        mins = max(0, int((start - now).total_seconds() // 60))
        head = (f"Через час интро {html.escape(slot.title)}." if mins >= 50
                else f"Интро {html.escape(slot.title)}, до начала {mins} мин.")
        counts = [(e, self.load(slot, e)) for e in slot.extras]
        total = sum(n for _, n in counts)
        cap = self.cfg.group_size * len(slot.extras)
        lines = [head, f"Записано {total} из {cap}."]
        lines += [f"{html.escape(e.name)} — {n} из {self.cfg.group_size}" for e, n in counts]
        return "\n".join(lines)

    async def slot_notice_tick(self, now: Optional[datetime] = None) -> int:
        """За час до слота — один раз в чат команды, сколько людей записано. Больше ничего туда не шлём."""
        chat = self.cfg.team_chat_id
        if not chat:
            return 0
        now = now or utcnow()
        before = timedelta(minutes=self.cfg.team_notice_before)
        sent = 0
        for slot in self.cfg.slots:
            start = slot.start.astimezone(timezone.utc)
            if not (start - before <= now < start):
                continue
            if self.db.one("SELECT 1 FROM slot_notices WHERE slot_id=?", slot.id):
                continue
            if await self.send(chat, self.slot_notice_text(slot, now)):
                self.db.x("INSERT OR IGNORE INTO slot_notices(slot_id, sent_at) VALUES(?,?)", slot.id, iso())
                sent += 1
                log.info("Чат команды: слот %s отправлен", slot.id)
        return sent

    async def reminder_loop(self) -> None:
        while True:
            try:
                await self.reminder_tick()
                await self.noshow_tick()
                await self.feedback_tick()
                await self.announce_tick()
                await self.slot_notice_tick()
            except Exception:
                log.exception("Ошибка в цикле напоминаний")
            await asyncio.sleep(30)

    # ---------- админка ----------
    # ---- выборки для статистики
    def idle_users(self) -> list[sqlite3.Row]:
        """Открыли бота, но не записались. Админы сюда не входят."""
        clause, args = self.participant_filter("u.chat_id")
        return self.db.q(
            "SELECT * FROM users u WHERE u.blocked_at IS NULL AND " + clause + " "
            "AND NOT EXISTS (SELECT 1 FROM registrations r WHERE r.chat_id=u.chat_id AND r.status<>'test') "
            "AND NOT EXISTS (SELECT 1 FROM registrations r WHERE r.username IS NOT NULL "
            "  AND r.username IN (u.username, u.claimed_username)) "
            "ORDER BY u.started_at", *args)

    def unconfirmed_rows(self) -> list[sqlite3.Row]:
        """Получили слот в боте, но не нажали ни «Подтверждаю», ни «Не смогу»."""
        return [r for r in self.db.q(
            "SELECT * FROM registrations WHERE status='active' AND slot_id IS NOT NULL "
            "AND chat_id IS NOT NULL AND sent_at IS NOT NULL AND confirmed_at IS NULL "
            "ORDER BY received_at") if self.counts_as_participant(r["chat_id"])]

    @staticmethod
    def pct(a: int, b: int) -> str:
        return f"{round(100 * a / b)}%" if b else "—"

    def local(self, ts: Optional[str]) -> str:
        if not ts:
            return ""
        return datetime.fromisoformat(ts).astimezone(self.cfg.tz).strftime("%d.%m %H:%M")

    def stats_text(self) -> str:
        db, pct = self.db, self.pct
        keep = lambda rows: [r for r in rows if self.counts_as_participant(r["chat_id"])]
        act = keep(db.q("SELECT * FROM registrations WHERE status='active'"))
        dec = keep(db.q("SELECT * FROM registrations WHERE status='declined'"))
        # люди, которые отказались и не записались заново
        active_people = {r["chat_id"] for r in act if r["chat_id"]} | {r["username"] for r in act if r["username"]}
        gone = [r for r in dec if r["chat_id"] not in active_people and r["username"] not in active_people]
        seated = [r for r in act if r["slot_id"]]
        conf = [r for r in seated if r["confirmed_at"]]
        unconf = [r for r in seated if r["chat_id"] and not r["confirmed_at"]]
        no_bot = [r for r in act if not r["chat_id"]]
        full = [r for r in act if not r["slot_id"] and r["pending"]]
        unknown = [r for r in act if not r["slot_id"] and not r["pending"]]
        idle = self.idle_users()
        users = [u for u in db.q("SELECT * FROM users") if self.counts_as_participant(u["chat_id"])]
        blocked = sum(1 for u in users if u["blocked_at"])
        now = datetime.now(self.cfg.tz).strftime("%H:%M")

        L = [f"📊 <b>Интро — сводка</b> (на {now})", "",
             f"<b>Записаны: {len(seated)}</b>",
             f"   ✅ подтвердили: {len(conf)}",
             f"   ⏳ не нажали «Подтверждаю»: {len(unconf)}"]
        if any(r["slot_id"] for r in no_bot):
            L.append(f"   📭 записаны, но бота не открыли: {sum(1 for r in no_bot if r['slot_id'])} → /pending")
        with_about = sum(1 for r in seated if r["about"])
        L.append(f"   💬 рассказали о себе: {with_about} ({pct(with_about, len(seated))})")
        if full:
            L.append(f"   🕐 мест не хватило, выбирают другое время: {len(full)}")
        if unknown:
            L.append(f"   ⚠️ не понял, куда записать: {len(unknown)} (см. /export)")
        back = len(dec) - len(gone)
        L += [f"❌ <b>Отказались: {len(dec)}</b>" + (f" (из них {back} потом записались заново)" if back else ""),
              f"😶 <b>Открыли бота и ничего не сделали: {len(idle)}</b>" + (" → /nudge" if idle or unconf else "")]

        # воронка
        self_came = users
        bot_signed = {r["chat_id"] for r in keep(db.q("SELECT chat_id FROM registrations WHERE source='bot'"))
                      if r["chat_id"]}
        move_rows = keep(db.q("SELECT chat_id, moves FROM registrations WHERE status<>'replaced'"))
        moves = {"c": sum(r["moves"] or 0 for r in move_rows),
                 "p": sum(1 for r in move_rows if (r["moves"] or 0) > 0)}
        reminded = sum(1 for r in keep(db.q("SELECT chat_id FROM registrations WHERE reminded_at IS NOT NULL")))
        fb_rows = keep(db.q("SELECT chat_id, feedback_sent_at, feedback_score, fb_step "
                            "FROM registrations WHERE status='active'"))
        scored = [r["feedback_score"] for r in fb_rows if r["feedback_score"] is not None]
        fb = {"sent": sum(1 for r in fb_rows if r["feedback_sent_at"]),
              "scored": len(scored),
              "avg": (sum(scored) / len(scored)) if scored else None,
              "done": sum(1 for r in fb_rows if r["fb_step"] == -1)}
        L += ["", "<b>Воронка</b>",
              f"   нажали Start {len(self_came)} → записались {len(bot_signed)} "
              f"({pct(len(bot_signed), len(self_came))})"]
        payloads: dict[str, int] = {}
        for u in self_came:
            k = u["start_payload"] or "без метки"
            payloads[k] = payloads.get(k, 0) + 1
        if len(payloads) > 1:
            L.append("   по меткам ссылок: " + ", ".join(f"{html.escape(k)} {v}" for k, v in payloads.items()))
        L += ["<b>Поведение</b>",
              f"   переносов: {moves['c']} (у {moves['p']} чел.) · отказов: "
              f"{len(dec)} ({pct(len(dec), len(seated) + len(dec))})",
              f"   напоминаний отправлено: {reminded} · заблокировали бота: {blocked}"]
        if fb["sent"]:
            L.append(f"<b>Опрос</b>: отправлен {fb['sent']} · оценили {fb['scored']}"
                     + (f" (средняя {fb['avg']:.1f})" if fb["scored"] else "")
                     + f" · прошли до конца {fb['done'] or 0} → /feedback")

        L += self.attendance_lines()
        L += ["", "<b>Заполненность</b> (занято / мест)"]
        for rg in self.cfg.ranges:
            seats = sum(len(sl.extras) for sl in rg.slots)
            cap = self.cfg.group_size * seats
            taken = sum(self.load(sl, e) for sl in rg.slots for e in sl.extras)
            over = sum(self.offline_load(sl, e) for sl in rg.slots for e in sl.extras)
            L.append(f"   {html.escape(rg.title)}: {taken}/{cap} ({pct(taken, cap)})"
                     f"{self.overbook_suffix(over, self.cfg.offline_extra_limit * seats)}")
        L += ["", "По экстра и времени → /extras · кто где → /slot &lt;id&gt; · таблица → /export"]
        return "\n".join(L)

    def attendance_lines(self) -> list[str]:
        act = [r for r in self.db.q("SELECT * FROM registrations WHERE status='active' AND slot_id IS NOT NULL")
               if self.counts_as_participant(r["chat_id"])]
        came = [r for r in act if r["attended"] == "yes"]
        if not came and not any(r["attended"] == "no" for r in act):
            return ["", f"<b>Явка</b>: отметок пока нет (QR → t.me/…?start={html.escape(self.cfg.checkin_payload)}, "
                        "вручную — /here)"]
        pre = [r for r in act if r["source"] in ("bot", "form")]
        pre_came = sum(1 for r in pre if r["attended"] == "yes")
        pre_no = sum(1 for r in pre if r["attended"] == "no")
        pre_wait = len(pre) - pre_came - pre_no
        off = [r for r in came if r["source"] in ("offline", "manual")]
        manual = sum(1 for r in off if r["source"] == "manual")
        scanned_only = sum(1 for u in self.db.q(
            "SELECT u.chat_id FROM users u WHERE u.checked_in_at IS NOT NULL AND NOT EXISTS "
            "(SELECT 1 FROM registrations r WHERE r.chat_id=u.chat_id AND r.status='active' AND r.slot_id IS NOT NULL)")
            if not self.is_admin(u["chat_id"]))  # админы, проверявшие QR, не считаются
        L = ["", f"<b>Явка</b>: пришли {len(came)}",
             f"   записались через бота: {len(pre)} → пришли {pre_came} ({self.pct(pre_came, pre_came + pre_no)}), "
             f"не пришли {pre_no}" + (f", слот ещё впереди {pre_wait}" if pre_wait else ""),
             f"   пришли без записи (офлайн): {len(off)}" + (f", из них отмечены вручную {manual}" if manual else "")]
        if scanned_only:
            L.append(f"   отсканировали QR, но никуда не записаны: {scanned_only}")
        return L

    def extras_text(self) -> str:
        L = ["👥 <b>Записи по экстра</b>",
             "✅ подтвердили · ⏳ не подтвердили · 📭 не открыли бота · ❌ отказались · 🙋 пришли", ""]
        for e in self.cfg.extras:
            slots = [s for s in self.cfg.slots if e in s.extras]
            if not slots:
                continue
            total = 0
            block = []
            for s in slots:
                rows = [r for r in self.db.q("SELECT * FROM registrations WHERE status IN ('active','declined') "
                                             "AND slot_id=? AND extra_name=?", s.id, e.name)
                        if self.counts_as_participant(r["chat_id"])]
                act = [r for r in rows if r["status"] == "active"]
                c = sum(1 for r in act if r["confirmed_at"])
                nb = sum(1 for r in act if not r["chat_id"])
                u = len(act) - c - nb
                d = len(rows) - len(act)
                total += len(act)
                here = sum(1 for r in act if r["attended"] == "yes")
                parts = [f"{i}{n}" for i, n in (("✅", c), ("⏳", u), ("📭", nb), ("❌", d), ("🙋", here)) if n]
                over = self.offline_load(s, e)
                tail = self.overbook_suffix(over, self.cfg.offline_extra_limit)
                marks = " ".join(parts)
                block.append(f"   {html.escape(s.title)}: <b>{len(act)}/{self.cfg.group_size}</b>"
                             + tail + (f" {marks}" if marks else ""))
            L.append(f"<b>{html.escape(e.name)}</b> — {total}")
            L += block
        return "\n".join(L)

    # ---- напоминания тем, кто «завис»
    def nudge_text(self) -> tuple[str, Optional[InlineKeyboardMarkup]]:
        idle, unconf = self.nudge_targets("idle"), self.nudge_targets("unconf")
        L = ["🔔 <b>Кому можно напомнить</b>", "",
             f"😶 Открыли бота, но не записались: {len(idle)}"]
        L += [f"   • {self._who(u['username'], u['first_name'], u['chat_id'])}" for u in idle[:15]]
        L += [f"⏳ Получили слот, но не подтвердили: {len(unconf)}"]
        L += [f"   • {self.who(r)} — {html.escape(self.cfg.slot_by_id[r['slot_id']].title)}" for r in unconf[:15]]
        L += ["", "Тем, кому уже напоминали за последние 3 часа, повторно не пишу."]
        kb = []
        if idle:
            kb.append([InlineKeyboardButton(text=f"Напомнить записаться ({len(idle)})", callback_data="n:idle")])
        if unconf:
            kb.append([InlineKeyboardButton(text=f"Напомнить подтвердить ({len(unconf)})", callback_data="n:unconf")])
        return "\n".join(L), (InlineKeyboardMarkup(inline_keyboard=kb) if kb else None)

    def nudge_targets(self, kind: str) -> list[sqlite3.Row]:
        cutoff = iso(utcnow() - timedelta(hours=3))
        rows = self.idle_users() if kind == "idle" else self.unconfirmed_rows()
        rows = [r for r in rows if not r["nudged_at"] or r["nudged_at"] < cutoff]
        if kind == "idle":
            rows = [r for r in rows if not self.is_admin(r["chat_id"])]
        return rows

    async def nudge(self, kind: str) -> int:
        n = 0
        for r in self.nudge_targets(kind):
            if kind == "idle":
                markup = self.signup_markup()
                if not markup:
                    break
                ok = await self.send(r["chat_id"], self.render("nudge_idle", None, name=r["first_name"] or "друг"),
                                     markup)
                self.db.x("UPDATE users SET nudged_at=? WHERE chat_id=?", iso(), r["chat_id"])
            else:
                ok = await self.send(r["chat_id"], self.render("nudge_unconfirmed", r), self.buttons(r["answer_key"]))
                self.db.x("UPDATE registrations SET nudged_at=? WHERE answer_key=?", iso(), r["answer_key"])
            n += ok
            await asyncio.sleep(0.05)
        return n

    def pending_text(self) -> str:
        rows = self.db.q("SELECT * FROM registrations WHERE status='active' AND chat_id IS NULL "
                         "ORDER BY received_at")
        if not rows:
            return "Все записавшиеся уже открыли бота 🎉"
        out = ["<b>Не открыли бота</b> (им можно написать вручную):"]
        for r in rows:
            slot = self.cfg.slot_by_id.get(r["slot_id"])
            who = f"@{r['username']}" if r["username"] else f"{r['name'] or '?'} — «{r['tg_raw'] or ''}»"
            out.append(f"• {html.escape(who)} — {html.escape(slot.title if slot else (r['slot_raw'] or '?'))}")
        return "\n".join(out)

    def slot_text(self, slot_id: str) -> str:
        s = self.cfg.slot_by_id.get(slot_id)
        if not s:
            return "Нет такого слота. Список id: " + ", ".join(f"<code>{x.id}</code>" for x in self.cfg.slots)
        out = [f"<b>{html.escape(s.title)}</b>"]
        for e in s.extras:
            over = self.offline_load(s, e)
            head = f"\n<b>{html.escape(e.name)}</b>"
            if e.mention:
                head += f" {html.escape(e.mention)}"
            if over:
                head += f" {self.load(s, e)}/{self.cfg.group_size}{self.overbook_suffix(over, self.cfg.offline_extra_limit)}"
            out.append(head)
            rows = [r for r in self.db.q("SELECT * FROM registrations WHERE status IN ('active','declined') AND slot_id=? "
                                         "AND extra_name=? ORDER BY received_at", s.id, e.name)
                    if self.counts_as_participant(r["chat_id"])]
            for r in rows:
                icon = "❌" if r["declined_at"] else "🙋" if r["attended"] == "yes" else "🚫" \
                    if r["attended"] == "no" else "✅" if r["confirmed_at"] else "📨" if r["sent_at"] else "⏳"
                who = f"@{r['username']}" if r["username"] else (r["tg_raw"] or "?")
                mark = " · офлайн" if r["source"] in ("offline", "manual") else ""
                out.append(f"  {icon} {html.escape(r['name'] or '')} {html.escape(who)}{mark}")
                prev = self.cfg.slot_by_id.get(r["from_slot_id"]) if r["from_slot_id"] else None
                if prev:
                    out.append(f"      раньше был(а) на {html.escape(prev.title)}, то место освободилось")
                if r["about"]:
                    a = r["about"]
                    out.append(f"      <i>{html.escape(a[:150] + ('…' if len(a) > 150 else ''))}</i>")
            if not rows:
                out.append("  — пока никого")
        left = [r for r in self.db.q("SELECT * FROM registrations WHERE status='active' AND from_slot_id=? "
                                     "AND slot_id<>? ORDER BY checked_in_at", s.id, s.id)
                if self.counts_as_participant(r["chat_id"])]
        if left:
            out.append("\nУшли раньше, место освободилось:")
            for r in left:
                now_slot = self.cfg.slot_by_id.get(r["slot_id"])
                who = f"@{r['username']}" if r["username"] else (r["tg_raw"] or "?")
                out.append(f"  • {html.escape(r['name'] or '')} {html.escape(who)} — сейчас "
                           f"{html.escape(now_slot.title if now_slot else '?')}, {html.escape(r['extra_name'] or '?')}")
        out.append("\n🙋 пришёл · 🚫 не пришёл · ✅ подтвердил · ❌ отказался · 📨 получил сообщение · ⏳ не открыл бота")
        return "\n".join(out)

    async def say(self, target: str, text: str) -> int:
        if target == "all":
            rows = self.db.q("SELECT * FROM registrations WHERE status='active' AND chat_id IS NOT NULL "
                             "AND declined_at IS NULL")
        else:
            rows = self.db.q("SELECT * FROM registrations WHERE status='active' AND chat_id IS NOT NULL "
                             "AND declined_at IS NULL AND slot_id=?", target)
        n = 0
        for r in rows:
            if await self.send(r["chat_id"], html.escape(text)):
                n += 1
            await asyncio.sleep(0.05)
        return n

    def status_label(self, r: sqlite3.Row) -> str:
        if r["status"] == "replaced":
            return "заменена новой заявкой"
        if r["status"] == "declined":
            return "отказался"
        if not r["slot_id"]:
            return "мест не хватило, выбирает время" if r["pending"] else "не распознано"
        if not r["chat_id"]:
            return "не открыл бота"
        return "подтвердил" if r["confirmed_at"] else "не подтвердил"

    def export_csv(self, include_replaced: bool = False) -> bytes:
        """Таблица для людей: ; как разделитель (Excel на русском открывает сразу), время — местное."""
        buf = io.StringIO()
        w = csv.writer(buf, delimiter=";")
        w.writerow(["Имя", "Telegram", "О себе", "Статус", "Источник", "Время", "Экстра", "Хотел(а): время", "Хотел(а): экстра",
                    "Заявка", "Подтвердил", "Отказался", "Переносов", "Напоминание", "Открыл бота",
                    "Пришёл", "Отметился", "Опрос"] + [q["short"] for q in self.cfg.survey] + ["id записи", "chat_id"])
        where = "WHERE status<>'test'" if include_replaced else "WHERE status NOT IN ('replaced', 'test')"
        for r in self.db.q(f"SELECT * FROM registrations {where} ORDER BY received_at"):
            if not self.counts_as_participant(r["chat_id"]):
                continue
            slot = self.cfg.slot_by_id.get(r["slot_id"]) if r["slot_id"] else None
            rng = self.cfg.range_by_id.get(r["req_range_id"]) if r["req_range_id"] else None
            rs = self.cfg.slot_by_id.get(r["req_slot_id"]) if r["req_slot_id"] else None
            ans = self.survey_answers(r["answer_key"])
            w.writerow([r["name"] or "", f"@{r['username']}" if r["username"] else (r["tg_raw"] or ""),
                        r["about"] or "", self.status_label(r), self.source_label(r["source"]),
                        slot.title if slot else "", r["extra_name"] or "",
                        rng.title if rng else rs.title if rs else "", r["req_extra"] or "",
                        self.local(r["received_at"]), self.local(r["confirmed_at"]), self.local(r["declined_at"]),
                        r["moves"] or 0, self.local(r["reminded_at"]), "да" if r["chat_id"] else "нет",
                        {"yes": "да", "no": "нет"}.get(r["attended"] or "", ""), self.local(r["checked_in_at"]),
                        self.survey_status(r)]
                       + [self.answer_label(q, ans.get(q["id"]), full=True) for q in self.cfg.survey]
                       + [r["answer_key"], r["chat_id"] or ""])
        return buf.getvalue().encode("utf-8-sig")

    def extra_by_username(self, username: Optional[str]) -> Optional[Extra]:
        """Экстра, чей Telegram-ник в конфиге совпадает с написавшим."""
        n = (username or "").lstrip("@").lower()
        if not n:
            return None
        return next((e for e in self.cfg.extras if e.username.lower() == n), None)

    def roster_rows(self, extra: Extra) -> list[sqlite3.Row]:
        """Активные люди экстра: подтвердили запись или пришли без записи (офлайн / вручную)."""
        rows = [r for r in self.db.q(
            "SELECT * FROM registrations WHERE status='active' AND extra_name=? "
            "AND (confirmed_at IS NOT NULL OR source IN ('offline','manual'))",
            extra.name) if self.counts_as_participant(r["chat_id"])]

        def sort_key(r: sqlite3.Row):
            slot = self.cfg.slot_by_id.get(r["slot_id"]) if r["slot_id"] else None
            start = slot.start if slot else datetime.max.replace(tzinfo=timezone.utc)
            return start, (r["name"] or "").lower(), r["answer_key"]

        return sorted(rows, key=sort_key)

    def person_line(self, r: sqlite3.Row) -> str:
        """Имя, ник, онлайн или офлайн, пришёл или ещё нет отметки."""
        nick = f"@{r['username']}" if r["username"] else (r["tg_raw"] or "без ника")
        name = (r["name"] or "").strip()
        who = f"{name} {nick}".strip() if name else nick
        how = "офлайн" if r["source"] in ("offline", "manual") else "онлайн"
        came = {"yes": "пришёл", "no": "не пришёл"}.get(r["attended"] or "", "пока нет")
        return f"• {html.escape(who)} — {how}, {came}"

    def people_text(self, slot: Slot, only: Optional[Extra] = None) -> str:
        """Слот по экстра. only — один экстра, для его собственной выгрузки."""
        extras = [only] if only else list(slot.extras)
        lines = [f"<b>{html.escape(slot.title)}</b>"]
        for e in extras:
            rows = [r for r in self.roster_rows(e) if r["slot_id"] == slot.id]
            lines.append(f"\n<b>{html.escape(e.name)}</b> — {len(rows)}")
            lines += [self.person_line(r) for r in rows] or ["• пока никого"]
        return "\n".join(lines)

    def people_for_extra(self, extra: Extra) -> str:
        slots = [s for s in self.cfg.slots if extra in s.extras]
        if not slots:
            return "Тебя нет ни в одном слоте."
        return "\n\n".join(self.people_text(s, only=extra) for s in slots)

    @staticmethod
    def survey_status(r: sqlite3.Row) -> str:
        if not r["feedback_sent_at"]:
            return ""
        return "прошёл" if r["fb_step"] == -1 else "начал" if r["feedback_at"] else "отправлен"

    def export_idle_csv(self) -> bytes:
        buf = io.StringIO()
        w = csv.writer(buf, delimiter=";")
        w.writerow(["Имя", "Telegram", "О себе", "Открыл бота", "Метка ссылки", "Напоминали", "chat_id"])
        for u in self.idle_users():
            w.writerow([u["first_name"] or "", f"@{u['username']}" if u["username"] else "", u["about"] or "",
                        self.local(u["started_at"]), u["start_payload"] or "", self.local(u["nudged_at"]),
                        u["chat_id"]])
        return buf.getvalue().encode("utf-8-sig")


# --------------------------------------------------------------------------- #
# Telegram-хендлеры
# --------------------------------------------------------------------------- #
def build_router(svc: IntroService) -> Router:
    r = Router()
    private = F.chat.type == "private"

    def admin(m: Message) -> bool:
        return bool(m.from_user) and svc.is_admin(m.from_user.id, m.chat.id)

    @r.message(CommandStart(), private)
    async def start(m: Message, command: CommandObject):
        await svc.handle_start(m.chat.id, m.from_user.username, m.from_user.first_name or "",
                               command.args or "", m.from_user.full_name or "")

    @r.message(Command("signup"), private)
    async def signup_cmd(m: Message):
        await svc.handle_signup_cmd(m.chat.id, m.from_user.first_name or "")

    @r.message(Command("myid", "chatid"))
    async def myid(m: Message):
        if m.chat.type == "private":
            await m.answer(f"Твой chat id: <code>{m.chat.id}</code>")
        else:
            await m.answer(f"Id этого чата: <code>{m.chat.id}</code>\n"
                           f"Впиши его в config.yaml → telegram.admin_group_chat_id и перезапусти бота.")

    @r.message(Command("help"))
    async def help_(m: Message):
        if m.chat.type != "private" and not admin(m):
            return
        if admin(m):
            await m.answer(
                "<b>Команды организатора</b>\n"
                "/stats — сводка, воронки, заполненность\n"
                "/extras — записи по экстра и времени\n"
                "/nudge — напомнить тем, кто открыл бота и не записался / не подтвердил\n"
                "/feedback — результаты опроса после интро\n"
                "/testsurvey — пройти опрос самому (без записи, в статистику не попадает)\n"
                "/pending — кто записан, но не открыл бота (старые заявки)\n"
                "/slot &lt;id&gt; — состав групп в слоте\n"
                "/here @ник или /here Имя Фамилия — отметить пришедшего без QR\n"
                "/qr — ссылка для QR на стенде\n"
                "/say &lt;id слота | all&gt; &lt;текст&gt; — написать всем в слоте\n"
                "/export — таблица записей (CSV), /export all — вместе с заменёнными\n"
                "/people &lt;id слота&gt; — в чат список слота по экстра: имя, ник, онлайн/офлайн, пришёл или нет\n"
                "/myid — твой chat id")
        else:
            text = svc.render("help_user")
            if m.from_user and svc.extra_by_username(m.from_user.username):
                text += "\n\n/people — твои участники: имя, ник, онлайн или офлайн, пришёл или нет"
            await m.answer(text)

    @r.message(Command("stats"))
    async def stats(m: Message):
        if admin(m):
            await m.answer(svc.stats_text())

    @r.message(Command("feedback"))
    async def feedback_cmd(m: Message):
        if admin(m):
            await m.answer(svc.feedback_text())

    @r.message(Command("testsurvey"), private)
    async def testsurvey(m: Message):
        if admin(m):
            res = await svc.test_feedback(m.chat.id)
            if res:
                await m.answer(res)

    @r.message(Command("extras"))
    async def extras(m: Message):
        if admin(m):
            await m.answer(svc.extras_text())

    @r.message(Command("nudge"))
    async def nudge(m: Message):
        if admin(m):
            text, kb = svc.nudge_text()
            await m.answer(text, reply_markup=kb)

    @r.message(Command("pending"))
    async def pending(m: Message):
        if admin(m):
            await m.answer(svc.pending_text())

    @r.message(Command("slot"))
    async def slot(m: Message):
        if admin(m):
            parts = (m.text or "").split(maxsplit=1)
            await m.answer(svc.slot_text(parts[1].strip() if len(parts) > 1 else ""))

    @r.message(Command("say"))
    async def say(m: Message):
        if not admin(m):
            return
        parts = (m.text or "").split(maxsplit=2)
        if len(parts) < 3:
            await m.answer("Формат: /say &lt;id слота или all&gt; &lt;текст&gt;")
            return
        if parts[1] != "all" and parts[1] not in svc.cfg.slot_by_id:
            await m.answer(svc.slot_text(parts[1]))
            return
        n = await svc.say(parts[1], parts[2])
        await m.answer(f"Отправлено: {n}")

    @r.message(Command("here"))
    async def here(m: Message):
        if admin(m):
            parts = (m.text or "").split(maxsplit=1)
            u = m.from_user
            await m.answer(await svc.admin_here(parts[1] if len(parts) > 1 else "",
                                                by=f"@{u.username}" if u.username else u.full_name))

    @r.message(Command("qr"))
    async def qr(m: Message):
        if admin(m):
            me = await m.bot.me()
            await m.answer(f"Ссылка для QR на стенде:\n<code>https://t.me/{me.username}?start="
                           f"{html.escape(svc.cfg.checkin_payload)}</code>")

    @r.message(Command("export"))
    async def export(m: Message):
        if admin(m):
            full = "all" in (m.text or "")
            stamp = datetime.now(svc.cfg.tz).strftime("%m%d-%H%M")
            await m.answer_document(BufferedInputFile(svc.export_csv(full), filename=f"intro_zapisi_{stamp}.csv"),
                                    caption="Записи: статус, время, экстра, когда подтвердили/отказались")
            if svc.idle_users():
                await m.answer_document(BufferedInputFile(svc.export_idle_csv(),
                                                          filename=f"intro_bez_zapisi_{stamp}.csv"),
                                        caption="Открыли бота, но не записались")

    @r.message(Command("people"))
    async def people(m: Message):
        """Админ — весь слот по экстра. Экстра в личке — только свои люди."""
        if not m.from_user:
            return

        def slot_hint() -> str:
            lines = [f"<code>{s.id}</code> — {html.escape(s.title)}" for s in svc.cfg.slots]
            return "Формат: /people &lt;id слота&gt;\n" + "\n".join(lines)

        async def reply(text: str) -> None:
            while text:
                if len(text) <= 4000:
                    await m.answer(text)
                    return
                cut = text.rfind("\n", 0, 4000)
                if cut < 1:
                    cut = 4000
                await m.answer(text[:cut])
                text = text[cut:].lstrip("\n")

        parts = (m.text or "").split(maxsplit=1)
        arg = parts[1].strip() if len(parts) > 1 else ""
        if admin(m):
            slot = svc.cfg.slot_by_id.get(arg)
            if not slot:
                await m.answer(slot_hint())
                return
            await reply(svc.people_text(slot))
            return
        mine = svc.extra_by_username(m.from_user.username) if m.chat.type == "private" else None
        if not mine:
            if m.chat.type == "private":
                await m.answer("Список участников получают организаторы и экстра. "
                               "Если ты экстра, в настройках бота должен быть твой ник.")
            return
        if arg:
            slot = svc.cfg.slot_by_id.get(arg)
            if not slot:
                await m.answer(slot_hint())
                return
            if mine not in slot.extras:
                await m.answer("Тебя нет в этом слоте.")
                return
            await reply(svc.people_text(slot, only=mine))
            return
        await reply(svc.people_for_extra(mine))

    @r.message(F.text & ~F.text.startswith("/"), private)
    async def text(m: Message):
        await svc.handle_text(m.chat.id, m.from_user.username, m.from_user.first_name or "", m.text)

    async def drop_buttons(cq: CallbackQuery):
        try:
            await cq.message.edit_reply_markup(reply_markup=None)
        except TelegramBadRequest:
            pass

    @r.callback_query(F.data.regexp(r"^[cd]:"))
    async def answer(cq: CallbackQuery):
        action, key = cq.data.split(":", 1)
        res = await svc.handle_answer(cq.from_user.id, key, action == "c")
        if res == "Готово":
            await drop_buttons(cq)
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data.startswith("r:"))
    async def resched(cq: CallbackQuery):
        res = await svc.reschedule(cq.from_user.id, cq.data[2:])
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data.startswith("p:"))
    async def pick(cq: CallbackQuery):
        try:
            _, rest = cq.data.split(":", 1)
            key, range_id = rest.rsplit(":", 1)
            res = await svc.pick_option(cq.from_user.id, key, range_id)
        except ValueError:
            res = "Вариант не найден"
        if res == "Готово":
            await drop_buttons(cq)
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data.startswith("s:"))
    async def signup_pick(cq: CallbackQuery):
        u = cq.from_user
        res = await svc.signup(u.id, u.username, u.full_name or u.first_name or "", cq.data[2:])
        if res == "Готово":
            await drop_buttons(cq)
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data == "ab")
    async def about_skip(cq: CallbackQuery):
        await drop_buttons(cq)
        await cq.answer()
        user = svc.db.one("SELECT awaiting_about FROM users WHERE chat_id=?", cq.from_user.id)
        if user and user["awaiting_about"]:
            await svc.save_about(cq.from_user.id, cq.from_user.first_name or "", None)

    @r.callback_query(F.data == "x")
    async def choose_extra(cq: CallbackQuery):
        res = await svc.show_extras(cq.from_user.id)
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data == "b")
    async def back(cq: CallbackQuery):
        res = await svc.show_times(cq.from_user.id, cq.from_user.first_name or "")
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data.startswith("e:"))
    async def extra_pick(cq: CallbackQuery):
        u = cq.from_user
        parts = cq.data.split(":")
        try:
            res = await svc.pick_extra(u.id, u.username, u.full_name or u.first_name or "", int(parts[1]),
                                       parts[2] if len(parts) > 2 else None)
        except (ValueError, IndexError):
            res = "Вариант не найден"
        if res == "Готово":
            await drop_buttons(cq)
        await cq.answer(res if res != "Готово" else None)

    @r.callback_query(F.data.startswith("h:"))
    async def checkin_cb(cq: CallbackQuery):
        u = cq.from_user
        parts = cq.data.split(":")
        if len(parts) != 3:
            await cq.answer("Вариант не найден")
            return
        res = await svc.checkin_pick(u.id, u.username, u.full_name or u.first_name or "", parts[1], parts[2])
        await drop_buttons(cq)
        await cq.answer(res if res != "Готово" else None)
        if res != "Готово":
            await svc.handle_checkin(u.id, u.username, u.first_name or "", u.full_name or "")

    @r.callback_query(F.data == "hs")
    async def checkin_stay(cq: CallbackQuery):
        await drop_buttons(cq)
        await svc.checkin_stay(cq.from_user.id)
        await cq.answer()

    @r.callback_query(F.data == "hm")
    async def checkin_me(cq: CallbackQuery):
        u = cq.from_user
        await drop_buttons(cq)
        await cq.answer()
        await svc.handle_checkin(u.id, u.username, u.first_name or "", u.full_name or "")

    @r.callback_query(F.data.startswith("sv:"))
    async def survey_cb(cq: CallbackQuery):
        try:
            key, qi, val = cq.data[3:].rsplit(":", 2)
            hint, act = await svc.survey_cb(cq.from_user.id, key, int(qi), val)
        except ValueError:
            hint, act = "Вариант не найден", None
        if isinstance(act, InlineKeyboardMarkup):  # multi: отметили/сняли вариант
            try:
                await cq.message.edit_reply_markup(reply_markup=act)
            except TelegramBadRequest:
                pass
        elif isinstance(act, str):  # ответ принят: оставляем вопрос, вместо кнопок — выбранное
            try:
                await cq.message.edit_text(f"{cq.message.html_text}\n\n✔️ <b>{html.escape(act)}</b>",
                                           reply_markup=None, disable_web_page_preview=True)
            except TelegramBadRequest:
                await drop_buttons(cq)
        else:
            await drop_buttons(cq)
        await cq.answer(hint or None)

    @r.callback_query(F.data.startswith("n:"))
    async def nudge_cb(cq: CallbackQuery):
        if not svc.is_admin(cq.from_user.id, cq.message.chat.id if cq.message else None):
            await cq.answer("Только для организаторов")
            return
        await drop_buttons(cq)
        await cq.answer("Отправляю…")
        n = await svc.nudge(cq.data[2:])
        await svc.send(cq.message.chat.id, f"🔔 Напоминание отправлено: {n}")

    @r.callback_query(F.data.startswith("f:"))
    async def force(cq: CallbackQuery):
        if not svc.is_admin(cq.from_user.id, cq.message.chat.id if cq.message else None):
            await cq.answer("Только для организаторов")
            return
        who = f"@{cq.from_user.username}" if cq.from_user.username else cq.from_user.full_name
        res = await svc.force_assign(who, cq.data[2:])
        if res == "Записано":
            await drop_buttons(cq)
        await cq.answer(res)

    return r


# --------------------------------------------------------------------------- #
# main
# --------------------------------------------------------------------------- #
async def main(config_path: str) -> None:
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s")
    cfg = Config(config_path)
    if cfg.announce_id and cfg.announce_at and cfg.announce_until:
        log.info("Одноразовая рассылка %s: %s — %s",
                 cfg.announce_id, cfg.announce_at.strftime("%Y-%m-%d %H:%M"),
                 cfg.announce_until.strftime("%Y-%m-%d %H:%M"))
    if cfg.team_chat_id:
        log.info("Чат команды %s: счёт слота за %s мин", cfg.team_chat_id, cfg.team_notice_before)
    else:
        log.info("team_chat_id пуст — счёт слота в чат команды не отправляется")
    db = DB(cfg.db_path)
    bot = Bot(cfg.bot_token, default=DefaultBotProperties(parse_mode="HTML"))
    svc = IntroService(cfg, db, bot)
    if not cfg.admin_ids:
        log.warning("admin_chat_ids пуст — админ-команды и уведомления отключены. Узнай свой id командой /myid")

    await svc.deliver_pending()
    try:
        await bot.set_my_commands([BotCommand(command="signup", description="Записаться на интро / поменять время"),
                                   BotCommand(command="help", description="Что умеет бот")])
    except Exception as e:
        log.warning("Не удалось задать меню команд: %s", e)
    # Тексты профиля бота: description — в пустом чате до Start, short_description — в профиле и при пересылке
    for setter, key, limit in ((bot.set_my_description, "bot_description", 512),
                               (bot.set_my_short_description, "bot_short_description", 120)):
        text = str(cfg.messages.get(key) or "").strip()
        if not text:
            continue
        try:
            if key == "bot_description":
                await setter(description=text[:limit])
            else:
                await setter(short_description=text[:limit])
        except Exception as e:
            log.warning("Не удалось задать %s: %s", key, e)

    dp = Dispatcher()
    dp.include_router(build_router(svc))

    tasks = [asyncio.create_task(svc.reminder_loop())]

    try:
        await dp.start_polling(bot, allowed_updates=["message", "callback_query"])
    finally:
        for t in tasks:
            t.cancel()
        await bot.session.close()


if __name__ == "__main__":
    asyncio.run(main(sys.argv[1] if len(sys.argv) > 1 else "config.yaml"))
