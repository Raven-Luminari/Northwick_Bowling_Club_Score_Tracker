"""
Northwick Bowling Club (Blockley, Gloucestershire)
Match Score Tracker & 2027 Season Fixtures Calendar
Single-file Python 3.11 Flask application using SQLite and server-rendered HTML templates.
Designed for unRAID Docker deployment with persistent volume storage.
Website: https://northwickbowlingclub.uk/
"""

import calendar as py_calendar
import csv
import hashlib
import hmac
import io
import math
import os
import re
import secrets
import sqlite3
import sys
import threading
import time
from datetime import date, datetime, timedelta
from urllib.parse import quote_plus, urlparse

_LOCAL_PYDEPS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '.pydeps')
if os.path.isdir(_LOCAL_PYDEPS) and _LOCAL_PYDEPS not in sys.path:
    sys.path.append(_LOCAL_PYDEPS)

from flask import (
    Flask,
    Response,
    abort,
    flash,
    jsonify,
    redirect,
    render_template_string,
    request,
    send_from_directory,
    session,
    url_for,
)
from flask.sessions import SecureCookieSessionInterface


class DynamicCookieSessionInterface(SecureCookieSessionInterface):
    """
    Ensures session cookies work both inside HTTPS iframe previews
    (HttpOnly; Secure; SameSite=None; Partitioned) and over local HTTP on an unRAID LAN
    (HttpOnly; SameSite=Lax).
    """

    def save_session(self, app_instance, sess, response):
        super().save_session(app_instance, sess, response)
        is_https = (
            request.is_secure
            or request.headers.get('X-Forwarded-Proto', '').split(',')[0].strip().lower() == 'https'
        )
        cookie_name = self.get_cookie_name(app_instance)
        cookies = response.headers.getlist('Set-Cookie')
        if cookies:
            new_cookies = []
            for cookie in cookies:
                if cookie.startswith(f"{cookie_name}="):
                    cleaned = re.sub(r';\s*SameSite=[^;]*', '', cookie, flags=re.IGNORECASE)
                    cleaned = re.sub(r';\s*Secure\b', '', cleaned, flags=re.IGNORECASE)
                    cleaned = re.sub(r';\s*Partitioned\b', '', cleaned, flags=re.IGNORECASE)
                    if 'httponly' not in cleaned.lower():
                        cleaned += '; HttpOnly'
                    if is_https:
                        cleaned += '; Secure; SameSite=None; Partitioned'
                    else:
                        cleaned += '; SameSite=Lax'
                    new_cookies.append(cleaned)
                else:
                    new_cookies.append(cookie)
            response.headers.setlist('Set-Cookie', new_cookies)


app = Flask(__name__, static_folder='static')
app.session_interface = DynamicCookieSessionInterface()
app.secret_key = os.environ.get("SECRET_KEY") or secrets.token_hex(32)
app.config['SESSION_COOKIE_HTTPONLY'] = True
app.config['PERMANENT_SESSION_LIFETIME'] = timedelta(hours=12)

# unRAID Docker persistent database path
# Supports DB_PATH directly or DATA_DIR (defaulting to /data/ncl_bowls.db to preserve existing unRAID mounts)
_DATA_DIR = os.environ.get("DATA_DIR", "/data")
DB_PATH = os.environ.get("DB_PATH", os.path.join(_DATA_DIR, "ncl_bowls.db"))

# Dynamic Season Calendar configuration (defaults to 2027; Secretary Mode can roll over to 2028, 2029, ...)
DEFAULT_SEASON_YEAR = 2027
SEASON_2027_START = date(2027, 4, 29)
HOME_GROUND_ADDRESS = "Northwick Bowling Club, Blockley, Moreton-in-Marsh, GL56 9BB"
DEFAULT_FIXTURE_NOTES = "4 Rinks of Triples Format. Grey trousers/skirt/shorts & club colours top"
BOWLING_FORMATS = ['4x Triples', '3x Rinks']
DEFAULT_BOWLING_FORMAT = '4x Triples'
FIXTURE_STATUSES = ['In Progress', 'Confirmed']
DEFAULT_FIXTURE_STATUS = 'In Progress'
SEASON_2027_END = date(2027, 9, 30)
TARGET_WEEKDAYS = {6, 1, 3}  # Sunday (6), Tuesday (1), Thursday (3)
DAY_NAMES = ['Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat', 'Sun']
DAY_FULL_NAMES = ['Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday', 'Sunday']
MONTH_BASE_NAMES = {
    4: 'April',
    5: 'May',
    6: 'June',
    7: 'July',
    8: 'August',
    9: 'September',
}
MONTH_NAMES = {m: f"{name} {DEFAULT_SEASON_YEAR}" for m, name in MONTH_BASE_NAMES.items()}

SLOT_STATES = [
    'Available',
    'Pending Request',
    'Confirmed',
    'Club Event',
    'Blocked',
]

VENUE_PREFERENCES = [
    'Either',
    'Home preferred',
    'Away preferred',
]


def get_season_bounds(year: int):
    """Returns (start_date, end_date) for a season year (Apr 29 – Sep 30 for 2027; Apr 1 – Sep 30 for other years)."""
    y = max(2026, min(2100, int(year)))
    start_day = 29 if y == 2027 else 1
    return date(y, 4, start_day), date(y, 9, 30)


def get_month_names(year: int) -> dict:
    return {m: f"{name} {year}" for m, name in MONTH_BASE_NAMES.items()}


def get_season_range_label(year: int) -> str:
    s_dt, e_dt = get_season_bounds(year)
    return f"{s_dt.day} {s_dt.strftime('%b')} – {e_dt.day} {e_dt.strftime('%b')} {year}"


def get_season_range_long(year: int) -> str:
    s_dt, e_dt = get_season_bounds(year)
    return f"{s_dt.day} {s_dt.strftime('%B')} and {e_dt.day} {e_dt.strftime('%B')} {year}"


def get_active_season_year(conn) -> int:
    try:
        row = conn.execute("SELECT value FROM app_settings WHERE key = 'active_season_year'").fetchone()
        if row and str(row['value']).strip().isdigit():
            val = int(str(row['value']).strip())
            if 2026 <= val <= 2100:
                return val
    except Exception:
        pass
    return DEFAULT_SEASON_YEAR

NEWS_CATEGORIES = [
    'Club News',
    'Announcement',
    'Match Report',
    'Social Event',
    'Green Update',
]

# Opposing teams in alphabetical order
OPPONENT_TEAMS = [
    "Aston Somerville",
    "Broadway",
    "Chipping Campden",
    "Little Compton",
    "Moreton-in-Marsh",
    "Overbury",
    "Stratford-upon-Avon",
]


def get_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.row_factory = sqlite3.Row
    conn.execute('PRAGMA busy_timeout = 15000')
    return conn


def hash_passcode(passcode: str) -> str:
    salt = secrets.token_bytes(16)
    dk = hashlib.scrypt(passcode.encode('utf-8'), salt=salt, n=16384, r=8, p=1, dklen=32)
    return f"scrypt${salt.hex()}${dk.hex()}"


def verify_passcode_hash(passcode: str, stored_hash: str) -> bool:
    try:
        parts = stored_hash.split('$')
        if len(parts) != 3 or parts[0] != 'scrypt':
            return False
        salt = bytes.fromhex(parts[1])
        expected = bytes.fromhex(parts[2])
        actual = hashlib.scrypt(passcode.encode('utf-8'), salt=salt, n=16384, r=8, p=1, dklen=32)
        return hmac.compare_digest(actual, expected)
    except Exception:
        return False


def get_env_secretary_passcode() -> str:
    """Returns configured secretary password/PIN from environment variables, if any."""
    return (
        os.environ.get("FIXTURES_ADMIN_PASSWORD", "").strip()
        or os.environ.get("FIXTURES_ADMIN_PIN", "").strip()
    )


def get_env_club_pin() -> str:
    return os.environ.get("CLUB_PIN", "").strip()


def get_saved_secretary_hash(conn) -> str:
    row = conn.execute(
        "SELECT value FROM app_settings WHERE key = 'secretary_passcode_hash'"
    ).fetchone()
    return row['value'] if row else ''


def secretary_auth_status(conn) -> dict:
    """
    Determines whether Secretary Mode uses an environment variable, a claimed DB hash,
    or needs first-run passcode setup.
    """
    env_secret = get_env_secretary_passcode()
    if env_secret:
        return {'configured': True, 'source': 'env', 'needs_setup': False}
    saved_hash = get_saved_secretary_hash(conn)
    if saved_hash:
        return {'configured': True, 'source': 'db', 'needs_setup': False}
    return {'configured': False, 'source': 'none', 'needs_setup': True}


def verify_secretary_credential(conn, candidate: str) -> bool:
    candidate = (candidate or '').strip()
    if not candidate:
        return False
    env_secret = get_env_secretary_passcode()
    if env_secret:
        return hmac.compare_digest(candidate, env_secret)
    saved_hash = get_saved_secretary_hash(conn)
    if saved_hash:
        return verify_passcode_hash(candidate, saved_hash)
    return False


def verify_club_or_secretary_pin(conn, candidate: str) -> bool:
    """
    Authorizes score/fixture mutations via active Secretary session (with CSRF/Origin check),
    configured CLUB_PIN, or configured/claimed Secretary passcode.
    """
    if is_secretary():
        return verify_csrf_and_origin()
    candidate = (candidate or '').strip()
    if not candidate:
        return False
    env_club_pin = get_env_club_pin()
    if env_club_pin and hmac.compare_digest(candidate, env_club_pin):
        return True
    return verify_secretary_credential(conn, candidate)


_INITIALIZED_DB_PATHS = set()


@app.before_request
def ensure_db_initialized():
    """Ensures schema & 2027 calendar seed exist even when served under WSGI/gunicorn."""
    if DB_PATH not in _INITIALIZED_DB_PATHS:
        init_db()
        _INITIALIZED_DB_PATHS.add(DB_PATH)


def is_secretary() -> bool:
    return bool(session.get('is_secretary', False))


_INVITE_FAIL_LOG: dict[str, list[float]] = {}
_INVITE_RATE_WINDOW_SECS = 900  # 15 minutes
_INVITE_MAX_FAILS = 20


def get_client_ip() -> str:
    cf_ip = request.headers.get('CF-Connecting-IP', '').strip()
    if cf_ip:
        return cf_ip[:64]
    xff = request.headers.get('X-Forwarded-For', '').strip()
    if xff:
        return xff.split(',')[0].strip()[:64]
    return (request.remote_addr or 'unknown')[:64]


# Fibonacci backoff (in seconds) for incorrect PIN / passcode entries
_PIN_BACKOFF_LOCK = threading.Lock()
_PIN_BACKOFF_STATE: dict[str, dict] = {}
_PIN_BACKOFF_TTL_SECS = 86400  # Reset stale failure counts after 24 hours
_PIN_BACKOFF_MAX_STEP = 18     # F(18) = 2584 seconds (~43 min cap)


def fibonacci_delay_seconds(attempt_number: int) -> int:
    """Returns the Nth Fibonacci number (1, 1, 2, 3, 5, 8, 13, 21, 34, ...) in seconds."""
    n = max(1, min(int(attempt_number), _PIN_BACKOFF_MAX_STEP))
    a, b = 1, 1
    for _ in range(n - 1):
        a, b = b, a + b
    return a


def _prune_stale_pin_backoff(now: float) -> None:
    stale_keys = [
        k for k, v in _PIN_BACKOFF_STATE.items()
        if (now - v.get('last_fail_at', 0)) > _PIN_BACKOFF_TTL_SECS and v.get('unlock_at', 0) <= now
    ]
    for k in stale_keys:
        _PIN_BACKOFF_STATE.pop(k, None)


def get_pin_lockout_remaining(ip: str) -> int:
    """Returns remaining lockout seconds for this IP, or 0 if allowed to attempt entry."""
    now = time.time()
    with _PIN_BACKOFF_LOCK:
        _prune_stale_pin_backoff(now)
        entry = _PIN_BACKOFF_STATE.get(ip)
        if not entry:
            return 0
        rem = entry.get('unlock_at', 0) - now
        if rem > 0:
            return max(1, int(math.ceil(rem)))
        return 0


def record_pin_failure(ip: str) -> tuple[int, int]:
    """Records a wrong PIN attempt and schedules a Fibonacci delay in seconds. Returns (failures, delay_secs)."""
    now = time.time()
    with _PIN_BACKOFF_LOCK:
        _prune_stale_pin_backoff(now)
        entry = _PIN_BACKOFF_STATE.get(ip)
        if not entry or (now - entry.get('last_fail_at', 0)) > _PIN_BACKOFF_TTL_SECS:
            failures = 1
        else:
            failures = int(entry.get('failures', 0)) + 1
        delay_secs = fibonacci_delay_seconds(failures)
        _PIN_BACKOFF_STATE[ip] = {
            'failures': failures,
            'unlock_at': now + delay_secs,
            'last_fail_at': now,
        }
        return failures, delay_secs


def clear_pin_failures(ip: str) -> None:
    """Clears PIN failure backoff for an IP after a successful verification."""
    with _PIN_BACKOFF_LOCK:
        _PIN_BACKOFF_STATE.pop(ip, None)


def authorize_club_or_secretary_pin(conn, candidate: str) -> tuple[bool, str]:
    """
    Verifies active Secretary session (with CSRF) OR Club/Secretary PIN with Fibonacci delay on wrong entries.
    Returns (is_authorized, error_message).
    """
    if is_secretary():
        if verify_csrf_and_origin():
            return True, ''
        return False, 'Session verification failed. Please refresh and try again.'

    ip = get_client_ip()
    remaining = get_pin_lockout_remaining(ip)
    if remaining > 0:
        unit = 'second' if remaining == 1 else 'seconds'
        return False, f'Too many incorrect PIN entries. Please wait {remaining} {unit} before trying again.'

    if verify_club_or_secretary_pin(conn, candidate):
        clear_pin_failures(ip)
        return True, ''

    failures, delay = record_pin_failure(ip)
    unit = 'second' if delay == 1 else 'seconds'
    return False, f'Incorrect Club PIN (or sign into Secretary Mode). Please wait {delay} {unit} before trying again (attempt #{failures}).'


def _is_invite_rate_limited(ip: str) -> bool:
    now = time.time()
    recent = [ts for ts in _INVITE_FAIL_LOG.get(ip, []) if now - ts < _INVITE_RATE_WINDOW_SECS]
    if recent:
        _INVITE_FAIL_LOG[ip] = recent
    else:
        _INVITE_FAIL_LOG.pop(ip, None)
    return len(recent) >= _INVITE_MAX_FAILS


def _record_invite_failure(ip: str) -> None:
    now = time.time()
    recent = [ts for ts in _INVITE_FAIL_LOG.get(ip, []) if now - ts < _INVITE_RATE_WINDOW_SECS]
    recent.append(now)
    _INVITE_FAIL_LOG[ip] = recent[-50:]


def get_calendar_share_token(conn) -> tuple[str, str]:
    """
    Returns (token, source) where source is 'env' or 'db'.
    If CALENDAR_SHARE_TOKEN env var is set, it overrides any stored token.
    Otherwise a cryptographically random URL-safe token is generated once and persisted in SQLite.
    """
    env_token = os.environ.get('CALENDAR_SHARE_TOKEN', '').strip()
    if env_token:
        return env_token, 'env'
    row = conn.execute(
        "SELECT value FROM app_settings WHERE key = 'calendar_share_token'"
    ).fetchone()
    if row and (row['value'] or '').strip():
        return row['value'].strip(), 'db'
    new_token = secrets.token_urlsafe(24)
    conn.execute(
        "INSERT OR IGNORE INTO app_settings (key, value) VALUES ('calendar_share_token', ?)",
        (new_token,),
    )
    conn.commit()
    row = conn.execute(
        "SELECT value FROM app_settings WHERE key = 'calendar_share_token'"
    ).fetchone()
    return (row['value'].strip() if row else new_token), 'db'


def calendar_token_fingerprint(token: str) -> str:
    return hashlib.sha256(token.encode('utf-8')).hexdigest()[:16]


def is_calendar_guest(conn) -> bool:
    if not session.get('calendar_guest'):
        return False
    sess_fp = str(session.get('calendar_guest_fp', '') or '')
    if not sess_fp:
        return False
    active_token, _ = get_calendar_share_token(conn)
    return hmac.compare_digest(sess_fp, calendar_token_fingerprint(active_token))


def can_access_calendar(conn) -> bool:
    return is_secretary() or is_calendar_guest(conn)


def build_calendar_invite_url(token: str) -> str:
    public_base = os.environ.get('PUBLIC_APP_URL', '').strip().rstrip('/')
    if public_base:
        return f"{public_base}/invite/{token}"
    proto = (
        request.headers.get('X-Forwarded-Proto', '').split(',')[0].strip()
        or request.scheme
        or 'https'
    )
    host = (
        request.headers.get('X-Forwarded-Host', '').split(',')[0].strip()
        or request.host
    )
    return f"{proto}://{host}/invite/{token}"


def empty_calendar_data() -> dict:
    return {
        'slots': [],
        'months_grouped': [],
        'month_grids': [],
        'pending_requests': [],
        'counts': {'available': 0, 'pending': 0, 'confirmed': 0, 'club_event': 0, 'blocked': 0},
        'filtered_total': 0,
        'fixture_summary_text': '',
        'fixture_summary_by_club_text': '',
    }


def get_csrf_token() -> str:
    token = session.get('csrf_token')
    if not token:
        token = secrets.token_hex(24)
        session['csrf_token'] = token
    return token


def verify_csrf_and_origin() -> bool:
    """Verifies CSRF token and Origin/Host consistency on cookie-authenticated POST requests."""
    form_token = request.form.get('csrf_token', '')
    session_token = session.get('csrf_token', '')
    if not session_token or not form_token or not hmac.compare_digest(form_token, session_token):
        return False

    origin = request.headers.get('Origin', '').strip()
    if origin:
        try:
            origin_host = urlparse(origin).netloc.lower()
            expected_hosts = set()
            if request.headers.get('X-Forwarded-Host'):
                expected_hosts.add(request.headers.get('X-Forwarded-Host').split(',')[0].strip().lower())
            if request.host:
                expected_hosts.add(request.host.lower())
            if origin_host and expected_hosts and origin_host not in expected_hosts:
                return False
        except Exception:
            return False
    return True


@app.after_request
def apply_security_headers(response):
    response.headers.setdefault('X-Content-Type-Options', 'nosniff')
    is_private_cal = (
        request.path.startswith('/invite/')
        or request.path.startswith('/calendar')
        or (request.path == '/' and request.args.get('view', '').strip() == 'calendar')
    )
    if is_private_cal:
        response.headers['X-Robots-Tag'] = 'noindex, nofollow, noarchive'
        response.headers['Referrer-Policy'] = 'no-referrer'
        response.headers['Cache-Control'] = 'private, no-store'
    else:
        response.headers.setdefault('Referrer-Policy', 'strict-origin-when-cross-origin')
    return response


def seed_season_calendar(conn, year: int = DEFAULT_SEASON_YEAR):
    """
    Populates all dates in the active season range using INSERT OR IGNORE
    so existing slot edits, requests, and confirmed fixtures are never overwritten.
    Primary match days (Tue, Thu, Sun) are visible by default; other days are Available but hidden until added.
    """
    cursor = conn.cursor()
    season_start, season_end = get_season_bounds(year)
    current = season_start
    rows_to_insert = []
    while current <= season_end:
        wd = current.weekday()
        is_target = 1 if wd in TARGET_WEEKDAYS else 0
        is_visible = 1 if is_target else 0
        rows_to_insert.append((
            current.isoformat(),
            DAY_NAMES[wd],
            is_target,
            is_visible,
            'Available',
            'Either',
            '',
        ))
        current += timedelta(days=1)

    cursor.executemany('''
        INSERT OR IGNORE INTO calendar_slots (
            slot_date, day_of_week, is_target_day, is_visible, state, venue_preference, event_title
        )
        VALUES (?, ?, ?, ?, ?, ?, ?)
    ''', rows_to_insert)


def seed_2027_calendar(conn):
    seed_season_calendar(conn, DEFAULT_SEASON_YEAR)


def init_db():
    conn = get_db()
    cursor = conn.cursor()
    try:
        cursor.execute('PRAGMA journal_mode = WAL')
    except Exception:
        pass

    # Existing Matches table (preserved intact)
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS matches (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            match_date TEXT NOT NULL,
            opponent TEXT NOT NULL,
            venue TEXT NOT NULL DEFAULT 'Home',
            match_type TEXT NOT NULL DEFAULT 'NCL',
            rink1_home INTEGER NOT NULL,
            rink1_away INTEGER NOT NULL,
            rink2_home INTEGER NOT NULL,
            rink2_away INTEGER NOT NULL,
            rink3_home INTEGER NOT NULL,
            rink3_away INTEGER NOT NULL,
            rink4_home INTEGER NOT NULL,
            rink4_away INTEGER NOT NULL,
            home_points REAL NOT NULL,
            away_points REAL NOT NULL
        )
    ''')

    # Existing Fixtures table (preserved intact + optional calendar linkage columns)
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS fixtures (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            fixture_date TEXT NOT NULL,
            opponent TEXT NOT NULL,
            venue TEXT NOT NULL DEFAULT 'Home',
            match_type TEXT NOT NULL DEFAULT 'NCL',
            bowling_format TEXT NOT NULL DEFAULT '4x Triples',
            fixture_status TEXT NOT NULL DEFAULT 'In Progress',
            match_id INTEGER
        )
    ''')

    # Key-value settings table (e.g. hashed first-run secretary passcode)
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS app_settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )
    ''')

    # 2027 Season Calendar slots table
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS calendar_slots (
            slot_date TEXT PRIMARY KEY,
            day_of_week TEXT NOT NULL,
            is_target_day INTEGER NOT NULL DEFAULT 0,
            state TEXT NOT NULL DEFAULT 'Available',
            venue_preference TEXT NOT NULL DEFAULT 'Either',
            opponent TEXT DEFAULT '',
            venue TEXT DEFAULT '',
            match_type TEXT DEFAULT 'Friendly',
            format_rinks TEXT DEFAULT '',
            bowling_format TEXT NOT NULL DEFAULT '4x Triples',
            start_time TEXT DEFAULT '',
            event_title TEXT DEFAULT '',
            public_notes TEXT DEFAULT '',
            internal_notes TEXT DEFAULT '',
            active_request_id INTEGER,
            fixture_id INTEGER,
            match_id INTEGER,
            updated_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    ''')

    # Visiting club fixture requests table
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS fixture_requests (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            slot_date TEXT NOT NULL,
            visiting_club TEXT NOT NULL,
            contact_name TEXT NOT NULL,
            contact_email TEXT NOT NULL,
            contact_phone TEXT DEFAULT '',
            preferred_venue TEXT NOT NULL DEFAULT 'Flexible',
            format_rinks TEXT NOT NULL DEFAULT '',
            bowling_format TEXT NOT NULL DEFAULT '4x Triples',
            proposed_time TEXT NOT NULL DEFAULT '',
            notes TEXT DEFAULT '',
            status TEXT NOT NULL DEFAULT 'Pending',
            secretary_note TEXT DEFAULT '',
            created_at TEXT DEFAULT CURRENT_TIMESTAMP,
            resolved_at TEXT
        )
    ''')

    # Club Fixture Secretaries directory table
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS club_secretaries (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            club_name TEXT NOT NULL UNIQUE COLLATE NOCASE,
            contact_name TEXT NOT NULL DEFAULT '',
            contact_email TEXT NOT NULL DEFAULT '',
            contact_phone TEXT NOT NULL DEFAULT '',
            notes TEXT NOT NULL DEFAULT '',
            updated_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    ''')

    # Historical / past-season results table (kept separate from current-season Score Tracker stats)
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS historical_results (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            match_date TEXT NOT NULL,
            opponent TEXT NOT NULL,
            venue TEXT NOT NULL DEFAULT 'Home',
            match_type TEXT NOT NULL DEFAULT 'NCL',
            northwick_shots INTEGER,
            opponent_shots INTEGER,
            northwick_points REAL,
            opponent_points REAL,
            outcome TEXT NOT NULL DEFAULT '',
            notes TEXT DEFAULT '',
            created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    ''')

    # Latest Club News articles table (managed via Secretary Mode)
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS club_news (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            title TEXT NOT NULL,
            category TEXT NOT NULL DEFAULT 'Club News',
            summary TEXT NOT NULL DEFAULT '',
            body TEXT NOT NULL,
            published_date TEXT NOT NULL,
            author TEXT NOT NULL DEFAULT 'Club Secretary',
            is_pinned INTEGER NOT NULL DEFAULT 0,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP,
            updated_at TEXT DEFAULT CURRENT_TIMESTAMP
        )
    ''')

    # Seed known league clubs into club_secretaries non-destructively
    for team in OPPONENT_TEAMS:
        cursor.execute(
            'INSERT OR IGNORE INTO club_secretaries (club_name) VALUES (?)',
            (team,)
        )

    # Safe additive migrations for existing SQLite databases
    match_cols = [row[1] for row in cursor.execute('PRAGMA table_info(matches)').fetchall()]
    if 'venue' not in match_cols:
        cursor.execute("ALTER TABLE matches ADD COLUMN venue TEXT NOT NULL DEFAULT 'Home'")
    if 'match_type' not in match_cols:
        cursor.execute("ALTER TABLE matches ADD COLUMN match_type TEXT NOT NULL DEFAULT 'NCL'")
    if 'archived' not in match_cols:
        cursor.execute("ALTER TABLE matches ADD COLUMN archived INTEGER NOT NULL DEFAULT 0")

    fixture_cols = [row[1] for row in cursor.execute('PRAGMA table_info(fixtures)').fetchall()]
    if 'start_time' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN start_time TEXT DEFAULT ''")
    if 'format_rinks' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN format_rinks TEXT DEFAULT ''")
    if 'calendar_date' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN calendar_date TEXT DEFAULT ''")
    if 'venue_address' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN venue_address TEXT DEFAULT ''")
    if 'notes' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN notes TEXT DEFAULT ''")
    if 'archived' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN archived INTEGER NOT NULL DEFAULT 0")
    if 'bowling_format' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN bowling_format TEXT NOT NULL DEFAULT '4x Triples'")
    if 'fixture_status' not in fixture_cols:
        cursor.execute("ALTER TABLE fixtures ADD COLUMN fixture_status TEXT NOT NULL DEFAULT 'In Progress'")

    slot_cols = [row[1] for row in cursor.execute('PRAGMA table_info(calendar_slots)').fetchall()]
    if 'venue_address' not in slot_cols:
        cursor.execute("ALTER TABLE calendar_slots ADD COLUMN venue_address TEXT DEFAULT ''")
    if 'bowling_format' not in slot_cols:
        cursor.execute("ALTER TABLE calendar_slots ADD COLUMN bowling_format TEXT NOT NULL DEFAULT '4x Triples'")
    if 'is_visible' not in slot_cols:
        cursor.execute("ALTER TABLE calendar_slots ADD COLUMN is_visible INTEGER NOT NULL DEFAULT 1")
        # Migrate untouched default non-match days to Available but hidden from default view
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Available',
                event_title = '',
                is_visible = 0
            WHERE is_target_day = 0
              AND state = 'Blocked / Club Event'
              AND LOWER(TRIM(COALESCE(event_title, ''))) IN ('', 'non-match day')
              AND TRIM(COALESCE(public_notes, '')) = ''
              AND TRIM(COALESCE(internal_notes, '')) = ''
        ''')
    # Rename legacy 'Blocked / Club Event' slot state to 'Club Event'
    cursor.execute('''
        UPDATE calendar_slots
        SET state = 'Club Event'
        WHERE state = 'Blocked / Club Event'
    ''')
    # Unify legacy Competition 'Club' into canonical 'Club Event'
    cursor.execute("UPDATE fixtures SET match_type = 'Club Event' WHERE match_type = 'Club'")
    cursor.execute("UPDATE calendar_slots SET match_type = 'Club Event' WHERE match_type = 'Club'")
    cursor.execute("UPDATE fixture_requests SET format_rinks = 'Club Event' WHERE format_rinks = 'Club'")
    cursor.execute("UPDATE historical_results SET match_type = 'Club Event' WHERE match_type = 'Club'")

    req_cols = [row[1] for row in cursor.execute('PRAGMA table_info(fixture_requests)').fetchall()]
    if 'venue_address' not in req_cols:
        cursor.execute("ALTER TABLE fixture_requests ADD COLUMN venue_address TEXT DEFAULT ''")
    if 'bowling_format' not in req_cols:
        cursor.execute("ALTER TABLE fixture_requests ADD COLUMN bowling_format TEXT NOT NULL DEFAULT '4x Triples'")

    sec_cols = [row[1] for row in cursor.execute('PRAGMA table_info(club_secretaries)').fetchall()]
    if 'address' not in sec_cols:
        cursor.execute("ALTER TABLE club_secretaries ADD COLUMN address TEXT NOT NULL DEFAULT ''")

    active_year = get_active_season_year(conn)
    seed_season_calendar(conn, active_year)

    # Remove any accidental Club Event titles from club_secretaries (if not a known opponent team)
    opp_lower = {t.strip().lower() for t in OPPONENT_TEAMS if t.strip()}
    real_fix_rows = cursor.execute(
        "SELECT DISTINCT opponent FROM fixtures WHERE match_type NOT IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != ''"
    ).fetchall()
    for rr in real_fix_rows:
        opp_lower.add(rr['opponent'].strip().lower())
    ce_rows = cursor.execute(
        "SELECT DISTINCT opponent AS nm FROM fixtures WHERE match_type IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != '' "
        "UNION SELECT DISTINCT event_title AS nm FROM calendar_slots WHERE state = 'Club Event' AND TRIM(COALESCE(event_title, '')) != ''"
    ).fetchall()
    for ce in ce_rows:
        ce_name = (ce['nm'] or '').strip()
        if ce_name and ce_name.lower() not in opp_lower:
            cursor.execute('DELETE FROM club_secretaries WHERE club_name = ? COLLATE NOCASE', (ce_name,))

    # Unify Away Ground Address across fixtures, calendar_slots, and club_secretaries (club_secretaries.address is single source of truth)
    sec_addr_map = get_club_addresses_map(conn)
    away_fix_rows = cursor.execute(
        "SELECT id, opponent, venue_address FROM fixtures WHERE venue = 'Away' AND match_type NOT IN ('Club', 'Club Event')"
    ).fetchall()
    for fr in away_fix_rows:
        opp = (fr['opponent'] or '').strip()
        if not opp:
            continue
        sec_addr = sec_addr_map.get(opp.lower()) or sec_addr_map.get(normalize_club_key(opp)) or ''
        fix_addr = (fr['venue_address'] or '').strip()
        if sec_addr and sec_addr != fix_addr:
            cursor.execute('UPDATE fixtures SET venue_address = ? WHERE id = ?', (sec_addr, fr['id']))
        elif not sec_addr and fix_addr:
            upsert_club_address_only(conn, opp, fix_addr)
            sec_addr_map[opp.lower()] = fix_addr
            nk = normalize_club_key(opp)
            if nk:
                sec_addr_map[nk] = fix_addr

    away_slot_rows = cursor.execute(
        "SELECT slot_date, opponent, venue_address FROM calendar_slots WHERE venue = 'Away' AND match_type NOT IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != ''"
    ).fetchall()
    for sr in away_slot_rows:
        opp = (sr['opponent'] or '').strip()
        sec_addr = sec_addr_map.get(opp.lower()) or sec_addr_map.get(normalize_club_key(opp)) or ''
        slot_addr = (sr['venue_address'] or '').strip()
        if sec_addr and sec_addr != slot_addr:
            cursor.execute('UPDATE calendar_slots SET venue_address = ? WHERE slot_date = ?', (sec_addr, sr['slot_date']))

    conn.commit()
    conn.close()


def normalize_club_key(name: str) -> str:
    """Normalizes club names so e.g. 'Broadway' and 'Broadway BC' match reliably."""
    cleaned = re.sub(r'\s+', ' ', (name or '').strip().lower())
    cleaned = re.sub(r'\s+(bowling\s+club|b\.?c\.?)$', '', cleaned).strip()
    return cleaned


def build_google_maps_url(address: str) -> str:
    """Builds a standard, API-key-free Google Maps search URL for a club/venue address."""
    cleaned = (address or '').strip()
    if not cleaned:
        return ''
    return f"https://www.google.com/maps/search/?api=1&query={quote_plus(cleaned)}"


def get_club_addresses_map(conn) -> dict:
    """Returns a lookup of normalized club keys -> saved club ground address (public venue info only)."""
    rows = conn.execute("SELECT club_name, address FROM club_secretaries WHERE TRIM(COALESCE(address, '')) != ''").fetchall()
    addr_map = {}
    for r in rows:
        addr = (r['address'] or '').strip()
        if not addr:
            continue
        lower = r['club_name'].strip().lower()
        norm = normalize_club_key(r['club_name'])
        addr_map[lower] = addr
        if norm:
            addr_map[norm] = addr
    return addr_map


def resolve_away_address(explicit_address: str, club_name: str, addr_map: dict, prefer_directory: bool = True) -> str:
    """
    Resolves an Away ground address using club_secretaries.address (addr_map) as the single source of truth
    when prefer_directory is True, falling back to explicit_address only if no directory address is stored.
    """
    clean = (explicit_address or '').strip()
    dir_addr = ''
    if club_name and addr_map:
        lower = club_name.strip().lower()
        norm = normalize_club_key(club_name)
        dir_addr = addr_map.get(lower) or (addr_map.get(norm) if norm else '') or ''
    if prefer_directory:
        return dir_addr or clean
    return clean or dir_addr


def sync_club_ground_address_to_records(conn, club_name: str, address: str):
    """Keeps fixtures.venue_address and calendar_slots.venue_address in sync with club_secretaries.address."""
    target_key = normalize_club_key(club_name)
    if not target_key:
        return
    clean_addr = (address or '').strip()[:300]
    cursor = conn.cursor()
    for r in cursor.execute(
        "SELECT id, opponent FROM fixtures WHERE venue = 'Away' AND match_type NOT IN ('Club', 'Club Event')"
    ).fetchall():
        if normalize_club_key(r['opponent']) == target_key:
            cursor.execute('UPDATE fixtures SET venue_address = ? WHERE id = ?', (clean_addr, r['id']))
    for r in cursor.execute(
        "SELECT slot_date, opponent FROM calendar_slots WHERE venue = 'Away' AND match_type NOT IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != ''"
    ).fetchall():
        if normalize_club_key(r['opponent']) == target_key:
            cursor.execute('UPDATE calendar_slots SET venue_address = ? WHERE slot_date = ?', (clean_addr, r['slot_date']))


def get_club_event_only_names(conn) -> set:
    """Returns lowercase names that belong exclusively to Club Events (never opposing clubs)."""
    real_clubs = {t.strip().lower() for t in OPPONENT_TEAMS if t.strip()}
    for r in conn.execute(
        "SELECT DISTINCT opponent FROM fixtures WHERE match_type NOT IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != ''"
    ).fetchall():
        real_clubs.add(r['opponent'].strip().lower())
    event_names = set()
    for r in conn.execute(
        "SELECT DISTINCT opponent AS nm FROM fixtures WHERE match_type IN ('Club', 'Club Event') AND TRIM(COALESCE(opponent, '')) != '' "
        "UNION SELECT DISTINCT event_title AS nm FROM calendar_slots WHERE state = 'Club Event' AND TRIM(COALESCE(event_title, '')) != ''"
    ).fetchall():
        nm = (r['nm'] or '').strip().lower()
        if nm and nm not in real_clubs:
            event_names.add(nm)
    return event_names


def get_club_addresses_list(conn) -> list:
    """Returns sorted list of known teams with public ground address & Maps URL (no personal secretary PII)."""
    ce_names = get_club_event_only_names(conn)
    sec_rows = conn.execute('SELECT club_name, address FROM club_secretaries').fetchall()
    fix_rows = conn.execute(
        "SELECT DISTINCT opponent FROM fixtures WHERE TRIM(COALESCE(opponent, '')) != '' AND match_type NOT IN ('Club', 'Club Event')"
    ).fetchall()
    clubs = {}
    for name in OPPONENT_TEAMS:
        clean = (name or '').strip()
        if clean:
            clubs[clean.lower()] = {'club_name': clean, 'address': ''}
    for r in fix_rows:
        clean = (r['opponent'] or '').strip()
        if clean and clean.lower() not in clubs and clean.lower() not in ce_names:
            clubs[clean.lower()] = {'club_name': clean, 'address': ''}
    for r in sec_rows:
        clean = (r['club_name'] or '').strip()
        if not clean or clean.lower() in ce_names:
            continue
        addr = (r['address'] or '').strip()
        clubs[clean.lower()] = {'club_name': clean, 'address': addr}
    result = []
    for item in sorted(clubs.values(), key=lambda x: x['club_name'].lower()):
        item['maps_url'] = build_google_maps_url(item['address'])
        result.append(item)
    return result


def upsert_club_address_only(conn, club_name: str, address: str):
    """Saves or updates a club's ground address (single source of truth) and syncs Away fixtures/slots."""
    club_name = (club_name or '').strip()[:120]
    if not club_name:
        return
    address = (address or '').strip()[:300]
    cursor = conn.cursor()
    existing = find_club_secretary_row(conn, club_name)
    if existing:
        cursor.execute(
            'UPDATE club_secretaries SET address = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
            (address, existing['id'])
        )
    else:
        cursor.execute(
            'INSERT INTO club_secretaries (club_name, address) VALUES (?, ?)',
            (club_name, address)
        )
    sync_club_ground_address_to_records(conn, club_name, address)


def parse_team_addresses_text(raw_text: str) -> list:
    """
    Parses lines into team detail dicts.
    Supports either:
      - 'Team Name, Full Ground Address' (comma-delimited)
      - 'Team Name | Ground Address | Secretary Name | Email | Phone | Notes' (pipe, tab, or semicolon delimited)
    """
    parsed = []
    for raw_line in (raw_text or '').strip().splitlines():
        line = raw_line.strip()
        if not line or line.startswith('#'):
            continue
        if any(sep in line for sep in ('|', '\t', ';')):
            parts = [p.strip().strip('"').strip("'") for p in re.split(r'[|\t;]', line)]
            if len(parts) < 2:
                continue
            club_name = parts[0][:120]
            if not club_name or club_name.lower() in ('club', 'club name', 'team', 'team name', 'opponent'):
                continue
            parsed.append({
                'club_name': club_name,
                'address': parts[1][:300] if len(parts) > 1 else '',
                'contact_name': parts[2][:120] if len(parts) > 2 else '',
                'contact_email': parts[3][:160] if len(parts) > 3 else '',
                'contact_phone': parts[4][:40] if len(parts) > 4 else '',
                'notes': parts[5][:400] if len(parts) > 5 else '',
            })
        else:
            parts = line.split(',', 1)
            if len(parts) < 2:
                continue
            club_name = parts[0].strip()[:120]
            address = parts[1].strip().strip('"').strip("'")[:300]
            if not club_name or not address:
                continue
            if club_name.lower() in ('club', 'club name', 'team', 'team name', 'opponent'):
                continue
            parsed.append({
                'club_name': club_name,
                'address': address,
                'contact_name': '',
                'contact_email': '',
                'contact_phone': '',
                'notes': '',
            })
    return parsed


def get_club_secretaries(conn) -> list:
    ce_names = get_club_event_only_names(conn)
    rows = conn.execute('''
        SELECT id, club_name, contact_name, contact_email, contact_phone, address, notes, updated_at
        FROM club_secretaries
        ORDER BY club_name COLLATE NOCASE ASC
    ''').fetchall()
    result = []
    for r in rows:
        d = dict(r)
        if (d.get('club_name') or '').strip().lower() in ce_names:
            continue
        d['address'] = (d.get('address') or '').strip()
        d['maps_url'] = build_google_maps_url(d['address'])
        d['has_details'] = bool(d['contact_name'] or d['contact_email'] or d['contact_phone'] or d['address'])
        result.append(d)
    return result


def get_known_club_names(conn) -> list:
    """Returns sorted opposing club names only (excluding Club Events and personal contact info) for dropdowns."""
    ce_names = get_club_event_only_names(conn)
    rows = conn.execute('SELECT club_name FROM club_secretaries').fetchall()
    seen = {}
    for name in list(OPPONENT_TEAMS) + [r['club_name'] for r in rows]:
        clean = (name or '').strip()
        if clean and clean.lower() not in ce_names and clean.lower() not in seen:
            seen[clean.lower()] = clean
    return sorted(seen.values(), key=lambda s: s.lower())


def find_club_secretary_row(conn, club_name: str):
    """Finds an existing club_secretaries row by exact case-insensitive name or normalized club key."""
    clean = (club_name or '').strip()
    if not clean:
        return None
    row = conn.execute(
        'SELECT id, club_name, contact_name, contact_email, contact_phone, address, notes FROM club_secretaries WHERE club_name = ? COLLATE NOCASE',
        (clean,)
    ).fetchone()
    if row:
        return row
    target_key = normalize_club_key(clean)
    if not target_key:
        return None
    for r in conn.execute(
        'SELECT id, club_name, contact_name, contact_email, contact_phone, address, notes FROM club_secretaries'
    ).fetchall():
        if normalize_club_key(r['club_name']) == target_key:
            return r
    return None


def fill_blank_club_secretary_details(conn, club_name: str, contact_name: str, contact_email: str, contact_phone: str, address: str = ''):
    """
    Populates ONLY currently blank fields in club_secretaries for a club.
    Existing non-blank values are strictly preserved and never modified.
    Returns a dict of the final locked/merged values.
    """
    club_name = (club_name or '').strip()[:120]
    sub_name = (contact_name or '').strip()[:120]
    sub_email = (contact_email or '').strip()[:160]
    sub_phone = (contact_phone or '').strip()[:40]
    sub_addr = (address or '').strip()[:300]

    existing = find_club_secretary_row(conn, club_name)
    if existing:
        ex_name = (existing['contact_name'] or '').strip()
        ex_email = (existing['contact_email'] or '').strip()
        ex_phone = (existing['contact_phone'] or '').strip()
        ex_addr = (existing['address'] or '').strip()

        final_name = ex_name if ex_name else sub_name
        final_email = ex_email if ex_email else sub_email
        final_phone = ex_phone if ex_phone else sub_phone
        final_addr = ex_addr if ex_addr else sub_addr

        if (final_name != ex_name) or (final_email != ex_email) or (final_phone != ex_phone) or (final_addr != ex_addr):
            conn.execute('''
                UPDATE club_secretaries
                SET contact_name = ?, contact_email = ?, contact_phone = ?, address = ?, updated_at = CURRENT_TIMESTAMP
                WHERE id = ?
            ''', (final_name, final_email, final_phone, final_addr, existing['id']))
            if final_addr and not ex_addr:
                sync_club_ground_address_to_records(conn, existing['club_name'], final_addr)
        return {
            'contact_name': final_name,
            'contact_email': final_email,
            'contact_phone': final_phone,
            'address': final_addr,
        }

    if club_name and (sub_name or sub_email or sub_phone or sub_addr):
        conn.execute('''
            INSERT INTO club_secretaries (club_name, contact_name, contact_email, contact_phone, address, notes)
            VALUES (?, ?, ?, ?, ?, '')
        ''', (club_name, sub_name, sub_email, sub_phone, sub_addr))
        if sub_addr:
            sync_club_ground_address_to_records(conn, club_name, sub_addr)
    return {
        'contact_name': sub_name,
        'contact_email': sub_email,
        'contact_phone': sub_phone,
        'address': sub_addr,
    }


def upsert_club_secretary(conn, club_name: str, contact_name: str, contact_email: str, contact_phone: str, notes: str = '', address: str = '', overwrite_blank: bool = False):
    """Creates or updates a club fixture secretary record safely with parameterized SQL."""
    club_name = (club_name or '').strip()[:120]
    if not club_name:
        return
    contact_name = (contact_name or '').strip()[:120]
    contact_email = (contact_email or '').strip()[:160]
    contact_phone = (contact_phone or '').strip()[:40]
    address = (address or '').strip()[:300]
    notes = (notes or '').strip()[:400]

    cursor = conn.cursor()
    existing = find_club_secretary_row(conn, club_name)

    if existing:
        if overwrite_blank:
            new_name, new_email, new_phone, new_address, new_notes = contact_name, contact_email, contact_phone, address, notes
        else:
            new_name = contact_name or existing['contact_name']
            new_email = contact_email or existing['contact_email']
            new_phone = contact_phone or existing['contact_phone']
            new_address = address or (existing['address'] or '')
            new_notes = notes or existing['notes']
        cursor.execute('''
            UPDATE club_secretaries
            SET club_name = ?, contact_name = ?, contact_email = ?, contact_phone = ?, address = ?, notes = ?, updated_at = CURRENT_TIMESTAMP
            WHERE id = ?
        ''', (club_name, new_name, new_email, new_phone, new_address, new_notes, existing['id']))
        if overwrite_blank or address:
            sync_club_ground_address_to_records(conn, club_name, new_address)
    else:
        cursor.execute('''
            INSERT INTO club_secretaries (club_name, contact_name, contact_email, contact_phone, address, notes)
            VALUES (?, ?, ?, ?, ?, ?)
        ''', (club_name, contact_name, contact_email, contact_phone, address, notes))
        if address:
            sync_club_ground_address_to_records(conn, club_name, address)


def calculate_points(scores):
    """
    scores = [(h1, a1), (h2, a2), (h3, a3), (h4, a4)]
    Scoring rules:
    - 2 pts for rink win, 1 pt for draw.
    - Aggregate shot bonus: 2 pts for total high shots (1 pt each if tied).
    Total points available across 4 rinks = 10 points.
    """
    home_pts = 0.0
    away_pts = 0.0
    total_home_shots = 0
    total_away_shots = 0

    for h, a in scores:
        total_home_shots += h
        total_away_shots += a
        if h > a:
            home_pts += 2.0
        elif a > h:
            away_pts += 2.0
        else:
            home_pts += 1.0
            away_pts += 1.0

    # Aggregate bonus
    if total_home_shots > total_away_shots:
        home_pts += 2.0
    elif total_away_shots > total_home_shots:
        away_pts += 2.0
    else:
        home_pts += 1.0
        away_pts += 1.0

    return home_pts, away_pts


def parse_fixtures_text(raw_text):
    """
    Parses flexible CSV / delimited text into a list of fixture dicts:
    Columns: Date, Opponent, [Venue], [Match Type]
    Supports comma, semicolon, tab, and pipe delimiters.
    """
    fixtures = []
    lines = raw_text.strip().splitlines()
    for line in lines:
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        parts = [p.strip() for p in re.split(r'[,;\t|]', line) if p.strip()]
        if not parts:
            continue
        if parts[0].lower() in ('date', 'fixture date', 'match date') or 'opponent' in parts[0].lower():
            continue
        if len(parts) >= 2:
            raw_date = parts[0]
            opponent = parts[1]
            venue = parts[2] if len(parts) > 2 else 'Home'
            match_type = parts[3] if len(parts) > 3 else 'NCL'

            if venue.lower() in ('a', 'away', 'opp', 'at'):
                venue = 'Away'
            else:
                venue = 'Home'

            if match_type.lower() in ('c', 'ce', 'club', 'club event', 'event'):
                match_type = 'Club Event'
            elif match_type.lower() in ('f', 'friendly', 'friendlies', 'fr'):
                match_type = 'Friendly'
            else:
                match_type = 'NCL'

            dm_match = re.match(r'^(\d{1,2})[/.-](\d{1,2})[/.-](\d{2,4})$', raw_date)
            if dm_match:
                d, m, y = dm_match.groups()
                if len(y) == 2:
                    y = '20' + y
                formatted_date = f"{int(y):04d}-{int(m):02d}-{int(d):02d}"
            else:
                formatted_date = raw_date

            venue_address = ', '.join(parts[4:]).strip()[:300] if len(parts) > 4 else ''

            fixtures.append({
                'fixture_date': formatted_date,
                'opponent': opponent,
                'venue': venue,
                'match_type': match_type,
                'venue_address': venue_address if venue == 'Away' else '',
            })
    return fixtures


def normalize_match_date(raw_date: str) -> str:
    """Normalizes DD/MM/YYYY, DD-MM-YYYY, or YYYY-MM-DD into ISO YYYY-MM-DD when possible."""
    raw = (raw_date or '').strip()
    if not raw:
        return ''
    if re.match(r'^\d{4}-\d{2}-\d{2}$', raw):
        return raw
    dm_match = re.match(r'^(\d{1,2})[/.-](\d{1,2})[/.-](\d{2,4})$', raw)
    if dm_match:
        d, m, y = dm_match.groups()
        if len(y) == 2:
            y = '20' + y
        try:
            dt = date(int(y), int(m), int(d))
            return dt.isoformat()
        except ValueError:
            return raw
    return raw


def _parse_optional_int(val):
    s = (val or '').strip()
    if not s:
        return None
    try:
        return int(float(s))
    except ValueError:
        return None


def _parse_optional_float(val):
    s = (val or '').strip()
    if not s:
        return None
    try:
        return float(s)
    except ValueError:
        return None


def compute_historical_outcome(nw_shots, opp_shots, nw_pts, opp_pts, explicit_outcome=''):
    exp = (explicit_outcome or '').strip().upper()
    if exp in ('W', 'WIN', 'WON'):
        return 'WON'
    if exp in ('L', 'LOSS', 'LOST'):
        return 'LOST'
    if exp in ('D', 'DRAW', 'DRAWN', 'TIE', 'TIED'):
        return 'DRAW'
    if nw_pts is not None and opp_pts is not None:
        if nw_pts > opp_pts:
            return 'WON'
        if opp_pts > nw_pts:
            return 'LOST'
        return 'DRAW'
    if nw_shots is not None and opp_shots is not None:
        if nw_shots > opp_shots:
            return 'WON'
        if opp_shots > nw_shots:
            return 'LOST'
        return 'DRAW'
    return ''


def parse_historical_results_text(raw_text: str):
    """
    Parses flexible CSV / delimited text into historical result dicts.
    Supported column layouts:
      - Date, Opponent, Venue, Competition, Northwick Shots, Opponent Shots, [NW Pts], [Opp Pts], [Notes]
      - Date, Opponent, Venue, Competition, 74-68, [8-2], [Notes]
      - Date, Opponent, Venue, 74-68, [Notes]
    Supports comma, semicolon, tab, and pipe delimiters.
    """
    results = []
    for raw_line in (raw_text or '').strip().splitlines():
        line = raw_line.strip()
        if not line or line.startswith('#'):
            continue
        parts = [p.strip() for p in re.split(r'[,;\t|]', line)]
        while parts and parts[-1] == '':
            parts.pop()
        if len(parts) < 3:
            continue
        first_low = parts[0].lower()
        if first_low in ('date', 'match date', 'fixture date', 'season') or 'opponent' in first_low:
            continue

        match_date = normalize_match_date(parts[0])
        opponent = parts[1].strip()[:120]
        if not match_date or not opponent:
            continue

        venue_raw = parts[2].strip().lower() if len(parts) > 2 else 'home'
        venue = 'Away' if venue_raw in ('a', 'away', 'opp', 'at') else 'Home'

        # Check if parts[3] is a competition or directly a score like "74-68"
        idx = 3
        match_type = 'NCL'
        if idx < len(parts):
            cand = parts[idx].strip().lower()
            if cand in ('ncl', 'league', 'ncl league', 'l'):
                match_type = 'NCL'
                idx += 1
            elif cand in ('f', 'friendly', 'friendlies', 'fr'):
                match_type = 'Friendly'
                idx += 1
            elif cand in ('c', 'ce', 'club', 'club event', 'comp', 'competition'):
                match_type = 'Club Event'
                idx += 1

        nw_shots = None
        opp_shots = None
        nw_pts = None
        opp_pts = None
        explicit_outcome = ''
        notes_parts = []

        score_pair_re = re.compile(r'^(\d+(?:\.\d+)?)\s*[-–:]\s*(\d+(?:\.\d+)?)$')

        # Parse shots
        if idx < len(parts):
            m_pair = score_pair_re.match(parts[idx])
            if m_pair:
                nw_shots = int(float(m_pair.group(1)))
                opp_shots = int(float(m_pair.group(2)))
                idx += 1
            elif _parse_optional_int(parts[idx]) is not None and idx + 1 < len(parts) and _parse_optional_int(parts[idx + 1]) is not None:
                nw_shots = _parse_optional_int(parts[idx])
                opp_shots = _parse_optional_int(parts[idx + 1])
                idx += 2

        # Parse optional points (either "8-2" or two numeric columns)
        if idx < len(parts):
            m_pts = score_pair_re.match(parts[idx])
            if m_pts:
                nw_pts = float(m_pts.group(1))
                opp_pts = float(m_pts.group(2))
                idx += 1
            elif _parse_optional_float(parts[idx]) is not None and idx + 1 < len(parts) and _parse_optional_float(parts[idx + 1]) is not None:
                nw_pts = _parse_optional_float(parts[idx])
                opp_pts = _parse_optional_float(parts[idx + 1])
                idx += 2

        # Optional explicit outcome token and/or notes
        while idx < len(parts):
            tok = parts[idx].strip()
            if tok:
                if not explicit_outcome and tok.upper() in ('W', 'WIN', 'WON', 'L', 'LOSS', 'LOST', 'D', 'DRAW', 'DRAWN'):
                    explicit_outcome = tok
                else:
                    notes_parts.append(tok)
            idx += 1

        outcome = compute_historical_outcome(nw_shots, opp_shots, nw_pts, opp_pts, explicit_outcome)
        # Require at least shots, points, or explicit outcome so garbage lines are skipped
        if nw_shots is None and nw_pts is None and not outcome:
            continue

        results.append({
            'match_date': match_date,
            'opponent': opponent,
            'venue': venue,
            'match_type': match_type,
            'northwick_shots': nw_shots,
            'opponent_shots': opp_shots,
            'northwick_points': nw_pts,
            'opponent_points': opp_pts,
            'outcome': outcome or 'DRAW',
            'notes': ', '.join(notes_parts)[:300],
        })
    return results


def _fmt_pts_val(val):
    if val is None:
        return ''
    fval = float(val)
    return int(fval) if fval.is_integer() else fval


def get_historical_results(conn):
    rows = conn.execute('''
        SELECT id, match_date, opponent, venue, match_type,
               northwick_shots, opponent_shots, northwick_points, opponent_points,
               outcome, notes
        FROM historical_results
        ORDER BY match_date DESC, id DESC
    ''').fetchall()
    out = []
    for r in rows:
        d = dict(r)
        outcome = d.get('outcome') or compute_historical_outcome(
            d.get('northwick_shots'), d.get('opponent_shots'),
            d.get('northwick_points'), d.get('opponent_points')
        )
        d['outcome'] = outcome or 'DRAW'
        if d['outcome'] == 'WON':
            d['result_class'] = 'outcome-win'
        elif d['outcome'] == 'LOST':
            d['result_class'] = 'outcome-loss'
        else:
            d['result_class'] = 'outcome-draw'
        d['nw_pts_disp'] = _fmt_pts_val(d.get('northwick_points'))
        d['opp_pts_disp'] = _fmt_pts_val(d.get('opponent_points'))
        if d.get('northwick_shots') is not None and d.get('opponent_shots') is not None:
            d['shot_diff'] = int(d['northwick_shots']) - int(d['opponent_shots'])
        else:
            d['shot_diff'] = None
        out.append(d)
    return out


def get_head_to_head_history(conn, opponent: str, exclude_match_id=None):
    """
    Combines recorded matches (excluding exclude_match_id) and imported historical_results
    against the given opponent (matched via normalize_club_key).
    """
    target_key = normalize_club_key(opponent)
    combined = []
    seen_keys = set()

    # 1. Recorded matches from Score Tracker
    match_rows = conn.execute(
        'SELECT * FROM matches ORDER BY match_date DESC, id DESC'
    ).fetchall()
    for m in match_rows:
        if exclude_match_id is not None and m['id'] == exclude_match_id:
            continue
        if normalize_club_key(m['opponent']) != target_key:
            continue
        agg_h = int(m['rink1_home'] + m['rink2_home'] + m['rink3_home'] + m['rink4_home'])
        agg_a = int(m['rink1_away'] + m['rink2_away'] + m['rink3_away'] + m['rink4_away'])
        hp = float(m['home_points'])
        ap = float(m['away_points'])
        outcome = compute_historical_outcome(agg_h, agg_a, hp, ap)
        venue = m['venue'] if 'venue' in m.keys() and m['venue'] else 'Home'
        mtype = m['match_type'] if 'match_type' in m.keys() and m['match_type'] else 'NCL'
        dedup_key = (m['match_date'], target_key, venue.lower())
        seen_keys.add(dedup_key)
        combined.append({
            'source': 'scorecard',
            'record_id': m['id'],
            'match_date': m['match_date'],
            'opponent': m['opponent'],
            'venue': venue,
            'match_type': mtype,
            'northwick_shots': agg_h,
            'opponent_shots': agg_a,
            'shot_diff': agg_h - agg_a,
            'nw_pts_disp': _fmt_pts_val(hp),
            'opp_pts_disp': _fmt_pts_val(ap),
            'has_points': True,
            'outcome': outcome,
            'result_class': 'outcome-win' if outcome == 'WON' else ('outcome-loss' if outcome == 'LOST' else 'outcome-draw'),
            'notes': '',
        })

    # 2. Imported historical results
    hist_rows = conn.execute(
        'SELECT * FROM historical_results ORDER BY match_date DESC, id DESC'
    ).fetchall()
    for h in hist_rows:
        if normalize_club_key(h['opponent']) != target_key:
            continue
        venue = h['venue'] or 'Home'
        dedup_key = (h['match_date'], target_key, venue.lower())
        if dedup_key in seen_keys:
            continue
        nw_s = h['northwick_shots']
        opp_s = h['opponent_shots']
        nw_p = h['northwick_points']
        opp_p = h['opponent_points']
        outcome = h['outcome'] or compute_historical_outcome(nw_s, opp_s, nw_p, opp_p) or 'DRAW'
        combined.append({
            'source': 'historical',
            'record_id': h['id'],
            'match_date': h['match_date'],
            'opponent': h['opponent'],
            'venue': venue,
            'match_type': h['match_type'] or 'NCL',
            'northwick_shots': nw_s,
            'opponent_shots': opp_s,
            'shot_diff': (int(nw_s) - int(opp_s)) if (nw_s is not None and opp_s is not None) else None,
            'nw_pts_disp': _fmt_pts_val(nw_p),
            'opp_pts_disp': _fmt_pts_val(opp_p),
            'has_points': (nw_p is not None and opp_p is not None),
            'outcome': outcome,
            'result_class': 'outcome-win' if outcome == 'WON' else ('outcome-loss' if outcome == 'LOST' else 'outcome-draw'),
            'notes': h['notes'] or '',
        })

    combined.sort(key=lambda r: (r['match_date'] or '', r['record_id']), reverse=True)

    wins = sum(1 for r in combined if r['outcome'] == 'WON')
    draws = sum(1 for r in combined if r['outcome'] == 'DRAW')
    losses = sum(1 for r in combined if r['outcome'] == 'LOST')
    shots_rows = [r for r in combined if r['northwick_shots'] is not None and r['opponent_shots'] is not None]
    shots_for = sum(int(r['northwick_shots']) for r in shots_rows)
    shots_against = sum(int(r['opponent_shots']) for r in shots_rows)

    return {
        'records': combined,
        'played': len(combined),
        'wins': wins,
        'draws': draws,
        'losses': losses,
        'has_shots': len(shots_rows) > 0,
        'shots_for': shots_for,
        'shots_against': shots_against,
        'shot_diff': shots_for - shots_against,
    }


def normalize_bowling_format(value: str, match_type: str = '') -> str:
    """Normalizes match bowling format to a supported option (defaulting to '4x Triples'; empty for Club Events)."""
    if match_type in ('Club', 'Club Event'):
        return ''
    val = (value or '').strip()
    if val in BOWLING_FORMATS:
        return val
    return DEFAULT_BOWLING_FORMAT


def normalize_fixture_status(value: str) -> str:
    """Normalizes fixture status to a supported option ('In Progress' or 'Confirmed')."""
    val = (value or '').strip()
    if val in FIXTURE_STATUSES:
        return val
    return DEFAULT_FIXTURE_STATUS


def get_fixture_detail(conn, fixture_id: int):
    """Fetches a single fixture with linked scorecard, calendar metadata, event notes, and Maps info."""
    row = conn.execute('''
        SELECT
            f.id as fixture_id,
            f.fixture_date,
            f.opponent,
            f.venue,
            f.match_type,
            f.start_time,
            f.format_rinks,
            f.bowling_format,
            f.fixture_status,
            f.calendar_date,
            f.venue_address,
            f.notes,
            m.id as match_id,
            m.rink1_home, m.rink1_away,
            m.rink2_home, m.rink2_away,
            m.rink3_home, m.rink3_away,
            m.rink4_home, m.rink4_away,
            m.home_points, m.away_points,
            cs.public_notes as cal_public_notes,
            cs.start_time as cal_start_time,
            cs.format_rinks as cal_format_rinks,
            cs.bowling_format as cal_bowling_format,
            cs.venue_address as cal_venue_address
        FROM fixtures f
        LEFT JOIN matches m ON (f.match_id = m.id OR (f.fixture_date = m.match_date AND f.opponent = m.opponent))
        LEFT JOIN calendar_slots cs ON (cs.fixture_id = f.id OR (f.calendar_date != '' AND cs.slot_date = f.calendar_date))
        WHERE f.id = ?
        LIMIT 1
    ''', (fixture_id,)).fetchone()
    if not row:
        return None

    d = dict(row)
    addr_map = get_club_addresses_map(conn)
    if d.get('match_type') == 'Club':
        d['match_type'] = 'Club Event'
    if not d.get('start_time') and d.get('cal_start_time'):
        d['start_time'] = d['cal_start_time']
    raw_bf = (d.get('bowling_format') or '').strip() or (d.get('cal_bowling_format') or '').strip()
    d['bowling_format'] = normalize_bowling_format(raw_bf, d.get('match_type', ''))
    d['fixture_status'] = normalize_fixture_status(d.get('fixture_status', ''))
    d['display_notes'] = ((d.get('notes') or '').strip() or (d.get('cal_public_notes') or '').strip())

    # Pretty date formatting
    try:
        dt = date.fromisoformat(d['fixture_date'])
        d['pretty_date'] = dt.strftime('%A, %d %B %Y')
    except Exception:
        d['pretty_date'] = d['fixture_date']

    if d.get('venue') == 'Away':
        raw_addr = d.get('venue_address') or d.get('cal_venue_address') or ''
        is_club_event = d.get('match_type') in ('Club', 'Club Event')
        resolved_addr = resolve_away_address(raw_addr, d.get('opponent', ''), addr_map, prefer_directory=(not is_club_event))
        d['venue_address'] = resolved_addr
        d['maps_url'] = build_google_maps_url(resolved_addr)
    else:
        d['venue_address'] = 'At Home'
        d['maps_url'] = ''

    has_played = d['match_id'] is not None
    d['is_played'] = has_played
    if has_played:
        d['agg_home'] = int(d['rink1_home'] + d['rink2_home'] + d['rink3_home'] + d['rink4_home'])
        d['agg_away'] = int(d['rink1_away'] + d['rink2_away'] + d['rink3_away'] + d['rink4_away'])
        d['agg_diff'] = d['agg_home'] - d['agg_away']
        hp = float(d['home_points'] or 0)
        ap = float(d['away_points'] or 0)
        if hp > ap:
            d['result'] = 'WON'
            d['result_class'] = 'outcome-win'
        elif ap > hp:
            d['result'] = 'LOST'
            d['result_class'] = 'outcome-loss'
        else:
            d['result'] = 'DRAW'
            d['result_class'] = 'outcome-draw'
        d['hp_disp'] = _fmt_pts_val(hp)
        d['ap_disp'] = _fmt_pts_val(ap)
    else:
        d['result'] = 'SCHEDULED'
        d['result_class'] = 'outcome-scheduled'
    return d


def get_opponent_season_fixtures(conn, opponent_name: str):
    """Returns all active-season non-Club-Event fixtures against the given opponent, ordered by date."""
    target_key = normalize_club_key(opponent_name)
    target_low = (opponent_name or '').strip().lower()
    if not target_low:
        return []
    all_fix = get_fixtures_with_results(conn)
    matched = []
    for f in all_fix:
        if f.get('match_type') in ('Club', 'Club Event'):
            continue
        opp = (f.get('opponent') or '').strip()
        if not opp:
            continue
        opp_key = normalize_club_key(opp)
        if (target_key and opp_key == target_key) or opp.lower() == target_low:
            item = dict(f)
            item['pretty_date'] = format_pretty_date(item['fixture_date'])
            item['short_date'] = format_short_date(item['fixture_date'])
            matched.append(item)
    return matched


def get_season_stats(conn):
    all_matches = conn.execute('SELECT * FROM matches WHERE COALESCE(archived, 0) = 0').fetchall()
    total_played = len(all_matches)
    ncl_played = 0
    friendly_played = 0
    ncl_wins = 0
    ncl_draws = 0
    ncl_losses = 0
    friendly_wins = 0
    friendly_draws = 0
    friendly_losses = 0
    ncl_home_pts = 0.0
    ncl_away_pts = 0.0
    ncl_shots_for = 0
    ncl_shots_against = 0
    total_home_pts = 0.0
    total_away_pts = 0.0
    total_home_shots = 0
    total_away_shots = 0
    wins = 0
    draws = 0
    losses = 0

    for m in all_matches:
        h_pts = float(m['home_points'])
        a_pts = float(m['away_points'])
        total_home_pts += h_pts
        total_away_pts += a_pts

        m_shots_home = m['rink1_home'] + m['rink2_home'] + m['rink3_home'] + m['rink4_home']
        m_shots_away = m['rink1_away'] + m['rink2_away'] + m['rink3_away'] + m['rink4_away']
        total_home_shots += m_shots_home
        total_away_shots += m_shots_away

        m_type = m['match_type'] if 'match_type' in m.keys() and m['match_type'] else 'NCL'
        is_ncl = (m_type == 'NCL')
        if is_ncl:
            ncl_played += 1
            ncl_home_pts += h_pts
            ncl_away_pts += a_pts
            ncl_shots_for += m_shots_home
            ncl_shots_against += m_shots_away
        else:
            friendly_played += 1

        if h_pts > a_pts:
            wins += 1
            if is_ncl:
                ncl_wins += 1
            else:
                friendly_wins += 1
        elif h_pts < a_pts:
            losses += 1
            if is_ncl:
                ncl_losses += 1
            else:
                friendly_losses += 1
        else:
            draws += 1
            if is_ncl:
                ncl_draws += 1
            else:
                friendly_draws += 1

    return {
        'played': total_played,
        'ncl_played': ncl_played,
        'friendly_played': friendly_played,
        'ncl_wins': ncl_wins,
        'ncl_draws': ncl_draws,
        'ncl_losses': ncl_losses,
        'friendly_wins': friendly_wins,
        'friendly_draws': friendly_draws,
        'friendly_losses': friendly_losses,
        'ncl_home_pts': int(ncl_home_pts) if ncl_home_pts.is_integer() else ncl_home_pts,
        'ncl_away_pts': int(ncl_away_pts) if ncl_away_pts.is_integer() else ncl_away_pts,
        'ncl_shots_for': ncl_shots_for,
        'ncl_shots_against': ncl_shots_against,
        'home_pts': int(total_home_pts) if total_home_pts.is_integer() else total_home_pts,
        'away_pts': int(total_away_pts) if total_away_pts.is_integer() else total_away_pts,
        'home_shots': total_home_shots,
        'away_shots': total_away_shots,
        'shot_diff': total_home_shots - total_away_shots,
        'wins': wins,
        'draws': draws,
        'losses': losses,
    }


def get_fixtures_with_results(conn):
    """
    Returns fixtures ordered by date, joined with any corresponding match record and calendar notes.
    """
    addr_map = get_club_addresses_map(conn)
    query = '''
        SELECT
            f.id as fixture_id,
            f.fixture_date,
            f.opponent,
            f.venue,
            f.match_type,
            f.start_time,
            f.format_rinks,
            f.bowling_format,
            f.fixture_status,
            f.calendar_date,
            f.venue_address,
            f.notes,
            cs.public_notes as cal_public_notes,
            cs.bowling_format as cal_bowling_format,
            m.id as match_id,
            m.home_points,
            m.away_points,
            m.rink1_home, m.rink1_away,
            m.rink2_home, m.rink2_away,
            m.rink3_home, m.rink3_away,
            m.rink4_home, m.rink4_away,
            (m.rink1_home + m.rink2_home + m.rink3_home + m.rink4_home) as agg_home,
            (m.rink1_away + m.rink2_away + m.rink3_away + m.rink4_away) as agg_away
        FROM fixtures f
        LEFT JOIN matches m ON (f.match_id = m.id OR (f.fixture_date = m.match_date AND f.opponent = m.opponent))
        LEFT JOIN calendar_slots cs ON (cs.fixture_id = f.id OR (f.calendar_date != '' AND cs.slot_date = f.calendar_date))
        WHERE COALESCE(f.archived, 0) = 0
        ORDER BY f.fixture_date ASC, f.id ASC
    '''
    rows = conn.execute(query).fetchall()

    fixtures_list = []
    seen_fids = set()
    for r in rows:
        d = dict(r)
        if d['fixture_id'] in seen_fids:
            continue
        seen_fids.add(d['fixture_id'])
        if d.get('match_type') == 'Club':
            d['match_type'] = 'Club Event'
        raw_bf = (d.get('bowling_format') or '').strip() or (d.get('cal_bowling_format') or '').strip()
        d['bowling_format'] = normalize_bowling_format(raw_bf, d.get('match_type', ''))
        d['fixture_status'] = normalize_fixture_status(d.get('fixture_status', ''))
        d['display_notes'] = ((d.get('notes') or '').strip() or (d.get('cal_public_notes') or '').strip())
        if d.get('venue') == 'Away':
            is_club_event = d.get('match_type') in ('Club', 'Club Event')
            resolved_addr = resolve_away_address(d.get('venue_address', ''), d.get('opponent', ''), addr_map, prefer_directory=(not is_club_event))
            d['venue_address'] = resolved_addr
            d['maps_url'] = build_google_maps_url(resolved_addr)
        else:
            d['venue_address'] = 'At Home'
            d['maps_url'] = ''

        has_played = d['match_id'] is not None
        d['is_played'] = has_played
        if has_played:
            hp = float(d['home_points'] or 0)
            ap = float(d['away_points'] or 0)
            if hp > ap:
                d['result'] = 'WON'
                d['result_class'] = 'outcome-win'
            elif ap > hp:
                d['result'] = 'LOST'
                d['result_class'] = 'outcome-loss'
            else:
                d['result'] = 'DRAW'
                d['result_class'] = 'outcome-draw'
            d['hp_disp'] = int(hp) if hp.is_integer() else hp
            d['ap_disp'] = int(ap) if ap.is_integer() else ap
        else:
            d['result'] = 'SCHEDULED'
            d['result_class'] = 'outcome-scheduled'
        fixtures_list.append(d)
    return fixtures_list


def get_unconfirmed_and_unbooked_data(conn, fixtures, cal_data=None):
    """
    Secretary-only helper returning:
      - unconfirmed_fixtures: active non-Club-Event fixtures whose fixture_status != 'Confirmed'
      - clubs_without_fixtures: known clubs with 0 active-season fixtures, enriched with secretary details
    """
    unconfirmed_fixtures = []
    booked_keys = set()
    booked_low = set()

    for f in fixtures:
        if f.get('match_type') in ('Club', 'Club Event'):
            continue
        opp = (f.get('opponent') or '').strip()
        if opp:
            k = normalize_club_key(opp)
            if k:
                booked_keys.add(k)
            booked_low.add(opp.lower())
        if normalize_fixture_status(f.get('fixture_status', '')) != 'Confirmed':
            item = dict(f)
            item['pretty_date'] = format_pretty_date(item['fixture_date'])
            item['short_date'] = format_short_date(item['fixture_date'])
            unconfirmed_fixtures.append(item)

    # Map pending calendar requests by club key so Secretary sees if a club already requested a slot
    pending_by_key = {}
    pending_by_low = {}
    pending_list = (cal_data or {}).get('pending_requests', []) if isinstance(cal_data, dict) else []
    for req in pending_list:
        vc = (req.get('visiting_club') or '').strip()
        if not vc:
            continue
        vk = normalize_club_key(vc)
        label = req.get('pretty_date') or req.get('slot_date') or ''
        if vk and vk not in pending_by_key:
            pending_by_key[vk] = label
        if vc.lower() not in pending_by_low:
            pending_by_low[vc.lower()] = label

    sec_rows = get_club_secretaries(conn)
    sec_by_key = {}
    sec_by_low = {}
    for s in sec_rows:
        cname = (s.get('club_name') or '').strip()
        if not cname:
            continue
        ck = normalize_club_key(cname)
        if ck and ck not in sec_by_key:
            sec_by_key[ck] = s
        if cname.lower() not in sec_by_low:
            sec_by_low[cname.lower()] = s

    clubs_without_fixtures = []
    seen_club_keys = set()
    for club_name in get_known_club_names(conn):
        cname = (club_name or '').strip()
        if not cname:
            continue
        ck = normalize_club_key(cname)
        clow = cname.lower()
        dedup_id = ck or clow
        if dedup_id in seen_club_keys:
            continue
        seen_club_keys.add(dedup_id)
        if (ck and ck in booked_keys) or clow in booked_low:
            continue
        s = sec_by_key.get(ck) or sec_by_low.get(clow) or {}
        pending_date = pending_by_key.get(ck) or pending_by_low.get(clow) or ''
        clubs_without_fixtures.append({
            'club_name': cname,
            'secretary_id': s.get('id', ''),
            'contact_name': s.get('contact_name', '') or '',
            'contact_email': s.get('contact_email', '') or '',
            'contact_phone': s.get('contact_phone', '') or '',
            'address': s.get('address', '') or '',
            'pending_date': pending_date,
        })

    clubs_without_fixtures.sort(key=lambda c: c['club_name'].lower())
    return unconfirmed_fixtures, clubs_without_fixtures


def infer_match_type(format_rinks: str, explicit_type: str = '') -> str:
    if explicit_type in ('Club', 'Club Event'):
        return 'Club Event'
    if explicit_type in ('NCL', 'Friendly'):
        return explicit_type
    if format_rinks:
        fl = format_rinks.lower()
        if 'club' in fl:
            return 'Club Event'
        if 'ncl' in fl or 'league' in fl:
            return 'NCL'
    return 'Friendly'


def sync_confirmed_slot_to_fixtures(conn, slot_date: str, opponent: str, venue: str, match_type: str, start_time: str = '', format_rinks: str = '', venue_address: str = '', notes: str = '', bowling_format: str = DEFAULT_BOWLING_FORMAT):
    """
    Ensures a Confirmed fixture or Club Event calendar slot has a linked record in the fixtures table.
    """
    cursor = conn.cursor()
    slot = cursor.execute('SELECT fixture_id, match_id FROM calendar_slots WHERE slot_date = ?', (slot_date,)).fetchone()
    norm_venue = 'Away' if venue == 'Away' else 'Home'
    if match_type in ('Club', 'Club Event'):
        norm_type = 'Club Event'
    elif match_type in ('NCL', 'Friendly'):
        norm_type = match_type
    else:
        norm_type = 'Friendly'
    norm_bf = normalize_bowling_format(bowling_format, norm_type)
    norm_addr = (venue_address or '').strip()[:300] if norm_venue == 'Away' else ''
    norm_notes = (notes or '').strip()[:500]

    existing_fixture_id = slot['fixture_id'] if slot else None
    if existing_fixture_id:
        existing_row = cursor.execute('SELECT id FROM fixtures WHERE id = ?', (existing_fixture_id,)).fetchone()
        if existing_row:
            cursor.execute('''
                UPDATE fixtures
                SET fixture_date = ?, opponent = ?, venue = ?, match_type = ?, start_time = ?, format_rinks = ?, bowling_format = ?, calendar_date = ?, venue_address = ?, notes = ?
                WHERE id = ?
            ''', (slot_date, opponent, norm_venue, norm_type, start_time, format_rinks, norm_bf, slot_date, norm_addr, norm_notes, existing_fixture_id))
            return existing_fixture_id

    # Check if an identical active fixture already exists
    matched_fix = cursor.execute(
        'SELECT id FROM fixtures WHERE COALESCE(archived, 0) = 0 AND (calendar_date = ? OR (fixture_date = ? AND opponent = ?))',
        (slot_date, slot_date, opponent)
    ).fetchone()
    if matched_fix:
        fid = matched_fix['id']
        cursor.execute('''
            UPDATE fixtures
            SET opponent = ?, venue = ?, match_type = ?, start_time = ?, format_rinks = ?, bowling_format = ?, calendar_date = ?, venue_address = ?, notes = ?
            WHERE id = ?
        ''', (opponent, norm_venue, norm_type, start_time, format_rinks, norm_bf, slot_date, norm_addr, norm_notes, fid))
    else:
        cursor.execute('''
            INSERT INTO fixtures (fixture_date, opponent, venue, match_type, start_time, format_rinks, bowling_format, calendar_date, venue_address, notes)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ''', (slot_date, opponent, norm_venue, norm_type, start_time, format_rinks, norm_bf, slot_date, norm_addr, norm_notes))
        fid = cursor.lastrowid

    cursor.execute('UPDATE calendar_slots SET fixture_id = ? WHERE slot_date = ?', (fid, slot_date))
    return fid


def unlink_unplayed_fixture_for_slot(conn, slot_date: str):
    """Removes a calendar-linked fixture only if it has not been played/scored yet."""
    cursor = conn.cursor()
    slot = cursor.execute('SELECT fixture_id FROM calendar_slots WHERE slot_date = ?', (slot_date,)).fetchone()
    if slot and slot['fixture_id']:
        fix = cursor.execute('SELECT id, match_id FROM fixtures WHERE id = ?', (slot['fixture_id'],)).fetchone()
        if fix and not fix['match_id']:
            cursor.execute('DELETE FROM fixtures WHERE id = ?', (fix['id'],))
        cursor.execute('UPDATE calendar_slots SET fixture_id = NULL WHERE slot_date = ?', (slot_date,))


def format_pretty_date(iso_str: str) -> str:
    try:
        dt = date.fromisoformat(iso_str)
        return f"{DAY_FULL_NAMES[dt.weekday()]}, {dt.day} {dt.strftime('%B %Y')}"
    except Exception:
        return iso_str


def format_short_date(iso_str: str) -> str:
    try:
        dt = date.fromisoformat(iso_str)
        return f"{dt.day} {dt.strftime('%b')}"
    except Exception:
        return iso_str


def get_calendar_2027_data(conn, month_filter: str, dow_filter: str, state_filter: str, secretary_mode: bool, season_year=None):
    """
    Loads all active-season slots, computes summary counts across target match days (and custom slots),
    applies user filters, and builds both monthly grouped lists and Mon-Sun calendar grid weeks.
    """
    active_year = int(season_year) if season_year is not None else get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    month_names_map = get_month_names(active_year)
    range_label = get_season_range_label(active_year)

    addr_map = get_club_addresses_map(conn)
    query = '''
        SELECT
            s.*,
            r.id AS req_id,
            r.visiting_club AS req_club,
            r.contact_name AS req_contact,
            r.contact_email AS req_email,
            r.contact_phone AS req_phone,
            r.preferred_venue AS req_venue,
            r.venue_address AS req_address,
            r.format_rinks AS req_format,
            r.bowling_format AS req_bowling_format,
            r.proposed_time AS req_time,
            r.notes AS req_notes,
            r.created_at AS req_created_at,
            m.id AS linked_match_id,
            m.home_points AS match_home_pts,
            m.away_points AS match_away_pts,
            (m.rink1_home + m.rink2_home + m.rink3_home + m.rink4_home) AS match_agg_home,
            (m.rink1_away + m.rink2_away + m.rink3_away + m.rink4_away) AS match_agg_away
        FROM calendar_slots s
        LEFT JOIN fixture_requests r ON s.active_request_id = r.id AND r.status = 'Pending'
        LEFT JOIN matches m ON (
            s.match_id = m.id
            OR (s.state = 'Confirmed' AND s.opponent != '' AND m.match_date = s.slot_date AND m.opponent = s.opponent)
        )
        WHERE s.slot_date >= ? AND s.slot_date <= ?
        ORDER BY s.slot_date ASC
    '''
    rows = conn.execute(query, (season_start.isoformat(), season_end.isoformat())).fetchall()

    all_slots = []
    slot_map = {}

    # Counts across target days + any non-target days that have active non-default states
    counts = {
        'available': 0,
        'pending': 0,
        'confirmed': 0,
        'club_event': 0,
        'blocked_custom': 0,
        'target_total': 0,
    }

    for r in rows:
        s = dict(r)
        dt = date.fromisoformat(s['slot_date'])
        s['month_num'] = dt.month
        s['day_num'] = dt.day
        s['weekday_idx'] = dt.weekday()
        s['pretty_date'] = format_pretty_date(s['slot_date'])
        s['short_date'] = format_short_date(s['slot_date'])
        s['bowling_format'] = normalize_bowling_format(s.get('bowling_format', ''), s.get('match_type', ''))
        req_comp = s.get('req_format') or ''
        s['req_bowling_format'] = normalize_bowling_format(s.get('req_bowling_format', ''), req_comp)
        vis_flag = int(s['is_visible']) if s.get('is_visible') is not None else 1
        s['is_visible'] = vis_flag
        s['is_default_non_match'] = (
            s['is_target_day'] == 0
            and vis_flag == 0
            and s['state'] == 'Available'
            and not (s['public_notes'] or '').strip()
            and not (s['internal_notes'] or '').strip()
        )

        # Resolve away venue address & Google Maps link (club_secretaries.address is single source of truth)
        if s['state'] == 'Confirmed' and s.get('venue') == 'Away':
            is_ce = s.get('match_type') in ('Club', 'Club Event')
            resolved_addr = resolve_away_address(s.get('venue_address', ''), s.get('opponent', ''), addr_map, prefer_directory=(not is_ce))
            s['display_address'] = resolved_addr
            s['maps_url'] = build_google_maps_url(resolved_addr)
        elif s['state'] == 'Pending Request' and (s.get('req_venue') == 'Away' or s.get('venue') == 'Away'):
            club_for_addr = s.get('req_club') or s.get('opponent') or ''
            raw_addr = s.get('req_address') or s.get('venue_address') or ''
            resolved_addr = resolve_away_address(raw_addr, club_for_addr, addr_map, prefer_directory=True)
            s['display_address'] = resolved_addr
            s['maps_url'] = build_google_maps_url(resolved_addr)
        else:
            s['display_address'] = ''
            s['maps_url'] = ''

        # Match result linkage for confirmed slots
        if s['linked_match_id'] is not None:
            hp = float(s['match_home_pts'] or 0)
            ap = float(s['match_away_pts'] or 0)
            s['is_played'] = True
            s['hp_disp'] = int(hp) if hp.is_integer() else hp
            s['ap_disp'] = int(ap) if ap.is_integer() else ap
            if hp > ap:
                s['match_result'] = 'WON'
                s['match_result_class'] = 'outcome-win'
            elif ap > hp:
                s['match_result'] = 'LOST'
                s['match_result_class'] = 'outcome-loss'
            else:
                s['match_result'] = 'DRAW'
                s['match_result_class'] = 'outcome-draw'
        else:
            s['is_played'] = False
            s['match_result'] = ''
            s['match_result_class'] = ''

        # Strip sensitive fields when NOT in secretary mode (defense in depth)
        if not secretary_mode:
            s['internal_notes'] = ''
            s['req_contact'] = ''
            s['req_email'] = ''
            s['req_phone'] = ''
            s['req_notes'] = ''

        if s['is_target_day']:
            counts['target_total'] += 1
        if s['state'] == 'Available' and not s['is_default_non_match']:
            counts['available'] += 1
        elif s['state'] == 'Pending Request':
            counts['pending'] += 1
        elif s['state'] == 'Confirmed':
            counts['confirmed'] += 1
        elif s['state'] == 'Club Event' and not s['is_default_non_match']:
            counts['club_event'] += 1
        elif s['state'] == 'Blocked' and not s['is_default_non_match']:
            counts['blocked_custom'] += 1

        all_slots.append(s)
        slot_map[s['slot_date']] = s

    # Apply filters for the schedule list
    filtered_slots = []
    for s in all_slots:
        if month_filter != 'all' and str(s['month_num']) != month_filter:
            continue

        if dow_filter == 'target':
            if s['is_default_non_match']:
                continue
        elif dow_filter in ('Sun', 'Tue', 'Thu'):
            if s['day_of_week'] != dow_filter:
                continue
        elif dow_filter == 'all_days':
            pass

        if state_filter != 'all':
            if s['state'] != state_filter:
                continue
            if dow_filter != 'all_days' and s['is_default_non_match']:
                continue

        filtered_slots.append(s)

    # Group filtered slots by month (Apr-Sep of active season)
    months_grouped = []
    for m_num in (4, 5, 6, 7, 8, 9):
        if month_filter != 'all' and str(m_num) != month_filter:
            continue
        m_slots = [s for s in filtered_slots if s['month_num'] == m_num]
        months_grouped.append({
            'month_num': m_num,
            'month_name': month_names_map[m_num],
            'slots': m_slots,
        })

    # Build Mon-Sun calendar grid per month
    cal_obj = py_calendar.Calendar(firstweekday=0)  # Monday first
    month_grids = []
    for m_num in (4, 5, 6, 7, 8, 9):
        if month_filter != 'all' and str(m_num) != month_filter:
            continue
        weeks = []
        for week in cal_obj.monthdatescalendar(active_year, m_num):
            week_cells = []
            has_in_season = False
            for d in week:
                iso = d.isoformat()
                in_month = (d.month == m_num)
                in_season = (season_start <= d <= season_end)
                if in_month and in_season:
                    has_in_season = True
                slot = slot_map.get(iso) if in_season else None
                dimmed = False
                if slot:
                    if state_filter != 'all' and slot['state'] != state_filter:
                        dimmed = True
                    if dow_filter in ('Sun', 'Tue', 'Thu') and slot['day_of_week'] != dow_filter:
                        dimmed = True
                week_cells.append({
                    'date_iso': iso,
                    'day_num': d.day,
                    'in_month': in_month,
                    'in_season': in_season,
                    'slot': slot,
                    'dimmed': dimmed,
                })
            if has_in_season:
                weeks.append(week_cells)
        month_grids.append({
            'month_num': m_num,
            'month_name': month_names_map[m_num],
            'weeks': weeks,
        })

    # Pending requests queue (Secretary only, active season only!)
    pending_requests = []
    if secretary_mode:
        req_rows = conn.execute('''
            SELECT r.*, s.day_of_week, s.venue_preference
            FROM fixture_requests r
            JOIN calendar_slots s ON s.slot_date = r.slot_date
            WHERE r.status = 'Pending'
              AND r.slot_date >= ? AND r.slot_date <= ?
            ORDER BY r.slot_date ASC, r.created_at ASC
        ''', (season_start.isoformat(), season_end.isoformat())).fetchall()
        for rr in req_rows:
            rd = dict(rr)
            rd['pretty_date'] = format_pretty_date(rd['slot_date'])
            rd['bowling_format'] = normalize_bowling_format(rd.get('bowling_format', ''), rd.get('format_rinks', ''))
            if rd.get('preferred_venue') == 'Away':
                resolved_req_addr = resolve_away_address(rd.get('venue_address', ''), rd.get('visiting_club', ''), addr_map, prefer_directory=True)
                rd['display_address'] = resolved_req_addr
                rd['maps_url'] = build_google_maps_url(resolved_req_addr)
            else:
                rd['display_address'] = ''
                rd['maps_url'] = ''
            pending_requests.append(rd)

    # Confirmed fixtures summary text (for easy copy/share)
    confirmed_slots = [s for s in all_slots if s['state'] == 'Confirmed']
    known_club_names = get_known_club_names(conn)

    # Group confirmed fixtures by club (including known clubs with 0 fixtures)
    grouped_by_club = {}
    for cname in known_club_names:
        clean_name = (cname or '').strip()
        if not clean_name:
            continue
        ckey = normalize_club_key(clean_name) or clean_name.lower()
        if ckey not in grouped_by_club:
            grouped_by_club[ckey] = {'name': clean_name, 'items': []}

    for cs in confirmed_slots:
        club_name = (cs['opponent'] or 'TBC').strip() or 'TBC'
        ckey = normalize_club_key(club_name) or club_name.lower()
        if ckey not in grouped_by_club:
            grouped_by_club[ckey] = {'name': club_name, 'items': []}
        grouped_by_club[ckey]['items'].append(cs)

    clubs_without_fixtures = sorted(
        [grp['name'] for grp in grouped_by_club.values() if not grp['items']],
        key=lambda s: s.lower(),
    )

    summary_lines = [
        "NORTHWICK BOWLING CLUB (Blockley, Moreton-in-Marsh, GL56 9BB)",
        f"{active_year} Season Confirmed Fixtures ({range_label})",
        "=" * 54,
    ]
    if not confirmed_slots:
        summary_lines.append("")
        summary_lines.append(f"No confirmed {active_year} fixtures yet.")
    else:
        for cs in confirmed_slots:
            opp = cs['opponent'] or 'TBC'
            parts = [f"{cs['day_of_week']} {cs['short_date']} {active_year} {opp}"]
            if cs['match_type']:
                parts.append(f"[{cs['match_type']}]")
            if cs['start_time']:
                parts.append(cs['start_time'])
            if cs['venue'] == 'Away' and cs.get('display_address'):
                parts.append(f"Away @ {cs['display_address']}")
            else:
                parts.append(cs['venue'] or 'TBC')
            summary_lines.append("")
            summary_lines.append("  ".join(parts))
    if clubs_without_fixtures:
        summary_lines.append("")
        summary_lines.append("-" * 54)
        summary_lines.append(f"Teams Without a Fixture ({len(clubs_without_fixtures)}):")
        for cname in clubs_without_fixtures:
            summary_lines.append(f"  - {cname}")
    fixture_summary_text = "\n".join(summary_lines)

    # Confirmed fixtures summary sorted & grouped by Club Name (including teams with no fixture)
    club_summary_lines = [
        "NORTHWICK BOWLING CLUB (Blockley, Moreton-in-Marsh, GL56 9BB)",
        f"{active_year} Season Confirmed Fixtures by Club ({range_label})",
        "=" * 62,
    ]
    if not grouped_by_club:
        club_summary_lines.append("")
        club_summary_lines.append(f"No clubs or confirmed {active_year} fixtures yet.")
    else:
        for grp in sorted(grouped_by_club.values(), key=lambda g: g['name'].lower()):
            items = sorted(grp['items'], key=lambda x: x['slot_date'])
            cnt = len(items)
            club_summary_lines.append("")
            if cnt == 0:
                club_summary_lines.append(f"{grp['name']} (0 fixtures)")
                club_summary_lines.append("  No fixture scheduled")
            else:
                club_summary_lines.append(f"{grp['name']} ({cnt} fixture{'' if cnt == 1 else 's'})")
                for cs in items:
                    parts = [f"  {cs['day_of_week']} {cs['short_date']} {active_year}"]
                    if cs['match_type']:
                        parts.append(f"[{cs['match_type']}]")
                    if cs['start_time']:
                        parts.append(cs['start_time'])
                    if cs.get('bowling_format'):
                        parts.append(cs['bowling_format'])
                    if cs['venue'] == 'Away' and cs.get('display_address'):
                        parts.append(f"Away @ {cs['display_address']}")
                    else:
                        parts.append(cs['venue'] or 'TBC')
                    club_summary_lines.append("  ".join(parts))
    fixture_summary_by_club_text = "\n".join(club_summary_lines)

    return {
        'counts': counts,
        'months_grouped': months_grouped,
        'month_grids': month_grids,
        'filtered_total': len(filtered_slots),
        'pending_requests': pending_requests,
        'confirmed_count': len(confirmed_slots),
        'fixture_summary_text': fixture_summary_text,
        'fixture_summary_by_club_text': fixture_summary_by_club_text,
    }


def ics_escape(value: str) -> str:
    """Escapes text safely according to RFC 5545 and strips control chars to prevent header injection."""
    if not value:
        return ''
    text = str(value).replace('\r\n', '\n').replace('\r', '\n')
    text = text.replace('\\', '\\\\').replace(';', '\\;').replace(',', '\\,').replace('\n', '\\n')
    return text


def parse_start_time_hm(time_str: str):
    """Parses HH:MM (24h) or simple time strings; returns (hour, minute) or None."""
    if not time_str:
        return None
    m = re.match(r'^(\d{1,2}):(\d{2})(?:\s*(am|pm))?$', time_str.strip(), re.IGNORECASE)
    if not m:
        return None
    h = int(m.group(1))
    mi = int(m.group(2))
    ampm = (m.group(3) or '').lower()
    if ampm == 'pm' and h < 12:
        h += 12
    elif ampm == 'am' and h == 12:
        h = 0
    if 0 <= h <= 23 and 0 <= mi <= 59:
        return h, mi
    return None


def get_club_news(conn):
    """Returns all club news items ordered with pinned notices first, then newest date."""
    rows = conn.execute(
        '''
        SELECT id, title, category, summary, body, published_date, author, is_pinned, created_at, updated_at
        FROM club_news
        ORDER BY is_pinned DESC, published_date DESC, id DESC
        '''
    ).fetchall()
    items = []
    for r in rows:
        raw_date = (r['published_date'] or '').strip()
        try:
            dt = date.fromisoformat(raw_date)
            pretty_date = f"{dt.day} {dt.strftime('%b %Y')}"
        except ValueError:
            pretty_date = raw_date

        body_text = (r['body'] or '').strip()
        summary_text = (r['summary'] or '').strip()
        if summary_text:
            excerpt = summary_text
        else:
            collapsed = re.sub(r'\s+', ' ', body_text).strip()
            if len(collapsed) > 185:
                cut = collapsed[:185].rsplit(' ', 1)[0].rstrip(' ,;:-')
                excerpt = (cut or collapsed[:185]) + '…'
            else:
                excerpt = collapsed

        paragraphs = [p.strip() for p in re.split(r'\r?\n\s*\r?\n|\r?\n', body_text) if p.strip()]
        items.append({
            'id': r['id'],
            'title': r['title'],
            'category': r['category'] or 'Club News',
            'summary': summary_text,
            'excerpt': excerpt,
            'body': body_text,
            'paragraphs': paragraphs,
            'published_date': raw_date,
            'pretty_date': pretty_date,
            'author': (r['author'] or 'Club Secretary').strip(),
            'is_pinned': bool(r['is_pinned']),
        })
    return items


@app.route('/assets/aistudio/<path:filename>')
def serve_aistudio_asset(filename):
    return send_from_directory('public/assets/aistudio', filename)


def build_club_secretaries_map(conn) -> dict:
    """
    Returns lookup map of club keys -> Fixture Secretary details (name, email, phone, address; no private notes).
    ONLY exposed to authorized calendar users (Secretary Mode or private Visiting Secretary invite link).
    """
    sec_rows = get_club_secretaries(conn)
    sec_map = {}
    for s in sec_rows:
        if s['has_details']:
            payload = {
                'club_name': s['club_name'],
                'contact_name': s['contact_name'],
                'contact_email': s['contact_email'],
                'contact_phone': s['contact_phone'],
                'address': s['address'],
            }
            sec_map[s['club_name'].strip().lower()] = payload
            norm_k = normalize_club_key(s['club_name'])
            if norm_k:
                sec_map[norm_k] = payload
    return sec_map


@app.route('/')
def index():
    view = request.args.get('view', '').strip()
    filter_type = request.args.get('filter', 'all').strip()

    # Season Calendar filters
    cal_month = request.args.get('month', 'all').strip()
    if cal_month not in ('all', '4', '5', '6', '7', '8', '9'):
        cal_month = 'all'
    cal_dow = request.args.get('dow', 'target').strip()
    if cal_dow not in ('target', 'Sun', 'Tue', 'Thu', 'all_days'):
        cal_dow = 'target'
    cal_state = request.args.get('state', 'all').strip()
    if cal_state not in ('all', *SLOT_STATES):
        cal_state = 'all'
    cal_layout = request.args.get('layout', 'list').strip()
    if cal_layout not in ('list', 'grid'):
        cal_layout = 'list'

    conn = get_db()
    sec_mode = is_secretary()
    cal_guest = is_calendar_guest(conn)
    can_cal = sec_mode or cal_guest
    sec_auth = secretary_auth_status(conn)
    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    month_names_map = get_month_names(active_year)

    if view == 'calendar' and not can_cal:
        conn.close()
        abort(404)

    if view in ('secretary', 'unconfirmed', 'danger') and not sec_mode:
        conn.close()
        abort(404)

    if view == 'results':
        conn.close()
        redirect_kwargs = {'view': 'fixtures'}
        if filter_type in ('NCL', 'Friendly'):
            redirect_kwargs['filter'] = filter_type
        if request.args.get('import_old', '') == '1':
            redirect_kwargs['import_old'] = '1'
        return redirect(url_for('index', **redirect_kwargs))

    if view not in ('home', 'calendar', 'fixtures', 'record', 'secretary', 'secretaries', 'unconfirmed', 'danger'):
        view = 'home'

    stats = get_season_stats(conn)
    fixtures = get_fixtures_with_results(conn)

    cursor = conn.cursor()
    if filter_type in ('NCL', 'Friendly'):
        matches = cursor.execute(
            'SELECT * FROM matches WHERE COALESCE(archived, 0) = 0 AND match_type = ? ORDER BY match_date DESC, id DESC',
            (filter_type,)
        ).fetchall()
    else:
        filter_type = 'all'
        matches = cursor.execute(
            'SELECT * FROM matches WHERE COALESCE(archived, 0) = 0 ORDER BY match_date DESC, id DESC'
        ).fetchall()

    archived_matches = cursor.execute(
        'SELECT * FROM matches WHERE COALESCE(archived, 0) = 1 ORDER BY match_date DESC, id DESC'
    ).fetchall()
    archived_fixtures_count = cursor.execute(
        'SELECT COUNT(*) FROM fixtures WHERE COALESCE(archived, 0) = 1'
    ).fetchone()[0]
    active_matches_count = cursor.execute(
        'SELECT COUNT(*) FROM matches WHERE COALESCE(archived, 0) = 0'
    ).fetchone()[0]

    fixture_counts = {
        'total': len(fixtures),
        'upcoming': sum(1 for f in fixtures if not f['is_played']),
        'played': sum(1 for f in fixtures if f['is_played']),
    }

    # Build upcoming fixtures preview for the club Home landing page (up to 6 upcoming events)
    upcoming_fixtures_home = []
    for f in fixtures:
        if f.get('is_played'):
            continue
        item = dict(f)
        try:
            fdt = date.fromisoformat(f['fixture_date'])
            item['day_num'] = f"{fdt.day:02d}"
            item['month_year'] = fdt.strftime('%b %Y')
            item['weekday'] = DAY_FULL_NAMES[fdt.weekday()]
        except ValueError:
            item['day_num'] = '--'
            item['month_year'] = f['fixture_date']
            item['weekday'] = ''
        upcoming_fixtures_home.append(item)
        if len(upcoming_fixtures_home) >= 6:
            break

    # NCL-specific Matches played/remaining calculations
    ncl_fixtures = [f for f in fixtures if f.get('match_type') == 'NCL']
    ncl_played = stats['ncl_played']
    if ncl_fixtures:
        ncl_total = max(len(ncl_fixtures), ncl_played)
        ncl_remaining = sum(1 for f in ncl_fixtures if not f['is_played'])
    else:
        ncl_total = ncl_played
        ncl_remaining = 0

    match_fixtures = [f for f in fixtures if f.get('match_type') not in ('Club', 'Club Event')]
    total_fixtures = len(match_fixtures)
    played_matches = stats['played']
    total_season_matches = max(total_fixtures, played_matches) if total_fixtures > 0 else played_matches

    season_counts = {
        'total': total_season_matches,
        'played': played_matches,
        'ncl_total': ncl_total,
        'ncl_played': ncl_played,
        'ncl_remaining': ncl_remaining,
    }

    cal_data = get_calendar_2027_data(conn, cal_month, cal_dow, cal_state, sec_mode, season_year=active_year) if can_cal else empty_calendar_data()
    calendar_invite_url = ''
    calendar_invite_source = 'db'
    if sec_mode:
        tok, calendar_invite_source = get_calendar_share_token(conn)
        calendar_invite_url = build_calendar_invite_url(tok)

    known_clubs = get_known_club_names(conn)
    club_addresses_map = get_club_addresses_map(conn)
    club_secretaries = []
    club_secretaries_map = {}
    secretaries_filled_count = 0
    unconfirmed_fixtures = []
    clubs_without_fixtures = []
    if sec_mode:
        club_secretaries = get_club_secretaries(conn)
        secretaries_filled_count = sum(1 for s in club_secretaries if s['has_details'])
        unconfirmed_fixtures, clubs_without_fixtures = get_unconfirmed_and_unbooked_data(conn, fixtures, cal_data)
    if can_cal:
        club_secretaries_map = build_club_secretaries_map(conn)

    linked_match_ids = {f['match_id'] for f in fixtures if f.get('match_id') is not None}
    unlinked_matches = [m for m in matches if m['id'] not in linked_match_ids]

    historical_results = get_historical_results(conn)
    club_news = get_club_news(conn)
    club_addresses = get_club_addresses_list(conn) if sec_mode else []
    has_club_pin_or_sec = bool(get_env_club_pin() or sec_auth['configured'])
    conn.close()

    prefill = {
        'date': request.args.get('date', ''),
        'opponent': request.args.get('opponent', ''),
        'venue': request.args.get('venue', 'Home'),
        'match_type': request.args.get('type', 'NCL'),
        'fixture_id': request.args.get('fixture_id', ''),
        'calendar_date': request.args.get('calendar_date', ''),
    }

    return render_template_string(
        HTML_TEMPLATE,
        active_view=view,
        current_filter=filter_type,
        matches=matches,
        unlinked_matches=unlinked_matches,
        archived_matches=archived_matches,
        archived_fixtures_count=archived_fixtures_count,
        active_matches_count=active_matches_count,
        historical_results=historical_results,
        unconfirmed_fixtures=unconfirmed_fixtures,
        clubs_without_fixtures=clubs_without_fixtures,
        club_news=club_news,
        news_categories=NEWS_CATEGORIES,
        today_iso=date.today().isoformat(),
        club_addresses=club_addresses,
        club_addresses_map=club_addresses_map,
        open_addresses=(sec_mode and (request.args.get('team_details', '') == '1' or request.args.get('addresses', '') == '1')),
        open_import_old=(request.args.get('import_old', '') == '1'),
        fixtures=fixtures,
        upcoming_fixtures_home=upcoming_fixtures_home,
        fixture_detail=None,
        h2h_history=None,
        opponent_fixtures=[],
        fixture_confirm_payload=None,
        bowling_formats=BOWLING_FORMATS,
        default_bowling_format=DEFAULT_BOWLING_FORMAT,
        fixture_statuses=FIXTURE_STATUSES,
        fixture_counts=fixture_counts,
        season_counts=season_counts,
        stats=stats,
        opponent_teams=OPPONENT_TEAMS,
        known_clubs=known_clubs,
        default_fixture_notes=DEFAULT_FIXTURE_NOTES,
        club_secretaries=club_secretaries,
        club_secretaries_map=club_secretaries_map,
        secretaries_filled_count=secretaries_filled_count,
        slot_states=SLOT_STATES,
        venue_preferences=VENUE_PREFERENCES,
        prefill=prefill,
        cal_data=cal_data,
        cal_month=cal_month,
        cal_dow=cal_dow,
        cal_state=cal_state,
        cal_layout=cal_layout,
        month_names=month_names_map,
        active_season_year=active_year,
        next_season_year=active_year + 1,
        season_start_iso=season_start.isoformat(),
        season_end_iso=season_end.isoformat(),
        season_range_label=get_season_range_label(active_year),
        season_range_long=get_season_range_long(active_year),
        is_secretary=sec_mode,
        is_calendar_guest=cal_guest,
        can_access_calendar=can_cal,
        calendar_invite_url=calendar_invite_url,
        calendar_invite_source=calendar_invite_source,
        sec_auth=sec_auth,
        has_club_pin_or_sec=has_club_pin_or_sec,
        pin_lockout_remaining=0 if sec_mode else get_pin_lockout_remaining(get_client_ip()),
        open_sec_login=(not sec_mode and request.args.get('sec_login') == '1'),
        csrf_token=get_csrf_token(),
    )


def _safe_local_next_url(candidate: str, fallback: str) -> str:
    cand = (candidate or '').strip()
    if cand.startswith('/') and not cand.startswith('//') and '\r' not in cand and '\n' not in cand:
        return cand
    return fallback


@app.route('/fixture/<int:fixture_id>')
def fixture_detail_view(fixture_id):
    conn = get_db()
    detail = get_fixture_detail(conn, fixture_id)
    if not detail:
        conn.close()
        flash('Fixture not found.', 'error')
        return redirect(url_for('index', view='fixtures'))

    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    month_names_map = get_month_names(active_year)
    h2h = get_head_to_head_history(conn, detail['opponent'], exclude_match_id=detail.get('match_id'))
    is_club_event = detail.get('match_type') in ('Club', 'Club Event')
    opponent_fixtures = [] if is_club_event else get_opponent_season_fixtures(conn, detail['opponent'])
    stats = get_season_stats(conn)
    sec_mode = is_secretary()
    cal_guest = is_calendar_guest(conn)
    can_cal = sec_mode or cal_guest
    sec_auth = secretary_auth_status(conn)
    cal_data = get_calendar_2027_data(conn, 'all', 'target', 'all', sec_mode, season_year=active_year) if can_cal else empty_calendar_data()
    calendar_invite_url = ''
    calendar_invite_source = 'db'
    fixture_confirm_payload = None
    if sec_mode:
        tok, calendar_invite_source = get_calendar_share_token(conn)
        calendar_invite_url = build_calendar_invite_url(tok)
        if not is_club_event:
            sec_row = find_club_secretary_row(conn, detail['opponent'])
            sec_info = {
                'club_name': (sec_row['club_name'] or detail['opponent']).strip() if sec_row else detail['opponent'],
                'contact_name': (sec_row['contact_name'] or '').strip() if sec_row else '',
                'contact_email': (sec_row['contact_email'] or '').strip() if sec_row else '',
                'contact_phone': (sec_row['contact_phone'] or '').strip() if sec_row else '',
                'address': (sec_row['address'] or '').strip() if sec_row else '',
            }
            confirm_list = []
            for sf in opponent_fixtures:
                confirm_list.append({
                    'fixture_id': sf['fixture_id'],
                    'fixture_date': sf['fixture_date'],
                    'pretty_date': sf['pretty_date'],
                    'start_time': sf.get('start_time', '') or '',
                    'venue': sf.get('venue', 'Home'),
                    'venue_address': sf.get('venue_address', '') or '',
                    'match_type': sf.get('match_type', 'Friendly'),
                    'bowling_format': sf.get('bowling_format', DEFAULT_BOWLING_FORMAT),
                    'display_notes': sf.get('display_notes', '') or '',
                    'is_played': bool(sf.get('is_played')),
                })
            if not confirm_list:
                confirm_list.append({
                    'fixture_id': detail['fixture_id'],
                    'fixture_date': detail['fixture_date'],
                    'pretty_date': detail['pretty_date'],
                    'start_time': detail.get('start_time', '') or '',
                    'venue': detail.get('venue', 'Home'),
                    'venue_address': detail.get('venue_address', '') or '',
                    'match_type': detail.get('match_type', 'Friendly'),
                    'bowling_format': detail.get('bowling_format', DEFAULT_BOWLING_FORMAT),
                    'display_notes': detail.get('display_notes', '') or '',
                    'is_played': bool(detail.get('is_played')),
                })
            fixture_confirm_payload = {
                'opponent': detail['opponent'],
                'active_year': active_year,
                'home_address': HOME_GROUND_ADDRESS,
                'default_notes': DEFAULT_FIXTURE_NOTES,
                'secretary': sec_info,
                'fixtures': confirm_list,
            }
    known_clubs = get_known_club_names(conn)
    club_addresses_map = get_club_addresses_map(conn)
    club_secretaries_map = build_club_secretaries_map(conn) if can_cal else {}
    unconfirmed_fixtures = []
    clubs_without_fixtures = []
    if sec_mode:
        all_active_fix = get_fixtures_with_results(conn)
        unconfirmed_fixtures, clubs_without_fixtures = get_unconfirmed_and_unbooked_data(conn, all_active_fix, cal_data)
    active_matches_count = conn.execute('SELECT COUNT(*) FROM matches WHERE COALESCE(archived, 0) = 0').fetchone()[0]
    active_fixtures_count = conn.execute('SELECT COUNT(*) FROM fixtures WHERE COALESCE(archived, 0) = 0').fetchone()[0]
    has_club_pin_or_sec = bool(get_env_club_pin() or sec_auth['configured'])
    conn.close()

    return render_template_string(
        HTML_TEMPLATE,
        active_view='fixture_detail',
        current_filter='all',
        matches=[],
        unlinked_matches=[],
        archived_matches=[],
        archived_fixtures_count=0,
        active_matches_count=active_matches_count,
        historical_results=[],
        unconfirmed_fixtures=unconfirmed_fixtures,
        clubs_without_fixtures=clubs_without_fixtures,
        club_news=[],
        news_categories=NEWS_CATEGORIES,
        today_iso=date.today().isoformat(),
        club_addresses=[],
        club_addresses_map=club_addresses_map,
        open_addresses=False,
        open_import_old=(request.args.get('import_old', '') == '1'),
        fixtures=[],
        upcoming_fixtures_home=[],
        fixture_detail=detail,
        h2h_history=h2h,
        opponent_fixtures=opponent_fixtures,
        fixture_confirm_payload=fixture_confirm_payload,
        bowling_formats=BOWLING_FORMATS,
        default_bowling_format=DEFAULT_BOWLING_FORMAT,
        fixture_statuses=FIXTURE_STATUSES,
        fixture_counts={'total': active_fixtures_count, 'upcoming': 0, 'played': 0},
        season_counts={'total': 0, 'played': 0, 'ncl_total': 0, 'ncl_played': 0, 'ncl_remaining': 0},
        stats=stats,
        opponent_teams=OPPONENT_TEAMS,
        known_clubs=known_clubs,
        default_fixture_notes=DEFAULT_FIXTURE_NOTES,
        club_secretaries=[],
        club_secretaries_map=club_secretaries_map,
        secretaries_filled_count=0,
        slot_states=SLOT_STATES,
        venue_preferences=VENUE_PREFERENCES,
        prefill={'date': '', 'opponent': '', 'venue': 'Home', 'match_type': 'NCL', 'fixture_id': '', 'calendar_date': ''},
        cal_data=cal_data,
        cal_month='all',
        cal_dow='target',
        cal_state='all',
        cal_layout='list',
        month_names=month_names_map,
        active_season_year=active_year,
        next_season_year=active_year + 1,
        season_start_iso=season_start.isoformat(),
        season_end_iso=season_end.isoformat(),
        season_range_label=get_season_range_label(active_year),
        season_range_long=get_season_range_long(active_year),
        is_secretary=sec_mode,
        is_calendar_guest=cal_guest,
        can_access_calendar=can_cal,
        calendar_invite_url=calendar_invite_url,
        calendar_invite_source=calendar_invite_source,
        sec_auth=sec_auth,
        has_club_pin_or_sec=has_club_pin_or_sec,
        pin_lockout_remaining=0 if sec_mode else get_pin_lockout_remaining(get_client_ip()),
        open_sec_login=(not sec_mode and request.args.get('sec_login') == '1'),
        csrf_token=get_csrf_token(),
    )


@app.route('/fixture/<int:fixture_id>/edit', methods=['POST'])
def edit_fixture(fixture_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), f'/fixture/{fixture_id}')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to edit fixtures.', 'error')
        return redirect(next_url)

    conn = get_db()
    row = conn.execute('SELECT * FROM fixtures WHERE id = ?', (fixture_id,)).fetchone()
    if not row:
        conn.close()
        flash('Fixture not found.', 'error')
        return redirect(url_for('index', view='fixtures'))

    fixture_date = normalize_match_date(request.form.get('fixture_date', '').strip())
    opponent = request.form.get('opponent', '').strip()[:120]
    venue = 'Away' if request.form.get('venue', 'Home').strip() == 'Away' else 'Home'
    match_type = request.form.get('match_type', 'NCL').strip()
    if match_type in ('Club', 'Club Event'):
        match_type = 'Club Event'
    elif match_type not in ('NCL', 'Friendly'):
        match_type = 'NCL'
    bowling_format = normalize_bowling_format(request.form.get('bowling_format', DEFAULT_BOWLING_FORMAT), match_type)
    fixture_status = normalize_fixture_status(request.form.get('fixture_status', row['fixture_status'] if 'fixture_status' in row.keys() else DEFAULT_FIXTURE_STATUS))
    start_time = request.form.get('start_time', '').strip()[:30]
    venue_address = request.form.get('venue_address', '').strip()[:300] if venue == 'Away' else ''
    notes = request.form.get('notes', '').strip()[:500]

    if not fixture_date or not opponent:
        conn.close()
        flash('Please provide both a Date and Team / Event Name.', 'error')
        return redirect(next_url)

    if venue == 'Away' and match_type != 'Club Event':
        if venue_address:
            upsert_club_address_only(conn, opponent, venue_address)
        else:
            venue_address = resolve_away_address('', opponent, get_club_addresses_map(conn), prefer_directory=True)

    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)

    cursor = conn.cursor()
    old_cal_date = (row['calendar_date'] or '').strip()
    if old_cal_date and old_cal_date != fixture_date:
        cursor.execute('UPDATE calendar_slots SET fixture_id = NULL WHERE fixture_id = ?', (fixture_id,))

    new_cal_date = ''
    try:
        fdt = date.fromisoformat(fixture_date)
        if season_start <= fdt <= season_end:
            new_cal_date = fixture_date
            if match_type == 'Club Event':
                cursor.execute('''
                    UPDATE calendar_slots
                    SET state = 'Club Event',
                        is_visible = 1,
                        opponent = '',
                        venue = ?,
                        venue_address = '',
                        match_type = 'Club Event',
                        format_rinks = '',
                        bowling_format = '',
                        start_time = ?,
                        event_title = ?,
                        public_notes = ?,
                        fixture_id = ?,
                        updated_at = CURRENT_TIMESTAMP
                    WHERE slot_date = ?
                ''', (venue, start_time, opponent, notes, fixture_id, fixture_date))
            else:
                cursor.execute('''
                    UPDATE calendar_slots
                    SET state = 'Confirmed',
                        is_visible = 1,
                        opponent = ?,
                        venue = ?,
                        venue_address = ?,
                        match_type = ?,
                        format_rinks = '',
                        bowling_format = ?,
                        start_time = ?,
                        event_title = '',
                        public_notes = ?,
                        fixture_id = ?,
                        updated_at = CURRENT_TIMESTAMP
                    WHERE slot_date = ?
                ''', (opponent, venue, venue_address, match_type, bowling_format, start_time, notes, fixture_id, fixture_date))
    except ValueError:
        pass

    cursor.execute('''
        UPDATE fixtures
        SET fixture_date = ?, opponent = ?, venue = ?, match_type = ?, bowling_format = ?, fixture_status = ?, start_time = ?, format_rinks = '', calendar_date = ?, venue_address = ?, notes = ?
        WHERE id = ?
    ''', (fixture_date, opponent, venue, match_type, bowling_format, fixture_status, start_time, new_cal_date, venue_address, notes, fixture_id))

    conn.commit()
    conn.close()
    flash(f'Updated "{opponent}" ({fixture_date}).', 'success')
    return redirect(next_url)


@app.route('/fixture/<int:fixture_id>/status', methods=['POST'])
def save_fixture_status(fixture_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), f'/fixture/{fixture_id}')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to update fixture status.', 'error')
        return redirect(next_url)

    new_status = normalize_fixture_status(request.form.get('fixture_status', ''))
    conn = get_db()
    row = conn.execute('SELECT id, opponent FROM fixtures WHERE id = ?', (fixture_id,)).fetchone()
    if not row:
        conn.close()
        flash('Fixture not found.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn.execute('UPDATE fixtures SET fixture_status = ? WHERE id = ?', (new_status, fixture_id))
    conn.commit()
    conn.close()
    flash(f'Fixture status for "{row["opponent"]}" updated to {new_status}.', 'success')
    return redirect(next_url)


@app.route('/fixture/<int:fixture_id>/notes', methods=['POST'])
def save_fixture_notes(fixture_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), f'/fixture/{fixture_id}')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to edit event notes.', 'error')
        return redirect(next_url)

    conn = get_db()
    row = conn.execute('SELECT id, calendar_date FROM fixtures WHERE id = ?', (fixture_id,)).fetchone()
    if not row:
        conn.close()
        flash('Fixture not found.', 'error')
        return redirect(url_for('index', view='fixtures'))

    notes = request.form.get('notes', '').strip()[:500]
    conn.execute('UPDATE fixtures SET notes = ? WHERE id = ?', (notes, fixture_id))
    if row['calendar_date']:
        conn.execute(
            'UPDATE calendar_slots SET public_notes = ?, updated_at = CURRENT_TIMESTAMP WHERE fixture_id = ? OR slot_date = ?',
            (notes, fixture_id, row['calendar_date'])
        )
    else:
        conn.execute(
            'UPDATE calendar_slots SET public_notes = ?, updated_at = CURRENT_TIMESTAMP WHERE fixture_id = ?',
            (notes, fixture_id)
        )
    conn.commit()
    conn.close()
    flash('Event notes saved.' if notes else 'Event notes cleared.', 'success')
    return redirect(next_url)


@app.route('/clubs/address/save', methods=['POST'])
def save_team_address():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), '/?view=fixtures&addresses=1')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to edit team addresses.', 'error')
        return redirect(next_url)

    conn = get_db()
    club_name = request.form.get('club_name', '').strip()[:120]
    address = request.form.get('address', '').strip()[:300]
    fixture_id_raw = request.form.get('fixture_id', '').strip()

    if not club_name:
        conn.close()
        flash('Please enter a team or club name.', 'error')
        return redirect(next_url)

    is_club_event_fix = False
    fix_row = None
    if fixture_id_raw.isdigit():
        fid = int(fixture_id_raw)
        fix_row = conn.execute('SELECT id, venue, match_type, calendar_date FROM fixtures WHERE id = ?', (fid,)).fetchone()
        if fix_row and fix_row['match_type'] in ('Club', 'Club Event'):
            is_club_event_fix = True

    if not is_club_event_fix:
        upsert_club_address_only(conn, club_name, address)

    if fix_row and fix_row['venue'] == 'Away':
        conn.execute('UPDATE fixtures SET venue_address = ? WHERE id = ?', (address, fix_row['id']))
        if fix_row['calendar_date']:
            conn.execute(
                "UPDATE calendar_slots SET venue_address = ?, updated_at = CURRENT_TIMESTAMP WHERE slot_date = ? AND venue = 'Away'",
                (address, fix_row['calendar_date'])
            )

    conn.commit()
    conn.close()
    if address:
        flash(f'Saved ground address for {club_name}.', 'success')
    else:
        flash(f'Cleared ground address for {club_name}.', 'success')
    return redirect(next_url)


@app.route('/clubs/address/import', methods=['POST'])
def import_team_addresses():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), '/?view=fixtures&team_details=1')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required to import team details.', 'error')
        return redirect(next_url)

    conn = get_db()
    raw_text = request.form.get('addresses_text', '').strip()
    if 'addresses_file' in request.files:
        uploaded = request.files['addresses_file']
        if uploaded and uploaded.filename != '':
            try:
                content = uploaded.read(512 * 1024).decode('utf-8', errors='ignore')
                if content.strip():
                    raw_text = content + "\n" + raw_text
            except Exception as exc:
                conn.close()
                flash(f'Error reading uploaded file: {exc}', 'error')
                return redirect(next_url)

    if not raw_text.strip():
        conn.close()
        flash('Please upload a file or paste team details.', 'error')
        return redirect(next_url)

    parsed = parse_team_addresses_text(raw_text)
    if not parsed:
        conn.close()
        flash('Could not read any team details. Use format: Team Name, Ground Address (or pipe-separated fields).', 'error')
        return redirect(next_url)

    for item in parsed:
        if any(item.get(k) for k in ('contact_name', 'contact_email', 'contact_phone', 'notes')):
            upsert_club_secretary(
                conn,
                item['club_name'],
                item['contact_name'],
                item['contact_email'],
                item['contact_phone'],
                item['notes'],
                address=item['address'],
                overwrite_blank=False,
            )
        else:
            upsert_club_address_only(conn, item['club_name'], item['address'])

    conn.commit()
    conn.close()
    flash(f'Saved team details for {len(parsed)} team(s)!', 'success')
    return redirect(next_url)


@app.route('/results/import_historical', methods=['POST'])
def import_historical_results():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='results'))
    if not verify_csrf_and_origin():
        flash('Session expired or invalid form submission. Please try again.', 'error')
        return redirect(next_url)

    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(next_url)

    mode = request.form.get('import_mode', 'bulk').strip()
    parsed = []

    if mode == 'single':
        raw_date = request.form.get('match_date', '').strip()
        opponent = request.form.get('opponent', '').strip()[:120]
        venue = 'Away' if request.form.get('venue', 'Home').strip() == 'Away' else 'Home'
        match_type = request.form.get('match_type', 'NCL').strip()
        if match_type in ('Club', 'Club Event'):
            match_type = 'Club Event'
        elif match_type not in ('NCL', 'Friendly'):
            match_type = 'NCL'
        nw_shots = _parse_optional_int(request.form.get('northwick_shots', ''))
        opp_shots = _parse_optional_int(request.form.get('opponent_shots', ''))
        nw_pts = _parse_optional_float(request.form.get('northwick_points', ''))
        opp_pts = _parse_optional_float(request.form.get('opponent_points', ''))
        notes = request.form.get('notes', '').strip()[:300]

        if not raw_date or not opponent:
            conn.close()
            flash('Please provide both the match date and opposing club.', 'error')
            return redirect(next_url)
        if nw_shots is None and opp_shots is None and nw_pts is None and opp_pts is None:
            conn.close()
            flash('Please enter shots or points for the past result.', 'error')
            return redirect(next_url)

        outcome = compute_historical_outcome(nw_shots, opp_shots, nw_pts, opp_pts) or 'DRAW'
        parsed.append({
            'match_date': normalize_match_date(raw_date),
            'opponent': opponent,
            'venue': venue,
            'match_type': match_type,
            'northwick_shots': nw_shots,
            'opponent_shots': opp_shots,
            'northwick_points': nw_pts,
            'opponent_points': opp_pts,
            'outcome': outcome,
            'notes': notes,
        })
    else:
        raw_text = request.form.get('historical_text', '').strip()
        if 'historical_file' in request.files:
            uploaded = request.files['historical_file']
            if uploaded and uploaded.filename != '':
                try:
                    raw_bytes = uploaded.read(512 * 1024)
                    file_text = raw_bytes.decode('utf-8', errors='ignore')
                    if file_text.strip():
                        raw_text = file_text + "\n" + raw_text
                except Exception as exc:
                    conn.close()
                    flash(f'Error reading uploaded file: {exc}', 'error')
                    return redirect(next_url)

        if not raw_text.strip():
            conn.close()
            flash('No old results provided. Upload a CSV/TXT file or paste result lines.', 'error')
            return redirect(next_url)

        parsed = parse_historical_results_text(raw_text)
        if not parsed:
            conn.close()
            flash('Could not parse any old results. Check the format (Date, Opponent, Venue, Competition, Northwick Shots, Opponent Shots).', 'error')
            return redirect(next_url)

    cursor = conn.cursor()
    for item in parsed:
        cursor.execute('''
            INSERT INTO historical_results (
                match_date, opponent, venue, match_type,
                northwick_shots, opponent_shots, northwick_points, opponent_points,
                outcome, notes
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ''', (
            item['match_date'], item['opponent'], item['venue'], item['match_type'],
            item['northwick_shots'], item['opponent_shots'],
            item['northwick_points'], item['opponent_points'],
            item['outcome'], item['notes'],
        ))
    conn.commit()
    conn.close()

    flash(f'Loaded {len(parsed)} old result(s) successfully!', 'success')
    return redirect(next_url)


@app.route('/results/historical/<int:hist_id>/delete', methods=['POST'])
def delete_historical_result(hist_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='results'))
    if not verify_csrf_and_origin():
        flash('Session expired or invalid form submission. Please try again.', 'error')
        return redirect(next_url)

    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(next_url)

    conn.execute('DELETE FROM historical_results WHERE id = ?', (hist_id,))
    conn.commit()
    conn.close()
    flash('Old result removed.', 'success')
    return redirect(next_url)


@app.route('/results/historical/clear', methods=['POST'])
def clear_historical_results():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='results'))
    if not verify_csrf_and_origin():
        flash('Session expired or invalid form submission. Please try again.', 'error')
        return redirect(next_url)

    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(next_url)

    conn.execute('DELETE FROM historical_results')
    conn.commit()
    conn.close()
    flash('All loaded old results cleared.', 'success')
    return redirect(next_url)


@app.route('/health')
def health_check():
    return jsonify({'status': 'ok'}), 200


@app.route('/robots.txt')
def robots_txt():
    body = (
        "User-agent: *\n"
        "Disallow: /invite/\n"
        "Disallow: /calendar\n"
        "Disallow: /secretary/\n"
        "Disallow: /api/\n"
    )
    return Response(body, mimetype='text/plain; charset=utf-8')


@app.route('/invite/<path:token>')
def calendar_invite_entry(token):
    """Secret invite link granting visiting Fixtures Secretaries access to the 2027 Calendar only."""
    ip = get_client_ip()
    if _is_invite_rate_limited(ip):
        abort(404)

    candidate = (token or '').strip()
    if not candidate or len(candidate) > 128 or '/' in candidate:
        _record_invite_failure(ip)
        abort(404)

    conn = get_db()
    active_token, _ = get_calendar_share_token(conn)
    conn.close()

    if not active_token or not hmac.compare_digest(candidate, active_token):
        _record_invite_failure(ip)
        abort(404)

    session.permanent = True
    session['calendar_guest'] = True
    session['calendar_guest_fp'] = calendar_token_fingerprint(active_token)
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar')
def calendar_view():
    conn = get_db()
    allowed = can_access_calendar(conn)
    conn.close()
    if not allowed:
        abort(404)
    args = dict(request.args)
    args['view'] = 'calendar'
    return redirect(url_for('index', **args))


@app.route('/secretaries')
def secretaries_view():
    return redirect(url_for('index', view='secretaries'))


@app.route('/fixtures')
def fixtures_view():
    return redirect(url_for('index', view='fixtures'))


@app.route('/results')
def results_view():
    return redirect(url_for('index', view='results'))


@app.route('/record')
def record_view():
    args = dict(request.args)
    args['view'] = 'record'
    return redirect(url_for('index', **args))


# ==========================================
# FIXTURES SECRETARY AUTHENTICATION ROUTES
# ==========================================

@app.route('/secretary/setup', methods=['POST'])
def secretary_setup():
    if not verify_csrf_and_origin():
        flash('Session verification failed. Please refresh and try again.', 'error')
        return redirect(url_for('index'))

    passcode = request.form.get('passcode', '').strip()
    confirm_passcode = request.form.get('confirm_passcode', '').strip()

    if len(passcode) < 4:
        flash('Please choose a Secretary passcode of at least 4 characters.', 'error')
        return redirect(url_for('index'))
    if passcode != confirm_passcode:
        flash('Passcodes do not match. Please try again.', 'error')
        return redirect(url_for('index'))

    conn = get_db()
    auth_info = secretary_auth_status(conn)
    if not auth_info['needs_setup']:
        conn.close()
        flash('Fixtures Secretary passcode is already configured.', 'error')
        return redirect(url_for('index'))

    hashed = hash_passcode(passcode)
    # Atomic first-run claim
    cursor = conn.cursor()
    cursor.execute(
        "INSERT OR IGNORE INTO app_settings (key, value) VALUES ('secretary_passcode_hash', ?)",
        (hashed,)
    )
    claimed = cursor.rowcount == 1
    conn.commit()
    conn.close()

    if not claimed:
        flash('Fixtures Secretary passcode was already set.', 'error')
        return redirect(url_for('index'))

    session.permanent = True
    session['is_secretary'] = True
    flash('Fixtures Secretary passcode saved! You are now signed into Secretary Mode.', 'success')
    return redirect(url_for('index', view='secretary'))


@app.route('/secretary/login', methods=['POST'])
def secretary_login():
    if not verify_csrf_and_origin():
        flash('Session verification failed. Please refresh and try again.', 'error')
        return redirect(url_for('index'))

    passcode = request.form.get('passcode', '').strip()
    next_view = request.form.get('next_view', 'home').strip()
    if next_view not in ('home', 'calendar', 'fixtures', 'results', 'record', 'secretary', 'secretaries', 'unconfirmed', 'danger'):
        next_view = 'home'

    ip = get_client_ip()
    remaining = get_pin_lockout_remaining(ip)
    conn = get_db()
    can_cal = can_access_calendar(conn)

    if remaining > 0:
        conn.close()
        unit = 'second' if remaining == 1 else 'seconds'
        flash(f'Too many incorrect attempts. Please wait {remaining} {unit} before trying again.', 'error')
        if next_view in ('calendar', 'secretary', 'unconfirmed', 'danger') and not can_cal:
            return redirect(url_for('index', sec_login='1'))
        return redirect(url_for('index', view=next_view, sec_login='1'))

    ok = verify_secretary_credential(conn, passcode)
    conn.close()

    if not ok:
        failures, delay = record_pin_failure(ip)
        unit = 'second' if delay == 1 else 'seconds'
        flash(f'Incorrect Fixtures Secretary passcode/PIN. Please wait {delay} {unit} before trying again (attempt #{failures}).', 'error')
        if next_view in ('calendar', 'secretary', 'unconfirmed', 'danger') and not can_cal:
            return redirect(url_for('index', sec_login='1'))
        return redirect(url_for('index', view=next_view, sec_login='1'))

    clear_pin_failures(ip)
    session.permanent = True
    session['is_secretary'] = True
    flash('Fixtures Secretary Mode unlocked.', 'success')
    target_view = 'secretary' if next_view == 'home' else next_view
    return redirect(url_for('index', view=target_view))


@app.route('/secretary/logout', methods=['POST'])
def secretary_logout():
    if not verify_csrf_and_origin():
        flash('Session verification failed. Please refresh and try again.', 'error')
        return redirect(url_for('index'))
    session.pop('is_secretary', None)
    session.pop('calendar_guest', None)
    session.pop('calendar_guest_fp', None)
    flash('Signed out of Fixtures Secretary Mode.', 'success')
    return redirect(url_for('index'))


@app.route('/secretary/invite/rotate', methods=['POST'])
def rotate_calendar_invite():
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required.', 'error')
        return redirect(url_for('index'))

    if os.environ.get('CALENDAR_SHARE_TOKEN', '').strip():
        flash('Invite link is currently controlled by the CALENDAR_SHARE_TOKEN environment variable. Update it in Docker/unRAID to rotate.', 'error')
        return redirect(url_for('index', view='calendar'))

    new_token = secrets.token_urlsafe(24)
    conn = get_db()
    active_year = get_active_season_year(conn)
    conn.execute(
        "INSERT INTO app_settings (key, value) VALUES ('calendar_share_token', ?) "
        "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
        (new_token,),
    )
    conn.commit()
    conn.close()
    flash(f'Generated a new {active_year} Calendar invite link. All previous invite links have been revoked.', 'success')
    return redirect(url_for('index', view='calendar'))


@app.route('/secretary/season/rollover', methods=['POST'])
def secretary_season_rollover():
    """
    Archives all active fixtures and match scorecards (preserving them for Previous Results history)
    and advances the active calendar to a fresh blank next season year (e.g. 2027 -> 2028).
    """
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='calendar'))
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to end the season and start a new year.', 'error')
        return redirect(url_for('index'))

    confirm_check = request.form.get('confirm_rollover', '').strip()
    confirm_year_raw = request.form.get('confirm_year', '').strip()

    conn = get_db()
    current_year = get_active_season_year(conn)
    if confirm_check != '1' or confirm_year_raw != str(current_year):
        conn.close()
        flash('Please tick the confirmation box to end the current season and start next year.', 'error')
        return redirect(next_url)

    next_year = current_year + 1
    if next_year > 2100:
        conn.close()
        flash('Season year limit reached.', 'error')
        return redirect(next_url)

    old_start, old_end = get_season_bounds(current_year)
    try:
        cursor = conn.cursor()
        cursor.execute('BEGIN IMMEDIATE')
        archived_fixtures = cursor.execute(
            'SELECT COUNT(*) FROM fixtures WHERE COALESCE(archived, 0) = 0'
        ).fetchone()[0]
        archived_matches = cursor.execute(
            'SELECT COUNT(*) FROM matches WHERE COALESCE(archived, 0) = 0'
        ).fetchone()[0]

        cursor.execute('UPDATE fixtures SET archived = 1 WHERE COALESCE(archived, 0) = 0')
        cursor.execute('UPDATE matches SET archived = 1 WHERE COALESCE(archived, 0) = 0')
        cursor.execute('''
            UPDATE fixture_requests
            SET status = 'Archived', resolved_at = CURRENT_TIMESTAMP
            WHERE status = 'Pending' AND slot_date >= ? AND slot_date <= ?
        ''', (old_start.isoformat(), old_end.isoformat()))

        cursor.execute(
            "INSERT INTO app_settings (key, value) VALUES ('active_season_year', ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (str(next_year),),
        )
        seed_season_calendar(conn, next_year)
        conn.commit()
    except Exception:
        conn.rollback()
        conn.close()
        flash('Could not complete season rollover. Please try again.', 'error')
        return redirect(next_url)
    conn.close()

    flash(
        f'Archived the {current_year} season ({archived_fixtures} fixture(s) and {archived_matches} match result(s) '
        f'preserved in Previous Results) and opened a blank {next_year} calendar!',
        'success',
    )
    return redirect(url_for('index', view='calendar'))


# ==========================================
# CLUB NEWS ROUTES (SECRETARY MODE)
# ==========================================

@app.route('/news/save', methods=['POST'])
def save_club_news():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), '/#news')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to manage club news.', 'error')
        return redirect(next_url)

    news_id_raw = (request.form.get('news_id') or '').strip()
    title = (request.form.get('title') or '').strip()[:160]
    category = (request.form.get('category') or 'Club News').strip()
    if category not in NEWS_CATEGORIES:
        category = 'Club News'
    summary = (request.form.get('summary') or '').strip()[:320]
    body = (request.form.get('body') or '').strip()[:8000]
    author = (request.form.get('author') or '').strip()[:80] or 'Club Secretary'
    pub_date_raw = (request.form.get('published_date') or '').strip()
    is_pinned = 1 if (request.form.get('is_pinned') or '').strip().lower() in ('1', 'true', 'on', 'yes') else 0

    if not title or not body:
        flash('Please enter both a headline and article text.', 'error')
        return redirect(next_url)

    if pub_date_raw:
        try:
            pub_date = date.fromisoformat(pub_date_raw).isoformat()
        except ValueError:
            flash('Invalid publication date format.', 'error')
            return redirect(next_url)
    else:
        pub_date = date.today().isoformat()

    conn = get_db()
    if news_id_raw:
        try:
            news_id = int(news_id_raw)
        except ValueError:
            conn.close()
            flash('Invalid news item identifier.', 'error')
            return redirect(next_url)
        cur = conn.execute(
            '''
            UPDATE club_news
            SET title = ?, category = ?, summary = ?, body = ?, published_date = ?,
                author = ?, is_pinned = ?, updated_at = CURRENT_TIMESTAMP
            WHERE id = ?
            ''',
            (title, category, summary, body, pub_date, author, is_pinned, news_id),
        )
        conn.commit()
        conn.close()
        if cur.rowcount == 0:
            flash('News item not found.', 'error')
        else:
            flash(f'Updated club news: "{title}".', 'success')
    else:
        conn.execute(
            '''
            INSERT INTO club_news (title, category, summary, body, published_date, author, is_pinned)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            ''',
            (title, category, summary, body, pub_date, author, is_pinned),
        )
        conn.commit()
        conn.close()
        flash(f'Published club news: "{title}".', 'success')
    return redirect(next_url)


@app.route('/news/<int:news_id>/pin', methods=['POST'])
def toggle_club_news_pin(news_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), '/#news')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to manage club news.', 'error')
        return redirect(next_url)

    conn = get_db()
    row = conn.execute('SELECT id, title, is_pinned FROM club_news WHERE id = ?', (news_id,)).fetchone()
    if not row:
        conn.close()
        flash('News item not found.', 'error')
        return redirect(next_url)
    new_pin = 0 if row['is_pinned'] else 1
    conn.execute(
        'UPDATE club_news SET is_pinned = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
        (new_pin, news_id),
    )
    conn.commit()
    conn.close()
    action_label = 'Pinned' if new_pin else 'Unpinned'
    flash(f'{action_label} "{row["title"]}".', 'success')
    return redirect(next_url)


@app.route('/news/<int:news_id>/delete', methods=['POST'])
def delete_club_news(news_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), '/#news')
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to delete club news.', 'error')
        return redirect(next_url)

    conn = get_db()
    row = conn.execute('SELECT title FROM club_news WHERE id = ?', (news_id,)).fetchone()
    if not row:
        conn.close()
        flash('News item not found.', 'error')
        return redirect(next_url)
    conn.execute('DELETE FROM club_news WHERE id = ?', (news_id,))
    conn.commit()
    conn.close()
    flash(f'Deleted news item: "{row["title"]}".', 'success')
    return redirect(next_url)


# ==========================================
# 2027 CALENDAR & BOOKING ROUTES
# ==========================================

@app.route('/calendar/request', methods=['POST'])
def submit_fixture_request():
    conn_auth = get_db()
    allowed = can_access_calendar(conn_auth)
    active_year = get_active_season_year(conn_auth)
    conn_auth.close()
    if not allowed:
        abort(404)

    if not verify_csrf_and_origin():
        flash('Session verification failed. Please refresh and submit again.', 'error')
        return redirect(url_for('index', view='calendar'))

    slot_date = request.form.get('slot_date', '').strip()
    visiting_club = request.form.get('visiting_club', '').strip()[:120]
    if not visiting_club or visiting_club == '__other__':
        visiting_club = request.form.get('visiting_club_custom', '').strip()[:120]
    contact_name = request.form.get('contact_name', '').strip()[:120]
    contact_email = request.form.get('contact_email', '').strip()[:160]
    contact_phone = request.form.get('contact_phone', '').strip()[:40]
    preferred_venue = request.form.get('preferred_venue', 'Home').strip()
    venue_address = request.form.get('venue_address', '').strip()[:300]
    competition = (request.form.get('competition', '') or request.form.get('format_rinks', '')).strip()[:120]
    proposed_time = request.form.get('proposed_time', '').strip()[:30]
    notes = request.form.get('notes', '').strip()[:800]

    season_start, season_end = get_season_bounds(active_year)
    range_label = get_season_range_label(active_year)

    try:
        parsed_date = date.fromisoformat(slot_date)
    except ValueError:
        flash('Invalid date selected.', 'error')
        return redirect(url_for('index', view='calendar'))

    if not (season_start <= parsed_date <= season_end):
        flash(f'Selected date is outside the {active_year} season ({range_label}).', 'error')
        return redirect(url_for('index', view='calendar'))

    if not visiting_club:
        flash('Please provide an Opposing Club Name.', 'error')
        return redirect(url_for('index', view='calendar'))

    if preferred_venue not in ('Home', 'Away'):
        preferred_venue = 'Home'
    if preferred_venue != 'Away':
        venue_address = ''

    if competition in ('Club', 'Club Event'):
        competition = 'Club Event'
    elif competition not in ('NCL', 'Friendly'):
        competition = 'NCL'
    bowling_format = normalize_bowling_format(request.form.get('bowling_format', DEFAULT_BOWLING_FORMAT), competition)

    if not proposed_time:
        # Saturday (5) / Sunday (6) default 14:00; weekdays default 18:30
        proposed_time = '14:00' if parsed_date.weekday() in (5, 6) else '18:30'

    conn = get_db()
    try:
        # Enforce server-side immutability of already-saved Fixture Secretary details:
        # existing non-blank values cannot be modified here; only blank fields may be filled in.
        if competition != 'Club Event':
            existing_sec = find_club_secretary_row(conn, visiting_club)
            ex_name = (existing_sec['contact_name'] or '').strip() if existing_sec else ''
            ex_email = (existing_sec['contact_email'] or '').strip() if existing_sec else ''
            ex_phone = (existing_sec['contact_phone'] or '').strip() if existing_sec else ''
            ex_addr = (existing_sec['address'] or '').strip() if existing_sec else ''

            if ex_name:
                contact_name = ex_name
            if ex_email:
                contact_email = ex_email
            elif contact_email and not re.match(r'^[^@\s]+@[^@\s]+\.[^@\s]+$', contact_email):
                conn.close()
                flash('Please enter a valid email address.', 'error')
                return redirect(url_for('index', view='calendar'))
            if ex_phone:
                contact_phone = ex_phone
            if preferred_venue == 'Away':
                if ex_addr:
                    venue_address = ex_addr
        else:
            contact_name = ''
            contact_email = ''
            contact_phone = ''
            venue_address = ''

        cursor = conn.cursor()
        cursor.execute('BEGIN IMMEDIATE')
        slot = cursor.execute(
            'SELECT state FROM calendar_slots WHERE slot_date = ?',
            (slot_date,)
        ).fetchone()

        if not slot or slot['state'] != 'Available':
            conn.rollback()
            conn.close()
            flash('Sorry, that date is no longer available for new fixture requests.', 'error')
            return redirect(url_for('index', view='calendar'))

        if competition != 'Club Event':
            # Save any newly filled blank fields to club_secretaries without modifying existing values
            fill_blank_club_secretary_details(
                conn,
                visiting_club,
                contact_name,
                contact_email,
                contact_phone,
                address=venue_address if preferred_venue == 'Away' else '',
            )

        cursor.execute('''
            INSERT INTO fixture_requests (
                slot_date, visiting_club, contact_name, contact_email, contact_phone,
                preferred_venue, venue_address, format_rinks, bowling_format, proposed_time, notes, status
            )
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'Pending')
        ''', (
            slot_date, visiting_club, contact_name, contact_email, contact_phone,
            preferred_venue, venue_address, competition, bowling_format, proposed_time, notes
        ))
        req_id = cursor.lastrowid

        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Pending Request',
                is_visible = 1,
                active_request_id = ?,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (req_id, slot_date))
        conn.commit()
    except Exception:
        conn.rollback()
        conn.close()
        flash('Could not save your fixture request. Please try again.', 'error')
        return redirect(url_for('index', view='calendar'))
    conn.close()

    flash(
        f'Fixture request for {format_pretty_date(slot_date)} submitted by {visiting_club}! '
        f'The slot is now marked Pending Request while Northwick\'s Fixtures Secretary reviews it.',
        'success'
    )
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar/slot/update', methods=['POST'])
def update_calendar_slot():
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required.', 'error')
        return redirect(url_for('index', view='calendar'))

    slot_date = request.form.get('slot_date', '').strip()
    try:
        parsed_date = date.fromisoformat(slot_date)
    except ValueError:
        flash('Invalid date.', 'error')
        return redirect(url_for('index', view='calendar'))

    conn = get_db()
    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    if not (season_start <= parsed_date <= season_end):
        conn.close()
        flash(f'Date is outside the {active_year} season.', 'error')
        return redirect(url_for('index', view='calendar'))

    action = request.form.get('action', 'save').strip()
    state = request.form.get('state', 'Available').strip()
    if state not in SLOT_STATES:
        state = 'Available'

    venue_preference = request.form.get('venue_preference', 'Either').strip()
    if venue_preference not in VENUE_PREFERENCES:
        venue_preference = 'Either'

    opponent = request.form.get('opponent', '').strip()[:120]
    if not opponent or opponent == '__other__':
        opponent = request.form.get('opponent_custom', '').strip()[:120]
    venue = request.form.get('venue', 'Home').strip()
    if venue not in ('Home', 'Away', 'Flexible', ''):
        venue = 'Home'
    match_type = request.form.get('match_type', 'Friendly').strip()
    if match_type in ('Club', 'Club Event'):
        match_type = 'Club Event'
    elif match_type not in ('NCL', 'Friendly'):
        match_type = 'Friendly'
    bowling_format = normalize_bowling_format(request.form.get('bowling_format', DEFAULT_BOWLING_FORMAT), match_type)

    start_time = request.form.get('start_time', '').strip()[:30]
    event_title = request.form.get('event_title', '').strip()[:120]
    venue_address = request.form.get('venue_address', '').strip()[:300]
    public_notes = request.form.get('public_notes', '').strip()[:500]
    internal_notes = request.form.get('internal_notes', '').strip()[:800]

    # Unify Competition 'Club Event' with Slot State 'Club Event'
    if state == 'Confirmed' and match_type == 'Club Event':
        state = 'Club Event'
        event_title = opponent or event_title or 'Club Event'
        bowling_format = ''

    cursor = conn.cursor()

    if action == 'hide_date':
        slot_row = cursor.execute('SELECT is_target_day FROM calendar_slots WHERE slot_date = ?', (slot_date,)).fetchone()
        if slot_row and slot_row['is_target_day'] == 0:
            unlink_unplayed_fixture_for_slot(conn, slot_date)
            cursor.execute('''
                UPDATE fixture_requests
                SET status = 'Cancelled', resolved_at = CURRENT_TIMESTAMP
                WHERE slot_date = ? AND status = 'Pending'
            ''', (slot_date,))
            cursor.execute('''
                UPDATE calendar_slots
                SET state = 'Available',
                    is_visible = 0,
                    opponent = '',
                    venue = '',
                    venue_address = '',
                    format_rinks = '',
                    bowling_format = ?,
                    start_time = '',
                    event_title = '',
                    public_notes = '',
                    active_request_id = NULL,
                    updated_at = CURRENT_TIMESTAMP
                WHERE slot_date = ?
            ''', (DEFAULT_BOWLING_FORMAT, slot_date))
            conn.commit()
            conn.close()
            flash(f'{format_pretty_date(slot_date)} hidden from the default calendar view.', 'success')
            return redirect(url_for('index', view='calendar'))

    if action in ('delete_booking', 'cancel_fixture'):
        # Delete any booking (Confirmed fixture, Pending Request, Club Event, or Blocked) and reopen date as Available
        unlink_unplayed_fixture_for_slot(conn, slot_date)
        cursor.execute('''
            UPDATE fixture_requests
            SET status = 'Cancelled', resolved_at = CURRENT_TIMESTAMP
            WHERE slot_date = ? AND status = 'Pending'
        ''', (slot_date,))
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Available',
                is_visible = 1,
                opponent = '',
                venue = '',
                venue_address = '',
                match_type = 'Friendly',
                format_rinks = '',
                bowling_format = ?,
                start_time = '',
                event_title = '',
                public_notes = '',
                internal_notes = '',
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (DEFAULT_BOWLING_FORMAT, slot_date))
        conn.commit()
        conn.close()
        flash(f'Booking on {format_pretty_date(slot_date)} deleted and slot reopened as Available.', 'success')
        return redirect(url_for('index', view='calendar'))

    if state == 'Confirmed':
        if not opponent:
            conn.close()
            flash('Please enter an Opponent name when setting a slot to Confirmed.', 'error')
            return redirect(url_for('index', view='calendar'))
        eff_venue = venue if venue in ('Home', 'Away') else 'Home'
        eff_addr = venue_address if eff_venue == 'Away' else ''
        if eff_venue == 'Away' and match_type not in ('Club', 'Club Event'):
            if eff_addr:
                upsert_club_address_only(conn, opponent, eff_addr)
            else:
                eff_addr = resolve_away_address('', opponent, get_club_addresses_map(conn), prefer_directory=True)
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Confirmed',
                is_visible = 1,
                venue_preference = ?,
                opponent = ?,
                venue = ?,
                venue_address = ?,
                match_type = ?,
                format_rinks = '',
                bowling_format = ?,
                start_time = ?,
                event_title = '',
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (
            venue_preference, opponent, eff_venue, eff_addr, match_type,
            bowling_format, start_time, public_notes, internal_notes, slot_date
        ))
        sync_confirmed_slot_to_fixtures(conn, slot_date, opponent, eff_venue, match_type, start_time, '', eff_addr, notes=public_notes, bowling_format=bowling_format)
    elif state == 'Available':
        unlink_unplayed_fixture_for_slot(conn, slot_date)
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Available',
                is_visible = 1,
                venue_preference = ?,
                opponent = '',
                venue = '',
                venue_address = '',
                format_rinks = '',
                bowling_format = ?,
                start_time = '',
                event_title = '',
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (venue_preference, DEFAULT_BOWLING_FORMAT, public_notes, internal_notes, slot_date))
    elif state == 'Club Event':
        clean_title = event_title or 'Club Event'
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Club Event',
                is_visible = 1,
                venue_preference = ?,
                opponent = '',
                venue = 'Home',
                venue_address = '',
                match_type = 'Club Event',
                format_rinks = '',
                bowling_format = '',
                start_time = ?,
                event_title = ?,
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (venue_preference, start_time, clean_title, public_notes, internal_notes, slot_date))
        sync_confirmed_slot_to_fixtures(conn, slot_date, clean_title, 'Home', 'Club Event', start_time, '', '', notes=public_notes, bowling_format='')
    elif state == 'Blocked':
        unlink_unplayed_fixture_for_slot(conn, slot_date)
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Blocked',
                is_visible = 1,
                venue_preference = ?,
                opponent = '',
                venue = '',
                venue_address = '',
                format_rinks = '',
                bowling_format = '',
                start_time = ?,
                event_title = ?,
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (venue_preference, start_time, event_title or 'Blocked', public_notes, internal_notes, slot_date))
    else:
        # Pending Request manual override
        eff_addr = venue_address if venue == 'Away' else ''
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Pending Request',
                is_visible = 1,
                venue_preference = ?,
                opponent = ?,
                venue = ?,
                venue_address = ?,
                match_type = ?,
                format_rinks = '',
                bowling_format = ?,
                start_time = ?,
                public_notes = ?,
                internal_notes = ?,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (
            venue_preference, opponent, venue, eff_addr, match_type,
            bowling_format, start_time, public_notes, internal_notes, slot_date
        ))

    conn.commit()
    conn.close()
    flash(f'Updated {format_pretty_date(slot_date)} ({state}).', 'success')
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar/add_date', methods=['POST'])
def add_calendar_date():
    """Makes a hidden non-match day (Mon/Wed/Fri/Sat) visible on the active season calendar as Available."""
    conn_auth = get_db()
    allowed = can_access_calendar(conn_auth)
    conn_auth.close()
    if not allowed:
        abort(404)

    if not verify_csrf_and_origin():
        flash('Session expired or invalid form submission. Please try again.', 'error')
        return redirect(url_for('index', view='calendar'))

    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(url_for('index', view='calendar'))

    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    range_long = get_season_range_long(active_year)

    slot_date = request.form.get('slot_date', '').strip()
    try:
        parsed_date = date.fromisoformat(slot_date)
    except ValueError:
        conn.close()
        flash(f'Please pick a valid date between {range_long}.', 'error')
        return redirect(url_for('index', view='calendar'))

    if not (season_start <= parsed_date <= season_end):
        conn.close()
        flash(f'Selected date must be between {range_long}.', 'error')
        return redirect(url_for('index', view='calendar'))

    cursor = conn.cursor()
    existing = cursor.execute(
        'SELECT state, is_visible FROM calendar_slots WHERE slot_date = ?',
        (slot_date,)
    ).fetchone()

    if existing and existing['is_visible'] == 1:
        conn.close()
        flash(f'{format_pretty_date(slot_date)} is already shown on the {active_year} calendar ({existing["state"]}).', 'success')
        return redirect(url_for('index', view='calendar'))

    if existing:
        cursor.execute('''
            UPDATE calendar_slots
            SET is_visible = 1,
                state = CASE WHEN state IN ('Blocked / Club Event', 'Blocked') AND LOWER(TRIM(COALESCE(event_title, ''))) IN ('', 'non-match day') THEN 'Available' ELSE state END,
                event_title = CASE WHEN LOWER(TRIM(COALESCE(event_title, ''))) = 'non-match day' THEN '' ELSE event_title END,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (slot_date,))
    else:
        wd = parsed_date.weekday()
        is_target = 1 if wd in TARGET_WEEKDAYS else 0
        cursor.execute('''
            INSERT INTO calendar_slots (slot_date, day_of_week, is_target_day, is_visible, state, venue_preference, event_title)
            VALUES (?, ?, ?, 1, 'Available', 'Either', '')
        ''', (slot_date, DAY_NAMES[wd], is_target))

    conn.commit()
    conn.close()
    flash(f'Added {format_pretty_date(slot_date)} to the {active_year} calendar as Available!', 'success')
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar/request/<int:req_id>/approve', methods=['POST'])
def approve_fixture_request(req_id):
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required.', 'error')
        return redirect(url_for('index', view='calendar'))

    conn = get_db()
    cursor = conn.cursor()
    req = cursor.execute('SELECT * FROM fixture_requests WHERE id = ?', (req_id,)).fetchone()
    if not req:
        conn.close()
        flash('Fixture request not found.', 'error')
        return redirect(url_for('index', view='calendar'))

    slot_date = req['slot_date']
    opponent = request.form.get('opponent', '').strip()[:120] or req['visiting_club']
    venue = request.form.get('venue', '').strip()
    if venue not in ('Home', 'Away'):
        venue = req['preferred_venue'] if req['preferred_venue'] in ('Home', 'Away') else 'Home'
    match_type = infer_match_type(req['format_rinks'] or '', request.form.get('match_type', '').strip())
    req_bf = (req['bowling_format'] if 'bowling_format' in req.keys() else '') or DEFAULT_BOWLING_FORMAT
    bowling_format = normalize_bowling_format(request.form.get('bowling_format', '').strip() or req_bf, match_type)
    start_time = request.form.get('start_time', '').strip()[:30] or req['proposed_time']
    raw_addr = request.form.get('venue_address', '').strip()[:300] or (req['venue_address'] if 'venue_address' in req.keys() else '') or ''
    venue_address = raw_addr if venue == 'Away' else ''
    public_notes = request.form.get('public_notes', '').strip()[:500]
    internal_notes = request.form.get('internal_notes', '').strip()[:800]

    # Preserve any visiting club contact info inside internal notes for secretary reference
    contact_bits = []
    if req['contact_name']:
        contact_bits.append(req['contact_name'])
    if req['contact_email']:
        contact_bits.append(req['contact_email'])
    if req['contact_phone']:
        contact_bits.append(req['contact_phone'])
    contact_summary = f"Contact: {' | '.join(contact_bits)}" if contact_bits else ''
    if internal_notes and contact_summary:
        combined_internal = f"{internal_notes}\n{contact_summary}".strip()
    else:
        combined_internal = internal_notes or contact_summary or (req['notes'] or '')

    cursor.execute('''
        UPDATE fixture_requests
        SET status = 'Approved', secretary_note = ?, resolved_at = CURRENT_TIMESTAMP
        WHERE id = ?
    ''', (internal_notes, req_id))

    if match_type == 'Club Event':
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Club Event',
                is_visible = 1,
                opponent = '',
                venue = ?,
                venue_address = '',
                match_type = 'Club Event',
                format_rinks = '',
                bowling_format = '',
                start_time = ?,
                event_title = ?,
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (venue, start_time, opponent, public_notes, combined_internal, slot_date))

        sync_confirmed_slot_to_fixtures(conn, slot_date, opponent, venue, 'Club Event', start_time, '', '', notes=public_notes, bowling_format='')
    else:
        if venue == 'Away':
            if venue_address:
                upsert_club_address_only(conn, opponent, venue_address)
            else:
                venue_address = resolve_away_address('', opponent, get_club_addresses_map(conn), prefer_directory=True)
        cursor.execute('''
            UPDATE calendar_slots
            SET state = 'Confirmed',
                is_visible = 1,
                opponent = ?,
                venue = ?,
                venue_address = ?,
                match_type = ?,
                format_rinks = '',
                bowling_format = ?,
                start_time = ?,
                event_title = '',
                public_notes = ?,
                internal_notes = ?,
                active_request_id = NULL,
                updated_at = CURRENT_TIMESTAMP
            WHERE slot_date = ?
        ''', (opponent, venue, venue_address, match_type, bowling_format, start_time, public_notes, combined_internal, slot_date))

        sync_confirmed_slot_to_fixtures(conn, slot_date, opponent, venue, match_type, start_time, '', venue_address, notes=public_notes, bowling_format=bowling_format)

        if request.form.get('save_secretary') == '1':
            upsert_club_secretary(
                conn,
                opponent,
                req['contact_name'],
                req['contact_email'],
                req['contact_phone'],
                address=venue_address,
                overwrite_blank=False,
            )

    conn.commit()
    conn.close()

    if match_type == 'Club Event':
        flash(f'Approved! Saved Club Event "{opponent}" on {format_pretty_date(slot_date)}.', 'success')
    else:
        flash(f'Approved! Confirmed fixture {opponent} ({venue}) on {format_pretty_date(slot_date)} and linked to Score Tracker.', 'success')
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar/request/<int:req_id>/decline', methods=['POST'])
def decline_fixture_request(req_id):
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required.', 'error')
        return redirect(url_for('index', view='calendar'))

    next_state = request.form.get('next_state', 'Available').strip()
    if next_state not in ('Available', 'Club Event', 'Blocked'):
        next_state = 'Available'
    secretary_note = request.form.get('secretary_note', '').strip()[:500]
    event_title = request.form.get('event_title', '').strip()[:120]

    conn = get_db()
    cursor = conn.cursor()
    req = cursor.execute('SELECT * FROM fixture_requests WHERE id = ?', (req_id,)).fetchone()
    if not req:
        conn.close()
        flash('Fixture request not found.', 'error')
        return redirect(url_for('index', view='calendar'))

    slot_date = req['slot_date']
    cursor.execute('''
        UPDATE fixture_requests
        SET status = 'Declined', secretary_note = ?, resolved_at = CURRENT_TIMESTAMP
        WHERE id = ?
    ''', (secretary_note, req_id))

    eff_title = ''
    if next_state == 'Club Event':
        eff_title = event_title or 'Club Event'
    elif next_state == 'Blocked':
        eff_title = event_title or 'Blocked'

    cursor.execute('''
        UPDATE calendar_slots
        SET state = ?,
            event_title = ?,
            active_request_id = NULL,
            updated_at = CURRENT_TIMESTAMP
        WHERE slot_date = ?
    ''', (next_state, eff_title, slot_date))

    if next_state == 'Club Event':
        sync_confirmed_slot_to_fixtures(conn, slot_date, eff_title, 'Home', 'Club Event', '', '', '')
    else:
        unlink_unplayed_fixture_for_slot(conn, slot_date)

    conn.commit()
    conn.close()

    flash(f'Request from {req["visiting_club"]} declined. {format_pretty_date(slot_date)} is now {next_state}.', 'success')
    return redirect(url_for('index', view='calendar'))


@app.route('/calendar/export.ics')
def export_calendar_ics():
    """Exports all Confirmed active-season fixtures as a standard RFC 5545 .ics calendar file."""
    conn = get_db()
    if not can_access_calendar(conn):
        conn.close()
        abort(404)
    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    addr_map = get_club_addresses_map(conn)
    confirmed = conn.execute('''
        SELECT slot_date, opponent, venue, venue_address, match_type, start_time, public_notes
        FROM calendar_slots
        WHERE state = 'Confirmed' AND slot_date >= ? AND slot_date <= ?
        ORDER BY slot_date ASC
    ''', (season_start.isoformat(), season_end.isoformat())).fetchall()
    conn.close()

    now_utc = datetime.utcnow().strftime('%Y%m%dT%H%M%SZ')
    lines = [
        'BEGIN:VCALENDAR',
        'VERSION:2.0',
        f'PRODID:-//Northwick Bowling Club//{active_year} Season Fixtures//EN',
        'CALSCALE:GREGORIAN',
        'METHOD:PUBLISH',
        f'X-WR-CALNAME:Northwick Bowling Club {active_year} Fixtures',
        'X-WR-TIMEZONE:Europe/London',
    ]

    for row in confirmed:
        dt = date.fromisoformat(row['slot_date'])
        opp = row['opponent'] or 'TBC'
        venue = row['venue'] or 'Home'
        mtype = row['match_type'] or 'Friendly'
        notes = row['public_notes'] or ''
        away_addr = resolve_away_address(row['venue_address'] or '', opp, addr_map, prefer_directory=True) if venue == 'Away' else ''
        match_addr = HOME_GROUND_ADDRESS if venue == 'Home' else away_addr
        summary = f"Northwick BC vs {opp} ({venue} - {mtype})"
        location = (
            HOME_GROUND_ADDRESS
            if venue == 'Home'
            else (away_addr or f"{opp} Bowling Club")
        )
        desc_parts = [f"Northwick Bowling Club vs {opp}", f"Venue: {venue}", f"Competition: {mtype}"]
        if match_addr:
            desc_parts.append(f"Address: {match_addr}")
            desc_parts.append(f"Google Maps: {build_google_maps_url(match_addr)}")
        if notes:
            desc_parts.append(f"Notes: {notes}")
        description = "\n".join(desc_parts)

        hm = parse_start_time_hm(row['start_time'])
        uid = f"nbc-{active_year}-{row['slot_date']}@northwickbowlingclub.uk"

        lines.append('BEGIN:VEVENT')
        lines.append(f'UID:{ics_escape(uid)}')
        lines.append(f'DTSTAMP:{now_utc}')
        if hm:
            start_dt = datetime(dt.year, dt.month, dt.day, hm[0], hm[1])
            end_dt = start_dt + timedelta(hours=3)
            lines.append(f"DTSTART;TZID=Europe/London:{start_dt.strftime('%Y%m%dT%H%M%S')}")
            lines.append(f"DTEND;TZID=Europe/London:{end_dt.strftime('%Y%m%dT%H%M%S')}")
        else:
            next_day = dt + timedelta(days=1)
            lines.append(f"DTSTART;VALUE=DATE:{dt.strftime('%Y%m%d')}")
            lines.append(f"DTEND;VALUE=DATE:{next_day.strftime('%Y%m%d')}")
        lines.append(f'SUMMARY:{ics_escape(summary)}')
        lines.append(f'LOCATION:{ics_escape(location)}')
        lines.append(f'DESCRIPTION:{ics_escape(description)}')
        lines.append('END:VEVENT')

    lines.append('END:VCALENDAR')
    ics_body = '\r\n'.join(lines) + '\r\n'
    return Response(
        ics_body,
        mimetype='text/calendar; charset=utf-8',
        headers={'Content-Disposition': f'attachment; filename="northwick_bc_{active_year}_fixtures.ics"'}
    )


def _csv_safe_cell(val) -> str:
    """Sanitizes a CSV cell value to prevent spreadsheet formula injection."""
    s = '' if val is None else str(val).strip()
    if s and s[0] in ('=', '+', '-', '@', '\t', '\r'):
        return "'" + s
    return s


@app.route('/calendar/export.txt')
def export_calendar_txt():
    """Exports a clean plain-text summary of confirmed active-season fixtures (by date or by club)."""
    conn = get_db()
    if not can_access_calendar(conn):
        conn.close()
        abort(404)
    active_year = get_active_season_year(conn)
    cal_data = get_calendar_2027_data(conn, 'all', 'all_days', 'Confirmed', False, season_year=active_year)
    conn.close()
    sort_by = request.args.get('sort', 'date').strip().lower()
    if sort_by == 'club':
        body = cal_data['fixture_summary_by_club_text'] + '\n'
        fname = f"northwick_bc_{active_year}_fixtures_by_club.txt"
    else:
        body = cal_data['fixture_summary_text'] + '\n'
        fname = f"northwick_bc_{active_year}_fixtures.txt"
    return Response(
        body,
        mimetype='text/plain; charset=utf-8',
        headers={'Content-Disposition': f'attachment; filename="{fname}"'}
    )


@app.route('/calendar/export.csv')
def export_calendar_csv():
    """Exports confirmed active-season fixtures as a CSV file (sorted by date or by club name), including teams without a fixture."""
    conn = get_db()
    if not can_access_calendar(conn):
        conn.close()
        abort(404)
    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    addr_map = get_club_addresses_map(conn)
    known_club_names = get_known_club_names(conn)
    sort_by = request.args.get('sort', 'date').strip().lower()
    confirmed = conn.execute('''
        SELECT slot_date, day_of_week, opponent, venue, venue_address, match_type, bowling_format, start_time, public_notes
        FROM calendar_slots
        WHERE state = 'Confirmed' AND slot_date >= ? AND slot_date <= ?
        ORDER BY slot_date ASC
    ''', (season_start.isoformat(), season_end.isoformat())).fetchall()
    conn.close()

    csv_records = []
    clubs_with_fixture_keys = set()
    for row in confirmed:
        opp = (row['opponent'] or 'TBC').strip()
        venue = (row['venue'] or 'Home').strip()
        mtype = (row['match_type'] or 'Friendly').strip()
        bfmt = normalize_bowling_format(row['bowling_format'] or '', mtype)
        if venue == 'Away':
            ground_addr = resolve_away_address(row['venue_address'] or '', opp, addr_map, prefer_directory=True)
        else:
            ground_addr = HOME_GROUND_ADDRESS
        ckey = normalize_club_key(opp) or opp.lower()
        clubs_with_fixture_keys.add(ckey)
        csv_records.append({
            'date': row['slot_date'],
            'day': row['day_of_week'],
            'club': opp,
            'status': 'Confirmed',
            'start_time': row['start_time'] or '',
            'venue': venue,
            'competition': mtype,
            'bowling_format': bfmt,
            'ground_address': ground_addr,
            'notes': row['public_notes'] or '',
        })

    # Include known clubs that do not yet have a confirmed fixture
    for cname in known_club_names:
        clean_name = (cname or '').strip()
        if not clean_name:
            continue
        ckey = normalize_club_key(clean_name) or clean_name.lower()
        if ckey not in clubs_with_fixture_keys:
            clubs_with_fixture_keys.add(ckey)
            csv_records.append({
                'date': '',
                'day': '',
                'club': clean_name,
                'status': 'No Fixture',
                'start_time': '',
                'venue': '',
                'competition': '',
                'bowling_format': '',
                'ground_address': '',
                'notes': '',
            })

    if sort_by == 'club':
        csv_records.sort(key=lambda r: (r['club'].lower(), 1 if not r['date'] else 0, r['date']))
    else:
        csv_records.sort(key=lambda r: (1 if not r['date'] else 0, r['date'], r['club'].lower()))

    output = io.StringIO()
    writer = csv.writer(output, lineterminator='\r\n')
    writer.writerow([
        'Date',
        'Day',
        'Club Name',
        'Status',
        'Start Time',
        'Venue',
        'Competition',
        'Bowling Format',
        'Ground Address',
        'Notes',
    ])
    for rec in csv_records:
        writer.writerow([
            _csv_safe_cell(rec['date']),
            _csv_safe_cell(rec['day']),
            _csv_safe_cell(rec['club']),
            _csv_safe_cell(rec['status']),
            _csv_safe_cell(rec['start_time']),
            _csv_safe_cell(rec['venue']),
            _csv_safe_cell(rec['competition']),
            _csv_safe_cell(rec['bowling_format']),
            _csv_safe_cell(rec['ground_address']),
            _csv_safe_cell(rec['notes']),
        ])

    fname = (
        f"northwick_bc_{active_year}_fixtures_by_club.csv"
        if sort_by == 'club'
        else f"northwick_bc_{active_year}_fixtures.csv"
    )
    return Response(
        output.getvalue(),
        mimetype='text/csv; charset=utf-8',
        headers={'Content-Disposition': f'attachment; filename="{fname}"'}
    )


# ==========================================
# CLUB FIXTURE SECRETARIES DIRECTORY ROUTES
# ==========================================

@app.route('/secretaries/save', methods=['POST'])
def save_club_secretary():
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='secretaries'))
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required.', 'error')
        return redirect(next_url)

    sec_id = request.form.get('secretary_id', '').strip()
    club_name = request.form.get('club_name', '').strip()[:120]
    contact_name = request.form.get('contact_name', '').strip()[:120]
    contact_email = request.form.get('contact_email', '').strip()[:160]
    contact_phone = request.form.get('contact_phone', '').strip()[:40]
    address = request.form.get('address', '').strip()[:300]
    notes = request.form.get('notes', '').strip()[:400]

    if not club_name:
        flash('Please enter a Team / Club Name.', 'error')
        return redirect(next_url)

    if contact_email and not re.match(r'^[^@\s]+@[^@\s]+\.[^@\s]+$', contact_email):
        flash('Please enter a valid email address (or leave it blank).', 'error')
        return redirect(next_url)

    conn = get_db()
    try:
        cursor = conn.cursor()
        if sec_id and sec_id.isdigit():
            conflict = cursor.execute(
                'SELECT id FROM club_secretaries WHERE club_name = ? COLLATE NOCASE AND id != ?',
                (club_name, int(sec_id))
            ).fetchone()
            if conflict:
                conn.close()
                flash(f'Another entry already exists for "{club_name}". Please edit that entry instead.', 'error')
                return redirect(next_url)
            cursor.execute('''
                UPDATE club_secretaries
                SET club_name = ?, contact_name = ?, contact_email = ?, contact_phone = ?, address = ?, notes = ?, updated_at = CURRENT_TIMESTAMP
                WHERE id = ?
            ''', (club_name, contact_name, contact_email, contact_phone, address, notes, int(sec_id)))
            if cursor.rowcount == 0:
                upsert_club_secretary(conn, club_name, contact_name, contact_email, contact_phone, notes, address=address, overwrite_blank=True)
            else:
                sync_club_ground_address_to_records(conn, club_name, address)
        else:
            upsert_club_secretary(conn, club_name, contact_name, contact_email, contact_phone, notes, address=address, overwrite_blank=False)
        conn.commit()
    except sqlite3.IntegrityError:
        conn.rollback()
        conn.close()
        flash(f'A team details entry already exists for "{club_name}".', 'error')
        return redirect(next_url)
    conn.close()

    flash(f'Saved team details for {club_name}.', 'success')
    return redirect(next_url)


@app.route('/secretaries/delete/<int:sec_id>', methods=['POST'])
def delete_club_secretary(sec_id):
    next_url = _safe_local_next_url(request.form.get('next_url', ''), url_for('index', view='secretaries'))
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary authorization required.', 'error')
        return redirect(next_url)

    conn = get_db()
    conn.execute('DELETE FROM club_secretaries WHERE id = ?', (sec_id,))
    conn.commit()
    conn.close()

    flash('Team details entry removed.', 'success')
    return redirect(next_url)


@app.route('/api/club-secretary', methods=['GET'])
def lookup_club_secretary():
    """Protected JSON lookup for auto-populating club secretary details in Secretary Mode."""
    if not is_secretary():
        resp = jsonify({'error': 'Secretary authorization required'})
        resp.status_code = 401
        resp.headers['Cache-Control'] = 'no-store'
        return resp

    club_query = request.args.get('club', '').strip()[:120]
    if not club_query:
        resp = jsonify({'found': False})
        resp.headers['Cache-Control'] = 'no-store'
        return resp

    conn = get_db()
    rows = get_club_secretaries(conn)
    conn.close()

    q_lower = club_query.lower()
    q_norm = normalize_club_key(club_query)
    matched = None
    for s in rows:
        if not s['has_details']:
            continue
        if s['club_name'].strip().lower() == q_lower or (q_norm and normalize_club_key(s['club_name']) == q_norm):
            matched = s
            break

    if matched:
        resp = jsonify({
            'found': True,
            'club_name': matched['club_name'],
            'contact_name': matched['contact_name'],
            'contact_email': matched['contact_email'],
            'contact_phone': matched['contact_phone'],
            'address': matched['address'],
        })
    else:
        resp = jsonify({'found': False})
    resp.headers['Cache-Control'] = 'no-store'
    return resp


# ==========================================
# EXISTING SCORE TRACKER & FIXTURES ROUTES
# ==========================================

@app.route('/add', methods=['POST'])
def add_match():
    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(url_for('index', view='record'))

    match_date = request.form.get('match_date')
    opponent = request.form.get('opponent', '').strip()
    if opponent == '__other__':
        opponent = request.form.get('opponent_custom', '').strip()

    venue = request.form.get('venue', 'Home').strip()
    match_type = request.form.get('match_type', 'NCL').strip()

    if venue not in ('Home', 'Away'):
        venue = 'Home'
    if match_type not in ('NCL', 'Friendly'):
        match_type = 'NCL'

    if not match_date or not opponent:
        conn.close()
        flash('Please fill in both Match Date and Opponent name.', 'error')
        return redirect(url_for('index', view='record'))

    try:
        r1_h = int(request.form.get('r1_h', 0))
        r1_a = int(request.form.get('r1_a', 0))
        r2_h = int(request.form.get('r2_h', 0))
        r2_a = int(request.form.get('r2_a', 0))
        r3_h = int(request.form.get('r3_h', 0))
        r3_a = int(request.form.get('r3_a', 0))
        r4_h = int(request.form.get('r4_h', 0))
        r4_a = int(request.form.get('r4_a', 0))
    except (ValueError, TypeError):
        conn.close()
        flash('Please enter valid numeric scores for all rinks.', 'error')
        return redirect(url_for('index', view='record'))

    scores = [(r1_h, r1_a), (r2_h, r2_a), (r3_h, r3_a), (r4_h, r4_a)]
    home_pts, away_pts = calculate_points(scores)

    cursor = conn.cursor()
    cursor.execute('''
        INSERT INTO matches (
            match_date, opponent, venue, match_type,
            rink1_home, rink1_away,
            rink2_home, rink2_away,
            rink3_home, rink3_away,
            rink4_home, rink4_away,
            home_points, away_points
        )
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
    ''', (match_date, opponent, venue, match_type, r1_h, r1_a, r2_h, r2_a, r3_h, r3_a, r4_h, r4_a, home_pts, away_pts))
    new_match_id = cursor.lastrowid

    # Link to fixtures table
    fixture_id = request.form.get('fixture_id', '').strip()
    if fixture_id and fixture_id.isdigit():
        cursor.execute('UPDATE fixtures SET match_id = ? WHERE id = ?', (new_match_id, int(fixture_id)))
    else:
        cursor.execute('''
            UPDATE fixtures
            SET match_id = ?
            WHERE COALESCE(archived, 0) = 0 AND fixture_date = ? AND opponent = ? AND (match_id IS NULL OR match_id = 0)
        ''', (new_match_id, match_date, opponent))

    # Link to 2027 calendar_slots if applicable
    calendar_date = request.form.get('calendar_date', '').strip() or match_date
    cursor.execute('''
        UPDATE calendar_slots
        SET match_id = ?
        WHERE slot_date = ? AND state = 'Confirmed' AND (opponent = ? OR ? != '')
    ''', (new_match_id, calendar_date, opponent, request.form.get('calendar_date', '').strip()))

    conn.commit()
    conn.close()

    h_disp = int(home_pts) if home_pts.is_integer() else home_pts
    a_disp = int(away_pts) if away_pts.is_integer() else away_pts
    flash(f'Match vs {opponent} recorded! Result: Northwick {h_disp} - {a_disp} {opponent}.', 'success')
    return redirect(url_for('index', view='results'))


@app.route('/upload_fixtures', methods=['POST'])
def upload_fixtures():
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to upload fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()

    fixtures_text = request.form.get('fixtures_text', '').strip()

    if 'fixtures_file' in request.files:
        uploaded_file = request.files['fixtures_file']
        if uploaded_file and uploaded_file.filename != '':
            try:
                content = uploaded_file.read().decode('utf-8', errors='ignore')
                if content.strip():
                    fixtures_text = content + "\n" + fixtures_text
            except Exception as e:
                conn.close()
                flash(f'Error reading uploaded file: {str(e)}', 'error')
                return redirect(url_for('index', view='fixtures'))

    if not fixtures_text.strip():
        conn.close()
        flash('No fixture data provided. Please upload a file or paste fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    parsed_fixtures = parse_fixtures_text(fixtures_text)
    if not parsed_fixtures:
        conn.close()
        flash('Could not parse any fixtures. Please check the format (Date, Opponent, Venue, Type).', 'error')
        return redirect(url_for('index', view='fixtures'))

    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)
    addr_map = get_club_addresses_map(conn)

    cursor = conn.cursor()
    inserted_count = 0
    for f in parsed_fixtures:
        away_addr = f.get('venue_address', '').strip()[:300] if f['venue'] == 'Away' else ''
        if f['venue'] == 'Away' and f['match_type'] not in ('Club', 'Club Event'):
            dir_addr = resolve_away_address('', f['opponent'], addr_map, prefer_directory=True)
            if dir_addr:
                away_addr = dir_addr
            elif away_addr:
                upsert_club_address_only(conn, f['opponent'], away_addr)
                addr_map[f['opponent'].strip().lower()] = away_addr
                nk = normalize_club_key(f['opponent'])
                if nk:
                    addr_map[nk] = away_addr
        cursor.execute('''
            INSERT INTO fixtures (fixture_date, opponent, venue, match_type, venue_address)
            VALUES (?, ?, ?, ?, ?)
        ''', (f['fixture_date'], f['opponent'], f['venue'], f['match_type'], away_addr))
        new_fid = cursor.lastrowid
        # If the fixture falls in the active season calendar window, also sync that slot on the calendar
        try:
            fdt = date.fromisoformat(f['fixture_date'])
            if season_start <= fdt <= season_end:
                if f['match_type'] in ('Club', 'Club Event'):
                    cursor.execute('''
                        UPDATE calendar_slots
                        SET state = 'Club Event',
                            is_visible = 1,
                            opponent = '',
                            venue = ?,
                            venue_address = '',
                            match_type = 'Club Event',
                            event_title = ?,
                            fixture_id = ?,
                            updated_at = CURRENT_TIMESTAMP
                        WHERE slot_date = ?
                    ''', (f['venue'], f['opponent'], new_fid, f['fixture_date']))
                else:
                    cursor.execute('''
                        UPDATE calendar_slots
                        SET state = 'Confirmed',
                            is_visible = 1,
                            opponent = ?,
                            venue = ?,
                            venue_address = ?,
                            match_type = ?,
                            event_title = '',
                            fixture_id = ?,
                            updated_at = CURRENT_TIMESTAMP
                        WHERE slot_date = ?
                    ''', (f['opponent'], f['venue'], away_addr, f['match_type'], new_fid, f['fixture_date']))
                cursor.execute('UPDATE fixtures SET calendar_date = ? WHERE id = ?', (f['fixture_date'], new_fid))
        except ValueError:
            pass
        inserted_count += 1
    conn.commit()
    conn.close()

    flash(f'Successfully imported {inserted_count} fixture(s)!', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/fixtures/add', methods=['POST'])
def add_single_fixture():
    """Adds a single Fixture or Club Event directly from the Fixtures page (Secretary Mode only)."""
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to add fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()

    fixture_date = normalize_match_date(request.form.get('fixture_date', '').strip())
    opponent = request.form.get('opponent', '').strip()[:120]
    if not opponent or opponent == '__other__':
        opponent = request.form.get('opponent_custom', '').strip()[:120]
    venue = 'Away' if request.form.get('venue', 'Home').strip() == 'Away' else 'Home'
    match_type = request.form.get('match_type', 'NCL').strip()
    if match_type in ('Club', 'Club Event'):
        match_type = 'Club Event'
    elif match_type not in ('NCL', 'Friendly'):
        match_type = 'NCL'
    bowling_format = normalize_bowling_format(request.form.get('bowling_format', DEFAULT_BOWLING_FORMAT), match_type)
    start_time = request.form.get('start_time', '').strip()[:30]
    venue_address = request.form.get('venue_address', '').strip()[:300] if venue == 'Away' else ''
    notes = request.form.get('notes', '').strip()[:500]

    if not fixture_date or not opponent:
        conn.close()
        flash('Please provide both a Date and Team / Event Name.', 'error')
        return redirect(url_for('index', view='fixtures'))

    if venue == 'Away' and match_type != 'Club Event':
        if venue_address:
            upsert_club_address_only(conn, opponent, venue_address)
        else:
            venue_address = resolve_away_address('', opponent, get_club_addresses_map(conn), prefer_directory=True)

    active_year = get_active_season_year(conn)
    season_start, season_end = get_season_bounds(active_year)

    cursor = conn.cursor()
    cursor.execute('''
        INSERT INTO fixtures (fixture_date, opponent, venue, match_type, bowling_format, start_time, venue_address, notes)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
    ''', (fixture_date, opponent, venue, match_type, bowling_format, start_time, venue_address, notes))
    new_fid = cursor.lastrowid

    try:
        fdt = date.fromisoformat(fixture_date)
        if season_start <= fdt <= season_end:
            if match_type == 'Club Event':
                cursor.execute('''
                    UPDATE calendar_slots
                    SET state = 'Club Event',
                        is_visible = 1,
                        opponent = '',
                        venue = ?,
                        venue_address = '',
                        match_type = 'Club Event',
                        bowling_format = '',
                        start_time = ?,
                        event_title = ?,
                        public_notes = ?,
                        fixture_id = ?,
                        updated_at = CURRENT_TIMESTAMP
                    WHERE slot_date = ?
                ''', (venue, start_time, opponent, notes, new_fid, fixture_date))
            else:
                cursor.execute('''
                    UPDATE calendar_slots
                    SET state = 'Confirmed',
                        is_visible = 1,
                        opponent = ?,
                        venue = ?,
                        venue_address = ?,
                        match_type = ?,
                        bowling_format = ?,
                        start_time = ?,
                        event_title = '',
                        public_notes = ?,
                        fixture_id = ?,
                        updated_at = CURRENT_TIMESTAMP
                    WHERE slot_date = ?
                ''', (opponent, venue, venue_address, match_type, bowling_format, start_time, notes, new_fid, fixture_date))
            cursor.execute('UPDATE fixtures SET calendar_date = ? WHERE id = ?', (fixture_date, new_fid))
    except ValueError:
        pass

    conn.commit()
    conn.close()
    label = 'Club Event' if match_type == 'Club Event' else 'Fixture'
    flash(f'{label} "{opponent}" on {fixture_date} added!', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/delete_fixture/<int:fixture_id>', methods=['POST'])
def delete_fixture(fixture_id):
    if not is_secretary() or not verify_csrf_and_origin():
        flash('Fixtures Secretary login required to remove fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()
    cursor = conn.cursor()
    cursor.execute('UPDATE calendar_slots SET fixture_id = NULL WHERE fixture_id = ?', (fixture_id,))
    cursor.execute('DELETE FROM fixtures WHERE id = ?', (fixture_id,))
    conn.commit()
    conn.close()

    flash('Fixture successfully removed.', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/delete/<int:match_id>', methods=['POST'])
def delete_match(match_id):
    conn = get_db()
    pin = request.form.get('pin', '').strip()
    ok_pin, pin_err = authorize_club_or_secretary_pin(conn, pin)
    if not ok_pin:
        conn.close()
        flash(pin_err, 'error')
        return redirect(url_for('index', view='results'))

    cursor = conn.cursor()
    cursor.execute('DELETE FROM matches WHERE id = ?', (match_id,))
    cursor.execute('UPDATE fixtures SET match_id = NULL WHERE match_id = ?', (match_id,))
    cursor.execute('UPDATE calendar_slots SET match_id = NULL WHERE match_id = ?', (match_id,))
    conn.commit()
    conn.close()

    flash('Match record successfully deleted.', 'success')
    return redirect(url_for('index', view='results'))


HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="en" style="scroll-behavior:smooth;">
<head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Northwick Bowling Club</title>
    <meta name="description" content="Northwick Bowling Club in Blockley Village, Gloucestershire — upcoming fixtures, match results, membership information, and location.">
    {% if active_view == 'calendar' %}
    <meta name="robots" content="noindex, nofollow, noarchive">
    {% endif %}
    <link rel="icon" type="image/png" href="/static/club_arms.png">
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link href="https://fonts.googleapis.com/css2?family=Cormorant+Garamond:ital,wght@0,500;0,600;0,700;1,400;1,500&family=Plus+Jakarta+Sans:wght@400;500;600;700&display=swap" rel="stylesheet">
    <style>
        :root {
            --primary: #1F4432;
            --primary-hover: #163325;
            --primary-light: #e8f5ed;
            --navy: #16192F;
            --ochre: #9C5B1A;
            --ochre-light: #C9823A;
            --gold: #FFAF5F;
            --ivory: #FAF9F6;
            --ivory-warm: #F2F0EB;
            --ivory-border: #E5E2DA;
            --ink: #292524;
            --ink-muted: #57534E;
            --accent: #ca8a04;
            --accent-bg: #fef9c3;
            --bg: #FAF9F6;
            --card-bg: #ffffff;
            --border: #E5E2DA;
            --text: #16192F;
            --muted: #57534E;
            --win-bg: #dcfce7;
            --win-text: #166534;
            --loss-bg: #fee2e2;
            --loss-text: #991b1b;
            --draw-bg: #f1f5f9;
            --draw-text: #475569;
            --scheduled-bg: #eff6ff;
            --scheduled-text: #1d4ed8;
            --ncl-color: #1e3a8a;
            --ncl-bg: #dbeafe;
            --friendly-color: #7c2d12;
            --friendly-bg: #ffedd5;
            /* Slot States - High-Contrast 4-Colour Scheme */
            --slot-avail-bg: #dcfce7;
            --slot-avail-border: #16a34a;
            --slot-avail-text: #14532d;
            --slot-pend-bg: #fef3c7;
            --slot-pend-border: #d97706;
            --slot-pend-text: #78350f;
            --slot-conf-bg: #dbeafe;
            --slot-conf-border: #1d4ed8;
            --slot-conf-text: #1e3a8a;
            --slot-club-bg: #f3e8ff;
            --slot-club-border: #9333ea;
            --slot-club-text: #581c87;
            --slot-block-bg: #fee2e2;
            --slot-block-border: #dc2626;
            --slot-block-text: #7f1d1d;
        }
        * { box-sizing: border-box; }
        body {
            font-family: "Plus Jakarta Sans", -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
            background: var(--ivory);
            color: var(--ink);
            margin: 0;
            padding: 0;
            line-height: 1.55;
            min-height: 100vh;
            display: flex;
            flex-direction: column;
            -webkit-font-smoothing: antialiased;
        }
        .font-serif {
            font-family: "Cormorant Garamond", Georgia, Cambria, serif;
        }
        .tabular-nums { font-variant-numeric: tabular-nums; }
        .container {
            max-width: 980px;
            width: 100%;
            margin: 0 auto;
            padding: 24px 16px 56px;
            flex: 1;
        }
        .home-main {
            flex: 1;
            width: 100%;
        }

        /* Unified Heritage Top Bar (Matches northwickbowlingclub.uk) */
        .site-header {
            position: sticky;
            top: 0;
            z-index: 40;
            background: rgba(250, 249, 246, 0.96);
            backdrop-filter: blur(8px);
            border-bottom: 1px solid var(--ivory-border);
        }
        .site-header-inner {
            max-width: 1152px;
            margin: 0 auto;
            padding: 0 24px;
            height: 64px;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 28px;
        }
        .site-brand {
            font-family: "Cormorant Garamond", Georgia, serif;
            font-size: 1.45rem;
            font-weight: 600;
            letter-spacing: -0.015em;
            color: var(--navy);
            text-decoration: none;
            white-space: nowrap;
            flex-shrink: 0;
        }
        .site-brand:hover { color: var(--primary); }
        .site-nav {
            display: flex;
            align-items: center;
            gap: 24px;
        }
        .site-nav-link {
            font-size: 0.875rem;
            font-weight: 500;
            color: var(--ink-muted);
            text-decoration: none;
            padding: 4px 0;
            white-space: nowrap;
            flex-shrink: 0;
            border-bottom: 2px solid transparent;
            transition: color 0.15s ease, border-color 0.15s ease;
        }
        .site-nav-link:hover {
            color: var(--navy);
            border-bottom-color: var(--ochre-light);
        }
        .site-nav-link.active {
            color: var(--navy);
            font-weight: 600;
            border-bottom-color: var(--ochre-light);
        }
        .site-header-actions {
            display: flex;
            align-items: center;
            gap: 10px;
            flex-shrink: 0;
        }
        .btn-heritage-primary {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            gap: 8px;
            padding: 10px 20px;
            font-size: 0.875rem;
            font-weight: 500;
            color: var(--ivory);
            background: var(--navy);
            border: 1px solid var(--navy);
            border-radius: 3px;
            text-decoration: none;
            cursor: pointer;
            white-space: nowrap;
            flex-shrink: 0;
            transition: background 0.15s ease, border-color 0.15s ease;
        }
        .btn-heritage-primary:hover {
            background: var(--primary);
            border-color: var(--primary);
        }
        .btn-heritage-outline {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            gap: 6px;
            padding: 10px 18px;
            font-size: 0.875rem;
            font-weight: 500;
            color: var(--navy);
            background: #ffffff;
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            text-decoration: none;
            cursor: pointer;
            white-space: nowrap;
            flex-shrink: 0;
            transition: background 0.15s ease, border-color 0.15s ease;
        }
        .btn-heritage-outline:hover {
            background: var(--ivory-warm);
            border-color: rgba(22, 25, 47, 0.35);
        }
        .mobile-menu-btn {
            display: none;
            align-items: center;
            justify-content: center;
            width: 44px;
            height: 44px;
            background: transparent;
            border: none;
            border-radius: 3px;
            color: var(--navy);
            font-size: 1.35rem;
            cursor: pointer;
        }
        .mobile-menu-btn:hover { background: var(--ivory-warm); }
        .mobile-nav-drawer {
            display: none;
            background: var(--ivory);
            border-top: 1px solid var(--ivory-border);
            padding: 12px 24px 18px;
        }
        .mobile-nav-drawer.open { display: block; }
        .mobile-nav-drawer a,
        .mobile-nav-drawer button.mobile-nav-item {
            display: block;
            width: 100%;
            text-align: left;
            padding: 12px 0;
            font-size: 0.95rem;
            font-weight: 500;
            color: var(--navy);
            text-decoration: none;
            background: transparent;
            border: none;
            border-bottom: 1px solid rgba(229, 226, 218, 0.7);
            cursor: pointer;
            font-family: inherit;
        }
        .mobile-nav-drawer a:last-of-type { border-bottom: none; }

        /* Home Landing Page Sections (Matching northwickbowlingclub.uk) */
        .nbc-section {
            width: 100%;
            padding: 72px 24px;
        }
        .nbc-section-hero {
            padding: 48px 24px 56px;
            background: var(--ivory);
        }
        .nbc-section-white {
            background: #ffffff;
            border-top: 1px solid var(--ivory-border);
            border-bottom: 1px solid var(--ivory-border);
        }
        .nbc-section-ivory { background: var(--ivory); }
        .nbc-wrap {
            max-width: 1152px;
            margin: 0 auto;
        }
        .nbc-kicker {
            font-size: 0.75rem;
            font-weight: 500;
            letter-spacing: 0.14em;
            color: var(--ochre);
            margin: 0 0 12px;
        }
        .nbc-hero-grid {
            display: grid;
            grid-template-columns: 5fr 7fr;
            gap: 44px;
            align-items: stretch;
        }
        .nbc-hero-left {
            display: flex;
            flex-direction: column;
            justify-content: space-between;
        }
        .nbc-hero-h1 {
            font-family: "Cormorant Garamond", Georgia, serif;
            font-size: clamp(2.45rem, 4.3vw, 3.75rem);
            font-weight: 600;
            line-height: 1.06;
            letter-spacing: -0.015em;
            color: var(--navy);
            margin: 0;
            text-wrap: balance;
        }
        .nbc-hero-lead {
            font-size: 1.05rem;
            line-height: 1.65;
            color: var(--ink-muted);
            margin: 20px 0 0;
            max-width: 28rem;
        }
        .nbc-hero-ctas {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            gap: 22px;
            margin-top: 30px;
        }
        .nbc-text-link {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            font-size: 0.9rem;
            font-weight: 500;
            color: var(--navy);
            text-decoration: none;
            padding: 6px 0;
        }
        .nbc-text-link:hover { color: var(--primary); }
        .nbc-crest-lockup {
            margin-top: 36px;
            padding-top: 24px;
            border-top: 1px solid var(--ivory-border);
            display: flex;
            align-items: center;
            gap: 18px;
        }
        .nbc-crest-lockup img {
            width: 84px;
            height: 84px;
            object-fit: contain;
            flex-shrink: 0;
        }
        .nbc-hero-photo-col {
            display: flex;
            flex-direction: column;
        }
        .nbc-hero-photo-btn {
            position: relative;
            display: block;
            width: 100%;
            flex: 1;
            min-height: 360px;
            padding: 0;
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            overflow: hidden;
            background: var(--ivory-warm);
            cursor: pointer;
            text-align: left;
        }
        .nbc-hero-photo-btn img {
            width: 100%;
            height: 100%;
            min-height: 360px;
            object-fit: cover;
            display: block;
            transition: transform 0.3s ease;
        }
        .nbc-hero-photo-btn:hover img { transform: scale(1.015); }
        .nbc-photo-caption-btn {
            position: absolute;
            right: 12px;
            bottom: 12px;
            padding: 6px 12px;
            font-size: 0.75rem;
            font-weight: 500;
            color: var(--ivory);
            background: rgba(22, 25, 47, 0.82);
            border-radius: 3px;
        }
        .nbc-photo-meta {
            display: flex;
            justify-content: space-between;
            align-items: center;
            gap: 12px;
            margin-top: 10px;
            font-size: 0.8rem;
            color: var(--ink-muted);
        }
        .nbc-utility-strip {
            margin: 48px 0 0;
            padding: 0;
            border-top: 1px solid var(--ivory-border);
            border-bottom: 1px solid var(--ivory-border);
            display: grid;
            grid-template-columns: repeat(3, 1fr);
        }
        .nbc-utility-item {
            padding: 20px 24px;
            border-right: 1px solid var(--ivory-border);
        }
        .nbc-utility-item:first-child { padding-left: 0; }
        .nbc-utility-item:last-child { border-right: none; padding-right: 0; }
        .nbc-utility-item dt {
            font-size: 0.75rem;
            font-weight: 500;
            color: var(--ink-muted);
            margin: 0;
        }
        .nbc-utility-item dd {
            font-size: 0.9rem;
            font-weight: 500;
            color: var(--navy);
            margin: 4px 0 0;
        }
        .nbc-section-h2 {
            font-family: "Cormorant Garamond", Georgia, serif;
            font-size: clamp(2rem, 3.2vw, 2.75rem);
            font-weight: 600;
            line-height: 1.12;
            letter-spacing: -0.015em;
            color: var(--navy);
            margin: 0;
            text-wrap: balance;
        }
        .nbc-fixtures-grid {
            display: grid;
            grid-template-columns: repeat(3, 1fr);
            gap: 22px;
            margin-top: 32px;
        }
        .nbc-fixture-card {
            display: flex;
            flex-direction: column;
            justify-content: space-between;
            padding: 22px;
            background: var(--ivory);
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            text-decoration: none;
            color: inherit;
            transition: border-color 0.15s ease, transform 0.15s ease;
        }
        .nbc-fixture-card:hover {
            border-color: rgba(22, 25, 47, 0.35);
            transform: translateY(-1px);
        }
        .nbc-fixture-card-top {
            display: flex;
            align-items: baseline;
            justify-content: space-between;
            gap: 12px;
            padding-bottom: 14px;
            margin-bottom: 14px;
            border-bottom: 1px solid var(--ivory-border);
        }
        .nbc-fixture-day {
            font-family: "Cormorant Garamond", Georgia, serif;
            font-size: 2rem;
            font-weight: 600;
            color: var(--navy);
            line-height: 1;
        }
        /* Latest Club News editorial section */
        .nbc-news-grid {
            display: grid;
            grid-template-columns: repeat(3, 1fr);
            gap: 24px;
            margin-top: 32px;
        }
        .nbc-news-grid--1 {
            grid-template-columns: 1fr;
            max-width: 780px;
        }
        .nbc-news-grid--2 {
            grid-template-columns: repeat(2, 1fr);
        }
        .nbc-news-card {
            display: flex;
            flex-direction: column;
            justify-content: space-between;
            padding: 26px;
            background: #ffffff;
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            transition: border-color 0.15s ease, transform 0.15s ease;
        }
        .nbc-news-card:hover {
            border-color: rgba(22, 25, 47, 0.35);
            transform: translateY(-1px);
        }
        .nbc-news-card-clickable {
            cursor: pointer;
            text-align: left;
            background: none;
            border: none;
            padding: 0;
            width: 100%;
            font-family: inherit;
            color: inherit;
            display: block;
        }
        .nbc-news-meta {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            gap: 8px;
            font-size: 0.78rem;
            color: var(--ink-muted);
            padding-bottom: 14px;
            margin-bottom: 14px;
            border-bottom: 1px solid var(--ivory-border);
        }
        .nbc-news-pinned {
            color: var(--ochre);
            font-weight: 600;
        }
        .nbc-news-title {
            font-family: "Cormorant Garamond", Georgia, serif;
            font-size: 1.55rem;
            font-weight: 600;
            color: var(--navy);
            margin: 0 0 10px;
            line-height: 1.18;
            text-wrap: balance;
        }
        .nbc-news-excerpt {
            font-size: 0.9rem;
            color: #44403C;
            line-height: 1.65;
            margin: 0;
        }
        .nbc-news-card-footer {
            margin-top: 20px;
            padding-top: 14px;
            border-top: 1px solid var(--ivory-border);
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 10px;
            flex-wrap: wrap;
        }
        .nbc-news-read-link {
            font-size: 0.82rem;
            font-weight: 500;
            color: var(--primary);
            background: none;
            border: none;
            padding: 0;
            cursor: pointer;
            font-family: inherit;
        }
        .nbc-news-read-link:hover { text-decoration: underline; text-underline-offset: 4px; }
        .nbc-news-sec-controls {
            display: flex;
            align-items: center;
            gap: 6px;
            flex-wrap: wrap;
        }
        .nbc-news-mini-btn {
            font-size: 0.74rem;
            font-weight: 500;
            color: var(--navy);
            background: var(--ivory-warm);
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            padding: 4px 9px;
            cursor: pointer;
            font-family: inherit;
            white-space: nowrap;
        }
        .nbc-news-mini-btn:hover { background: var(--ivory-border); }
        .nbc-news-mini-btn--danger {
            color: #b91c1c;
            background: #fef2f2;
            border-color: #fecaca;
        }
        .nbc-news-mini-btn--danger:hover { background: #fee2e2; }
        .nbc-news-hidden-item { display: none; }
        .nbc-news-grid.show-all .nbc-news-hidden-item { display: flex; }
        .nbc-article-body p {
            margin: 0 0 14px;
            font-size: 0.96rem;
            line-height: 1.72;
            color: #292524;
        }
        .nbc-article-body p:last-child { margin-bottom: 0; }
        .nbc-two-col {
            display: grid;
            grid-template-columns: 5fr 7fr;
            gap: 56px;
            align-items: start;
        }
        .nbc-two-col-even {
            display: grid;
            grid-template-columns: 1fr 1fr;
            gap: 56px;
            align-items: start;
        }
        .nbc-arms-card {
            margin-top: 28px;
            padding: 32px;
            background: #ffffff;
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            text-align: center;
        }
        .nbc-arms-card img {
            width: 164px;
            height: 164px;
            object-fit: contain;
            display: block;
            margin: 0 auto 20px;
        }
        .nbc-numbered-list {
            list-style: none;
            margin: 32px 0 0;
            padding: 0;
            border-top: 1px solid var(--ivory-border);
        }
        .nbc-numbered-list li {
            display: grid;
            grid-template-columns: 4fr 8fr;
            gap: 16px;
            padding: 18px 0;
            border-bottom: 1px solid var(--ivory-border);
            align-items: baseline;
        }
        .nbc-dl-list {
            margin: 28px 0 0;
            border-top: 1px solid var(--ivory-border);
        }
        .nbc-dl-row {
            padding: 16px 0;
            border-bottom: 1px solid var(--ivory-border);
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 16px;
        }
        .nbc-copy-btn {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            padding: 8px 12px;
            font-size: 0.78rem;
            font-weight: 500;
            color: var(--navy);
            background: var(--ivory-warm);
            border: 1px solid transparent;
            border-radius: 3px;
            cursor: pointer;
            white-space: nowrap;
            font-family: inherit;
        }
        .nbc-copy-btn:hover { background: var(--ivory-border); }
        .nbc-social-grid {
            display: grid;
            grid-template-columns: repeat(3, 1fr);
            gap: 12px;
        }
        .nbc-social-card {
            display: flex;
            flex-direction: column;
            justify-content: space-between;
            padding: 16px;
            background: #ffffff;
            border: 1px solid var(--ivory-border);
            border-radius: 3px;
            text-decoration: none;
            color: var(--navy);
            transition: border-color 0.15s ease;
        }
        .nbc-social-card:hover { border-color: rgba(22, 25, 47, 0.4); }

        /* Quiet Heritage Footer */
        .site-footer {
            background: var(--navy);
            color: var(--ivory-border);
            margin-top: auto;
        }
        .site-footer-inner {
            max-width: 1152px;
            margin: 0 auto;
            padding: 0 24px;
        }
        .site-footer-top {
            padding: 44px 0;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 28px;
            flex-wrap: wrap;
        }
        .site-footer-brand {
            display: flex;
            align-items: center;
            gap: 16px;
        }
        .site-footer-crest {
            width: 56px;
            height: 56px;
            padding: 6px;
            background: var(--ivory);
            border-radius: 3px;
            display: flex;
            align-items: center;
            justify-content: center;
            flex-shrink: 0;
        }
        .site-footer-crest img {
            width: 100%;
            height: 100%;
            object-fit: contain;
        }
        .site-footer-nav {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            gap: 22px;
            font-size: 0.875rem;
        }
        .site-footer-nav a,
        .site-footer-nav button {
            color: rgba(229, 226, 218, 0.86);
            text-decoration: none;
            background: transparent;
            border: none;
            padding: 0;
            font-size: 0.875rem;
            font-family: inherit;
            cursor: pointer;
            white-space: nowrap;
        }
        .site-footer-nav a:hover,
        .site-footer-nav button:hover { color: var(--gold); }
        .site-footer-bottom {
            padding: 20px 0;
            border-top: 1px solid rgba(255, 255, 255, 0.12);
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
            font-size: 0.78rem;
            color: rgba(229, 226, 218, 0.7);
        }

        /* Private Calendar Guest & Invite Banners */
        .guest-cal-banner {
            background: #f0fdf4;
            border: 1px solid #bbf7d0;
            border-radius: 10px;
            padding: 12px 16px;
            margin-bottom: 16px;
            font-size: 0.88rem;
            color: #14532d;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
        }
        .invite-share-card {
            background: #ffffff;
            border: 1px solid var(--ivory-border);
            border-radius: 12px;
            padding: 14px 16px;
            margin-bottom: 16px;
        }
        .invite-url-row {
            display: flex;
            gap: 8px;
            align-items: center;
            flex-wrap: wrap;
            margin-top: 8px;
        }
        .invite-url-input {
            flex: 1;
            min-width: 240px;
            font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
            font-size: 0.8rem;
            background: #f8fafc;
            border: 1px solid #cbd5e1;
            border-radius: 6px;
            padding: 8px 10px;
            color: var(--navy);
            margin-bottom: 0 !important;
        }

        @media (max-width: 900px) {
            .site-nav, .site-header-desktop-cta { display: none; }
            .mobile-menu-btn { display: inline-flex; }
            .nbc-hero-grid,
            .nbc-two-col,
            .nbc-two-col-even,
            .nbc-fixtures-grid,
            .nbc-news-grid,
            .nbc-news-grid--2 { grid-template-columns: 1fr; }
            .nbc-utility-strip { grid-template-columns: 1fr; }
            .nbc-utility-item { padding: 14px 0; border-right: none; border-bottom: 1px solid var(--ivory-border); }
            .nbc-utility-item:last-child { border-bottom: none; }
            .nbc-numbered-list li { grid-template-columns: 1fr; gap: 4px; }
            .nbc-social-grid { grid-template-columns: 1fr; }
        }

        /* Clean Minimal Top Bar (Legacy class hooks retained) */
        .top-bar {
            background: #ffffff;
            border: 1px solid var(--border);
            border-top: 4px solid var(--primary);
            border-radius: 14px;
            padding: 10px 16px;
            margin-bottom: 18px;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
            box-shadow: 0 2px 8px rgba(0, 0, 0, 0.04);
        }
        .top-brand {
            display: inline-flex;
            align-items: center;
            gap: 10px;
            text-decoration: none;
            color: var(--primary);
            font-weight: 800;
            font-size: 1.05rem;
            letter-spacing: -0.01em;
            white-space: nowrap;
        }
        .top-crest {
            height: 36px;
            width: auto;
            display: block;
            object-fit: contain;
        }
        .top-nav {
            display: flex;
            align-items: center;
            gap: 4px;
            flex-wrap: wrap;
        }
        .top-nav-link {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            min-height: 40px;
            padding: 6px 13px;
            border-radius: 9px;
            text-decoration: none;
            color: var(--muted);
            font-weight: 700;
            font-size: 0.9rem;
            transition: background 0.15s, color 0.15s;
            white-space: nowrap;
        }
        .top-nav-link:hover {
            background: #f1f5f9;
            color: var(--text);
        }
        .top-nav-link.active {
            background: var(--primary);
            color: #ffffff;
        }
        .top-sec-btn {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            min-height: 40px;
            padding: 6px 13px;
            border-radius: 9px;
            background: transparent;
            border: 1px solid var(--border);
            color: var(--muted);
            font-size: 0.84rem;
            font-weight: 700;
            cursor: pointer;
            transition: background 0.15s, color 0.15s, border-color 0.15s;
            white-space: nowrap;
        }
        .top-sec-btn:hover {
            background: #f1f5f9;
            color: var(--text);
            border-color: #cbd5e1;
        }
        @media (max-width: 720px) {
            .top-bar { padding: 12px; gap: 10px; }
            .top-nav { width: 100%; justify-content: flex-start; }
            .top-nav-link { flex: 1 1 auto; min-height: 44px; font-size: 0.88rem; }
            .top-sec-btn { min-height: 44px; }
        }

        /* Secretary Banner */
        .secretary-banner {
            background: linear-gradient(90deg, #0f172a 0%, #1e293b 100%);
            color: #f8fafc;
            border-radius: 12px;
            padding: 12px 16px;
            margin-bottom: 16px;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
            border: 1px solid #334155;
        }
        .secretary-banner-title {
            display: flex;
            align-items: center;
            gap: 8px;
            font-weight: 700;
            font-size: 0.9rem;
        }
        .secretary-banner-actions {
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }

        /* Stats Summary Grid (3 Boxes) */
        .stats-grid {
            display: grid;
            grid-template-columns: 1.55fr 0.85fr 1.6fr;
            gap: 12px;
            margin-bottom: 18px;
        }
        @media (max-width: 780px) {
            .stats-grid { grid-template-columns: 1fr; }
        }
        .stat-card {
            background: var(--card-bg);
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 14px 12px;
            text-align: center;
            box-shadow: 0 1px 3px rgba(0,0,0,0.03);
            display: flex;
            flex-direction: column;
            justify-content: center;
        }
        .stat-card-ncl {
            background: linear-gradient(180deg, #ffffff 0%, #f0fdf4 100%);
            border: 1px solid #bbf7d0;
            padding: 12px 14px;
        }
        .stat-card-title {
            font-size: 0.76rem;
            font-weight: 800;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            color: var(--primary);
            margin-bottom: 8px;
            display: flex;
            align-items: center;
            justify-content: center;
            gap: 5px;
        }
        .ncl-summary-grid {
            display: grid;
            grid-template-columns: repeat(4, 1fr);
            gap: 6px;
        }
        .ncl-metric {
            display: flex;
            flex-direction: column;
            padding: 4px 2px;
            background: rgba(255, 255, 255, 0.85);
            border-radius: 6px;
            border: 1px solid rgba(187, 247, 208, 0.7);
        }
        .ncl-val { font-size: 1.25rem; font-weight: 800; line-height: 1.1; }
        .ncl-lbl {
            font-size: 0.65rem;
            font-weight: 700;
            text-transform: uppercase;
            color: var(--muted);
            margin-top: 3px;
            letter-spacing: 0.02em;
        }
        .stat-value { font-size: 1.55rem; font-weight: 800; color: var(--primary); line-height: 1.1; }
        .stat-label {
            font-size: 0.74rem;
            text-transform: uppercase;
            font-weight: 800;
            color: var(--text);
            margin-top: 4px;
            letter-spacing: 0.04em;
        }
        .stat-sub { font-size: 0.74rem; color: var(--muted); margin-top: 4px; font-weight: 600; }

        /* Cards */
        .card {
            background: var(--card-bg);
            border-radius: 14px;
            padding: 20px;
            margin-bottom: 20px;
            border: 1px solid var(--border);
            box-shadow: 0 2px 6px rgba(0,0,0,0.04);
        }
        .card-header {
            display: flex;
            align-items: center;
            justify-content: space-between;
            margin-bottom: 16px;
            padding-bottom: 10px;
            border-bottom: 2px solid var(--primary-light);
            flex-wrap: wrap;
            gap: 10px;
        }
        .card-title {
            font-size: 1.15rem;
            font-weight: 700;
            color: var(--primary);
            margin: 0;
            display: flex;
            align-items: center;
            gap: 8px;
        }

        /* Alerts / Flash */
        .flash {
            padding: 12px 16px;
            border-radius: 10px;
            margin-bottom: 16px;
            font-size: 0.9rem;
            font-weight: 500;
            display: flex;
            align-items: center;
            gap: 8px;
            background: var(--win-bg);
            color: var(--win-text);
            border: 1px solid #bbf7d0;
        }
        .flash-error {
            background: var(--loss-bg);
            color: var(--loss-text);
            border: 1px solid #fecaca;
        }

        /* Badges */
        .badge {
            display: inline-flex;
            align-items: center;
            gap: 4px;
            padding: 3px 8px;
            border-radius: 14px;
            font-size: 0.72rem;
            font-weight: 700;
            letter-spacing: 0.02em;
            white-space: nowrap;
        }
        .badge-ncl { background: var(--ncl-bg); color: var(--ncl-color); border: 1px solid #bfdbfe; }
        .badge-friendly { background: var(--friendly-bg); color: var(--friendly-color); border: 1px solid #fed7aa; }
        .badge-club { background: #f3e8ff; color: #6b21a8; border: 1px solid #d8b4fe; }
        .badge-home { background: #ecfdf5; color: #065f46; border: 1px solid #a7f3d0; }
        .badge-away { background: #f5f3ff; color: #5b21b6; border: 1px solid #ddd6fe; }
        .badge-target { background: #fef9c3; color: #854d0e; border: 1px solid #fde047; }

        /* Slot State Badges */
        .state-badge {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            gap: 4px;
            padding: 3px 9px;
            border-radius: 14px;
            font-size: 0.72rem;
            font-weight: 800;
            white-space: nowrap;
            line-height: 1.2;
        }
        .state-available { background: #15803d; color: #ffffff; border: 1px solid #15803d; }
        .state-pending { background: #d97706; color: #ffffff; border: 1px solid #b45309; }
        .state-confirmed { background: #1d4ed8; color: #ffffff; border: 1px solid #1e40af; }
        .state-club-event { background: #7e22ce; color: #ffffff; border: 1px solid #6b21a8; }
        .state-blocked { background: #dc2626; color: #ffffff; border: 1px solid #b91c1c; }

        /* 2027 Legend & Filters */
        .legend-bar {
            display: grid;
            grid-template-columns: repeat(4, 1fr);
            gap: 8px;
            margin-bottom: 16px;
        }
        @media (max-width: 640px) {
            .legend-bar { grid-template-columns: repeat(2, 1fr); }
        }
        .legend-card {
            border-radius: 10px;
            padding: 10px 12px;
            display: flex;
            align-items: center;
            justify-content: space-between;
            font-size: 0.8rem;
            font-weight: 700;
            text-decoration: none;
            transition: transform 0.12s;
        }
        .legend-card:hover { transform: translateY(-1px); }
        .legend-count { font-size: 1.2rem; font-weight: 800; }

        .cal-filters {
            background: #f8faf9;
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 14px;
            margin-bottom: 18px;
            display: flex;
            flex-direction: column;
            gap: 10px;
        }
        .filter-row {
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }
        .filter-row-label {
            font-size: 0.72rem;
            font-weight: 800;
            text-transform: uppercase;
            color: var(--muted);
            min-width: 78px;
            letter-spacing: 0.04em;
        }
        .filter-tabs {
            display: flex;
            align-items: center;
            gap: 6px;
            flex-wrap: wrap;
        }
        .filter-tab {
            text-decoration: none;
            padding: 5px 12px;
            border-radius: 20px;
            font-size: 0.78rem;
            font-weight: 700;
            border: 1px solid var(--border);
            background: var(--card-bg);
            color: var(--muted);
            transition: all 0.15s;
            white-space: nowrap;
            cursor: pointer;
        }
        .filter-tab:hover { background: #e2e8f0; color: var(--text); }
        .filter-tab.active {
            background: var(--primary);
            color: white;
            border-color: var(--primary);
        }

        /* 2027 Schedule Slot Cards */
        .month-section-header {
            font-size: 0.96rem;
            font-weight: 800;
            color: var(--primary);
            background: var(--primary-light);
            padding: 6px 12px;
            border-radius: 8px;
            margin: 12px 0 6px;
            font-size: 0.86rem;
            display: flex;
            align-items: center;
            justify-content: space-between;
        }
        .month-section-header:first-of-type { margin-top: 2px; }

        .slot-card {
            border: 1.5px solid var(--border);
            border-left: 6px solid var(--border);
            border-radius: 9px;
            padding: 6px 12px;
            margin-bottom: 5px;
            background: #ffffff;
            transition: box-shadow 0.15s, border-color 0.15s, transform 0.12s;
        }
        .slot-card:hover { box-shadow: 0 3px 10px rgba(0,0,0,0.08); }
        .slot-card.clickable-slot { cursor: pointer; }
        .slot-card.clickable-slot:hover {
            border-color: #15803d;
            box-shadow: 0 3px 10px rgba(21, 128, 61, 0.16);
        }
        .slot-card.is-available {
            background: #dcfce7;
            border-color: #4ade80;
            border-left-color: #15803d;
        }
        .slot-card.is-pending {
            background: #fef3c7;
            border-color: #f59e0b;
            border-left-color: #b45309;
        }
        .slot-card.is-confirmed {
            background: #dbeafe;
            border-color: #60a5fa;
            border-left-color: #1d4ed8;
        }
        .slot-card.is-club-event {
            background: #f3e8ff;
            border-color: #c084fc;
            border-left-color: #7e22ce;
        }
        .slot-card.is-blocked {
            background: #fee2e2;
            border-color: #f87171;
            border-left-color: #b91c1c;
        }

        .slot-main {
            display: flex;
            align-items: flex-start;
            justify-content: space-between;
            gap: 10px;
            flex-wrap: nowrap;
        }
        .slot-date-col {
            display: flex;
            align-items: flex-start;
            gap: 10px;
            flex: 1;
            min-width: 0;
        }
        .slot-right-col {
            display: flex;
            flex-direction: column;
            align-items: flex-end;
            justify-content: flex-start;
            gap: 5px;
            flex-shrink: 0;
            margin-left: auto;
            text-align: right;
        }
        .slot-right-col .slot-actions {
            display: flex;
            align-items: center;
            justify-content: flex-end;
            gap: 5px;
            flex-wrap: wrap;
        }
        .slot-right-col .btn-action {
            padding: 3px 9px;
            font-size: 0.75rem;
        }
        .slot-day-box {
            width: 38px;
            height: 38px;
            border-radius: 8px;
            display: flex;
            flex-direction: column;
            align-items: center;
            justify-content: center;
            border: 1px solid var(--border);
            background: #f8faf9;
            flex-shrink: 0;
        }
        .slot-day-box.target-day {
            background: #0b4628;
            color: #ffffff;
            border-color: #0b4628;
        }
        .slot-card.is-available .slot-day-box {
            background: #15803d;
            color: #ffffff;
            border-color: #166534;
        }
        .slot-card.is-pending .slot-day-box {
            background: #d97706;
            color: #ffffff;
            border-color: #b45309;
        }
        .slot-card.is-confirmed .slot-day-box {
            background: #1d4ed8;
            color: #ffffff;
            border-color: #1e40af;
        }
        .slot-card.is-club-event .slot-day-box {
            background: #7e22ce;
            color: #ffffff;
            border-color: #6b21a8;
        }
        .slot-card.is-blocked .slot-day-box {
            background: #b91c1c;
            color: #ffffff;
            border-color: #991b1b;
        }
        .slot-card.is-available .slot-meta { color: #14532d; }
        .slot-card.is-pending .slot-meta { color: #78350f; }
        .slot-card.is-confirmed .slot-meta { color: #1e3a8a; }
        .slot-card.is-club-event .slot-meta { color: #581c87; }
        .slot-card.is-blocked .slot-meta { color: #7f1d1d; }
        .slot-day-dow {
            font-size: 0.62rem;
            font-weight: 800;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            opacity: 0.9;
            line-height: 1;
        }
        .slot-day-num {
            font-size: 1.05rem;
            font-weight: 800;
            line-height: 1.05;
            margin-top: 1px;
        }
        .slot-info {
            flex: 1;
            min-width: 0;
            padding-top: 1px;
        }
        .slot-headline {
            font-size: 0.92rem;
            font-weight: 800;
            color: var(--text);
            display: flex;
            align-items: center;
            gap: 6px;
            flex-wrap: wrap;
            line-height: 1.25;
        }
        .slot-meta {
            font-size: 0.78rem;
            color: var(--muted);
            margin-top: 2px;
            display: flex;
            align-items: center;
            gap: 6px;
            flex-wrap: wrap;
            line-height: 1.25;
        }
        .slot-internal-note {
            margin-top: 4px;
            padding: 4px 8px;
            background: #f1f5f9;
            border-left: 3px solid #475569;
            border-radius: 4px;
            font-size: 0.76rem;
            color: #334155;
        }
        .away-address-row {
            margin-top: 5px;
            font-size: 0.84rem;
            color: var(--text);
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }
        .maps-link {
            display: inline-flex;
            align-items: center;
            gap: 4px;
            color: #1d4ed8;
            font-weight: 700;
            text-decoration: none;
            font-size: 0.82rem;
            padding: 2px 8px;
            border-radius: 6px;
            background: #eff6ff;
            border: 1px solid #bfdbfe;
            white-space: nowrap;
        }
        .maps-link:hover {
            background: #dbeafe;
            text-decoration: underline;
        }
        /* Match Details Page & Clickable Fixtures */
        .fixture-item.clickable-fixture {
            cursor: pointer;
            transition: border-color 0.15s, box-shadow 0.15s, background 0.15s;
        }
        .fixture-item.clickable-fixture:hover {
            border-color: #86efac;
            box-shadow: 0 3px 10px rgba(11, 70, 40, 0.08);
            background: #fafdfb;
        }
        .fixture-title-link {
            color: var(--text);
            text-decoration: none;
        }
        .fixture-title-link:hover {
            color: var(--primary);
            text-decoration: underline;
        }
        .detail-back-link {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            color: var(--primary);
            font-weight: 700;
            font-size: 0.9rem;
            text-decoration: none;
            margin-bottom: 14px;
            padding: 6px 12px;
            background: #ffffff;
            border: 1px solid var(--border);
            border-radius: 8px;
        }
        .detail-back-link:hover {
            background: var(--primary-light);
            border-color: #bbf7d0;
        }
        .detail-info-grid {
            display: grid;
            grid-template-columns: repeat(auto-fit, minmax(190px, 1fr));
            gap: 12px;
            margin: 14px 0;
        }
        .detail-info-item {
            background: #f8faf9;
            border: 1px solid var(--border);
            border-radius: 10px;
            padding: 12px 14px;
        }
        .detail-info-label {
            font-size: 0.72rem;
            font-weight: 800;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            color: var(--muted);
            margin-bottom: 4px;
        }
        .detail-info-value {
            font-size: 0.95rem;
            font-weight: 700;
            color: var(--text);
        }
        .detail-away-box {
            background: #eff6ff;
            border: 1px solid #bfdbfe;
            border-left: 4px solid #2563eb;
            border-radius: 10px;
            padding: 14px 16px;
            margin: 14px 0;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
        }
        .detail-away-address {
            font-size: 0.96rem;
            font-weight: 700;
            color: #1e3a8a;
            margin-top: 2px;
        }
        .btn-maps-primary {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            background: #1d4ed8;
            color: #ffffff;
            text-decoration: none;
            font-weight: 700;
            font-size: 0.86rem;
            padding: 9px 14px;
            border-radius: 8px;
            white-space: nowrap;
        }
        .btn-maps-primary:hover {
            background: #1e40af;
        }
        .h2h-summary-strip {
            display: flex;
            flex-wrap: wrap;
            gap: 10px;
            padding: 12px 14px;
            background: #f0fdf4;
            border: 1px solid #bbf7d0;
            border-radius: 10px;
            margin-bottom: 14px;
            font-size: 0.88rem;
            color: var(--text);
            align-items: center;
        }
        .h2h-stat-pill {
            font-weight: 700;
            padding: 3px 10px;
            border-radius: 6px;
            background: #ffffff;
            border: 1px solid #dcfce7;
        }
        .h2h-row {
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
            padding: 12px 14px;
            border: 1px solid var(--border);
            border-radius: 10px;
            background: #ffffff;
            margin-bottom: 8px;
        }
        .h2h-row:last-child { margin-bottom: 0; }
        .import-mode-tabs {
            display: flex;
            gap: 8px;
            margin-bottom: 14px;
            flex-wrap: wrap;
        }
        .import-mode-btn {
            background: #ffffff;
            color: var(--text);
            border: 1px solid var(--border);
            padding: 7px 14px;
            border-radius: 8px;
            font-weight: 700;
            font-size: 0.84rem;
            cursor: pointer;
        }
        .import-mode-btn.active {
            background: var(--primary);
            color: #ffffff;
            border-color: var(--primary);
        }
        .slot-actions {
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }

        /* 2027 Month Calendar Grid */
        .cal-grid-wrap {
            overflow-x: auto;
            margin-bottom: 18px;
        }
        .cal-grid {
            display: grid;
            grid-template-columns: repeat(7, minmax(100px, 1fr));
            gap: 6px;
        }
        .cal-grid-head {
            text-align: center;
            font-size: 0.74rem;
            font-weight: 800;
            text-transform: uppercase;
            color: var(--muted);
            padding: 6px 4px;
            background: #f1f5f9;
            border-radius: 6px;
        }
        .cal-grid-head.target-col {
            background: var(--primary-light);
            color: var(--primary);
        }
        .cal-cell {
            min-height: 88px;
            border: 1px solid var(--border);
            border-radius: 10px;
            padding: 7px;
            display: flex;
            flex-direction: column;
            justify-content: space-between;
            background: #ffffff;
            cursor: default;
            transition: transform 0.12s, box-shadow 0.12s;
            position: relative;
        }
        .cal-cell.out-season {
            background: #f8fafc;
            opacity: 0.35;
        }
        .cal-cell.dimmed { opacity: 0.35; }
        .cal-cell.clickable { cursor: pointer; }
        .cal-cell.clickable:hover {
            transform: translateY(-2px);
            box-shadow: 0 4px 10px rgba(0,0,0,0.08);
        }
        .cal-cell.state-available { background: var(--slot-avail-bg); border-color: var(--slot-avail-border); border-width: 2px; }
        .cal-cell.state-pending { background: var(--slot-pend-bg); border-color: var(--slot-pend-border); border-width: 2px; }
        .cal-cell.state-confirmed { background: var(--slot-conf-bg); border-color: var(--slot-conf-border); border-width: 2px; }
        .cal-cell.state-club-event { background: var(--slot-club-bg); border-color: var(--slot-club-border); border-width: 2px; }
        .cal-cell.state-blocked { background: var(--slot-block-bg); border-color: var(--slot-block-border); border-width: 2px; }
        .cal-cell-top {
            display: flex;
            align-items: center;
            justify-content: space-between;
            margin-bottom: 4px;
        }
        .cal-cell-num { font-size: 0.88rem; font-weight: 800; color: var(--text); }
        .cal-cell-dot {
            width: 8px;
            height: 8px;
            border-radius: 50%;
            display: inline-block;
        }
        .cal-cell-body {
            font-size: 0.72rem;
            font-weight: 700;
            line-height: 1.25;
            overflow: hidden;
            word-break: break-word;
        }
        .cal-cell-sub {
            font-size: 0.66rem;
            color: var(--muted);
            margin-top: 2px;
        }

        /* Pending Requests Review Queue (Secretary Mode) */
        .pending-queue-card {
            background: #fffbeb;
            border: 2px solid #f59e0b;
            border-radius: 14px;
            padding: 18px;
            margin-bottom: 20px;
        }
        .pending-req-item {
            background: #ffffff;
            border: 1px solid #fde68a;
            border-radius: 10px;
            padding: 14px;
            margin-top: 10px;
        }
        .pending-req-grid {
            display: grid;
            grid-template-columns: repeat(auto-fit, minmax(170px, 1fr));
            gap: 8px;
            margin: 10px 0;
            font-size: 0.82rem;
            background: #f8fafc;
            padding: 10px;
            border-radius: 8px;
        }

        /* Buttons */
        .btn-action {
            display: inline-flex;
            align-items: center;
            justify-content: center;
            gap: 6px;
            min-height: 40px;
            padding: 8px 15px;
            border-radius: 9px;
            font-size: 0.88rem;
            font-weight: 700;
            text-decoration: none;
            cursor: pointer;
            border: none;
            transition: background 0.15s, transform 0.1s;
            white-space: nowrap;
        }
        .btn-record-score, .btn-primary { background: var(--primary); color: white; }
        .btn-record-score:hover, .btn-primary:hover { background: var(--primary-hover); }
        .btn-propose { background: #059669; color: white; }
        .btn-propose:hover { background: #047857; }
        .btn-amber { background: #d97706; color: white; }
        .btn-amber:hover { background: #b45309; }
        .btn-danger { background: #dc2626; color: white; }
        .btn-danger:hover { background: #b91c1c; }
        .btn-view-scorecard, .btn-secondary {
            background: #f1f5f9;
            color: var(--text);
            border: 1px solid var(--border);
        }
        .btn-view-scorecard:hover, .btn-secondary:hover { background: #e2e8f0; }
        .btn-dark {
            background: rgba(255,255,255,0.14);
            color: #ffffff;
            border: 1px solid rgba(255,255,255,0.25);
        }
        .btn-dark:hover { background: rgba(255,255,255,0.24); }

        /* Outcome Badges */
        .outcome-badge {
            display: inline-flex;
            align-items: center;
            gap: 4px;
            padding: 4px 11px;
            border-radius: 20px;
            font-size: 0.82rem;
            font-weight: 800;
            letter-spacing: 0.02em;
        }
        .outcome-win { background: var(--win-bg); color: var(--win-text); border: 1px solid #86efac; }
        .outcome-loss { background: var(--loss-bg); color: var(--loss-text); border: 1px solid #fca5a5; }
        .outcome-draw { background: var(--draw-bg); color: var(--draw-text); border: 1px solid #cbd5e1; }
        .outcome-scheduled { background: var(--scheduled-bg); color: var(--scheduled-text); border: 1px solid #bfdbfe; }

        /* Existing Fixtures & Match Cards */
        .fixture-item {
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 14px 16px;
            margin-bottom: 12px;
            background: #ffffff;
        }
        .fixture-item.fixture-played { border-left: 5px solid #10b981; }
        .fixture-item.fixture-upcoming { border-left: 5px solid #3b82f6; }
        .fixture-row {
            display: flex;
            justify-content: space-between;
            align-items: center;
            gap: 12px;
            flex-wrap: wrap;
        }
        .fixture-left { display: flex; flex-direction: column; gap: 4px; }
        .fixture-date {
            font-size: 0.82rem;
            font-weight: 700;
            color: var(--muted);
            display: flex;
            align-items: center;
            gap: 6px;
            flex-wrap: wrap;
        }
        .fixture-opp {
            font-size: 1.1rem;
            font-weight: 800;
            color: var(--text);
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }
        .fixture-right { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
        .fixture-details-bar {
            margin-top: 8px;
            padding-top: 8px;
            border-top: 1px dashed var(--border);
            display: flex;
            justify-content: space-between;
            align-items: center;
            font-size: 0.84rem;
            color: var(--muted);
            flex-wrap: wrap;
            gap: 8px;
        }

        .match-item {
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 16px;
            margin-bottom: 14px;
            background: #ffffff;
        }
        .match-top {
            display: flex;
            justify-content: space-between;
            align-items: flex-start;
            gap: 12px;
            margin-bottom: 8px;
            flex-wrap: wrap;
        }
        .opponent-name {
            font-size: 1.15rem;
            font-weight: 700;
            color: var(--text);
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }
        .match-meta {
            font-size: 0.8rem;
            color: var(--muted);
            margin-top: 4px;
            display: flex;
            align-items: center;
            gap: 10px;
            flex-wrap: wrap;
        }
        .aggregate-row {
            display: flex;
            align-items: center;
            justify-content: space-between;
            background: #f8faf9;
            border-radius: 8px;
            padding: 8px 12px;
            margin: 10px 0;
            font-size: 0.88rem;
            flex-wrap: wrap;
            gap: 6px;
        }
        .agg-label { font-weight: 600; color: var(--muted); }
        .agg-score { font-weight: 700; color: var(--text); }

        .rinks-grid {
            display: grid;
            grid-template-columns: repeat(4, 1fr);
            gap: 8px;
            margin-top: 10px;
        }
        @media (max-width: 500px) { .rinks-grid { grid-template-columns: repeat(2, 1fr); } }
        .rink-card {
            background: #fafcfb;
            border: 1px solid var(--border);
            padding: 8px 6px;
            border-radius: 8px;
            text-align: center;
        }
        .rink-card.rink-win { border-color: #86efac; background: #f0fdf4; }
        .rink-card.rink-loss { border-color: #fecaca; background: #fef2f2; }
        .rink-num { font-size: 0.72rem; text-transform: uppercase; font-weight: 700; color: var(--muted); margin-bottom: 2px; }
        .rink-score { font-size: 0.95rem; font-weight: 800; color: var(--text); }

        .match-actions {
            display: flex;
            justify-content: flex-end;
            margin-top: 10px;
            padding-top: 8px;
            border-top: 1px dashed var(--border);
        }
        .btn-delete-toggle {
            background: none;
            border: none;
            color: #94a3b8;
            font-size: 0.75rem;
            cursor: pointer;
            padding: 3px 8px;
            border-radius: 4px;
            display: inline-flex;
            align-items: center;
            gap: 4px;
            font-weight: 600;
        }
        .btn-delete-toggle:hover { color: #dc2626; background: #fee2e2; }
        .delete-form {
            display: none;
            align-items: center;
            gap: 6px;
            margin-top: 8px;
            background: #fef2f2;
            padding: 8px;
            border-radius: 6px;
            border: 1px solid #fecaca;
            flex-wrap: wrap;
        }
        .delete-form.active { display: flex; }
        .delete-pin-input {
            width: 140px !important;
            padding: 6px 8px !important;
            font-size: 0.8rem !important;
            margin-bottom: 0 !important;
        }
        .btn-delete-confirm {
            background: #dc2626 !important;
            color: white !important;
            padding: 6px 12px !important;
            font-size: 0.8rem !important;
            border-radius: 6px !important;
            border: none !important;
            cursor: pointer !important;
            font-weight: 700 !important;
        }

        /* Forms */
        label {
            display: block;
            font-size: 0.74rem;
            font-weight: 700;
            color: var(--muted);
            margin-bottom: 4px;
            text-transform: uppercase;
            letter-spacing: 0.04em;
        }
        input, select, textarea {
            width: 100%;
            padding: 9px 11px;
            border: 1px solid var(--border);
            border-radius: 8px;
            font-size: 0.92rem;
            background: #ffffff;
            color: var(--text);
            margin-bottom: 12px;
            font-family: inherit;
            transition: border-color 0.15s, box-shadow 0.15s;
        }
        input:focus, select:focus, textarea:focus {
            outline: none;
            border-color: var(--primary);
            box-shadow: 0 0 0 3px rgba(11, 70, 40, 0.12);
        }
        .form-row-2 {
            display: grid;
            grid-template-columns: 1fr 1fr;
            gap: 12px;
        }
        @media (max-width: 540px) { .form-row-2 { grid-template-columns: 1fr; } }

        .option-group {
            display: grid;
            grid-template-columns: 1fr 1fr;
            gap: 8px;
            margin-bottom: 14px;
        }
        .option-pill { position: relative; }
        .option-pill input[type="radio"] { position: absolute; opacity: 0; width: 0; height: 0; margin: 0; }
        .option-pill label {
            display: flex;
            align-items: center;
            justify-content: center;
            gap: 6px;
            padding: 10px 12px;
            background: #f8faf9;
            border: 2px solid var(--border);
            border-radius: 8px;
            font-size: 0.85rem;
            font-weight: 700;
            color: var(--muted);
            cursor: pointer;
            text-transform: none;
            margin-bottom: 0;
            transition: all 0.15s;
        }
        .option-pill input[type="radio"]:checked + label {
            background: var(--primary-light);
            border-color: var(--primary);
            color: var(--primary);
        }

        .rink-entry-header {
            display: grid;
            grid-template-columns: 70px 1fr 20px 1fr;
            gap: 8px;
            padding: 4px 8px;
            font-size: 0.72rem;
            font-weight: 700;
            color: var(--muted);
            text-transform: uppercase;
            text-align: center;
        }
        .rink-entry-row {
            display: grid;
            grid-template-columns: 70px 1fr 20px 1fr;
            align-items: center;
            gap: 8px;
            background: #f8faf9;
            border: 1px solid var(--border);
            padding: 8px;
            border-radius: 8px;
            margin-bottom: 8px;
        }
        .rink-entry-label { font-weight: 700; font-size: 0.85rem; color: var(--primary); text-align: left; padding-left: 4px; }
        .rink-entry-row input { margin-bottom: 0; text-align: center; font-weight: 700; font-size: 1.05rem; padding: 8px; }
        .rink-vs { text-align: center; font-weight: 700; color: var(--muted); }

        .live-preview {
            background: #f0fdf4;
            border: 1px solid #bbf7d0;
            border-radius: 8px;
            padding: 10px 14px;
            margin-bottom: 16px;
            display: flex;
            justify-content: space-between;
            align-items: center;
            font-size: 0.88rem;
            flex-wrap: wrap;
            gap: 8px;
        }
        .live-preview strong { color: var(--primary); }

        .btn-submit {
            background: var(--primary);
            color: white;
            border: none;
            padding: 13px 18px;
            border-radius: 8px;
            font-weight: 700;
            width: 100%;
            cursor: pointer;
            font-size: 0.96rem;
            box-shadow: 0 2px 6px rgba(11, 70, 40, 0.22);
            transition: background 0.15s;
        }
        .btn-submit:hover { background: var(--primary-hover); }

        .pin-wrapper {
            margin-top: 10px;
            padding: 12px;
            background: #fffbeb;
            border: 1px solid #fef08a;
            border-radius: 8px;
            margin-bottom: 16px;
        }
        .pin-wrapper label { color: #854d0e; }

        .upload-section {
            background: #f8faf9;
            border: 2px dashed #94a3b8;
            border-radius: 12px;
            padding: 18px;
            margin-bottom: 20px;
            display: none;
        }
        .upload-section.active { display: block; }
        .upload-toggle-btn {
            background: #0284c7;
            color: white;
            border: none;
            padding: 8px 14px;
            border-radius: 8px;
            font-weight: 700;
            font-size: 0.82rem;
            cursor: pointer;
            display: inline-flex;
            align-items: center;
            gap: 6px;
        }
        .upload-toggle-btn:hover { background: #0369a1; }
        .sample-format-box {
            background: #ffffff;
            border: 1px solid var(--border);
            border-radius: 6px;
            padding: 8px 12px;
            font-family: monospace;
            font-size: 0.78rem;
            color: #334155;
            margin: 8px 0 12px;
            line-height: 1.4;
        }

        /* Modals */
        .modal-backdrop {
            position: fixed;
            inset: 0;
            background: rgba(15, 23, 42, 0.6);
            backdrop-filter: blur(2px);
            display: none;
            align-items: center;
            justify-content: center;
            padding: 16px;
            z-index: 1000;
            overflow-y: auto;
        }
        .modal-backdrop.open { display: flex; }
        .modal-box {
            background: #ffffff;
            border-radius: 16px;
            width: 100%;
            max-width: 560px;
            max-height: 92vh;
            overflow-y: auto;
            box-shadow: 0 20px 50px rgba(0,0,0,0.25);
            border: 1px solid var(--border);
        }
        .modal-header {
            padding: 16px 20px;
            background: linear-gradient(135deg, #093c22 0%, #15803d 100%);
            color: #ffffff;
            display: flex;
            align-items: center;
            justify-content: space-between;
            border-radius: 15px 15px 0 0;
        }
        .modal-header h3 { margin: 0; font-size: 1.08rem; font-weight: 800; }
        .modal-close {
            background: rgba(255,255,255,0.2);
            color: #ffffff;
            border: none;
            width: 30px;
            height: 30px;
            border-radius: 50%;
            font-size: 1.1rem;
            cursor: pointer;
            display: inline-flex;
            align-items: center;
            justify-content: center;
            font-weight: 700;
        }
        .modal-close:hover { background: rgba(255,255,255,0.35); }
        .modal-body { padding: 18px 20px 20px; }
        .modal-date-banner {
            background: var(--primary-light);
            border: 1px solid #bbf7d0;
            color: var(--primary);
            padding: 10px 14px;
            border-radius: 10px;
            font-weight: 800;
            font-size: 0.95rem;
            margin-bottom: 14px;
            display: flex;
            align-items: center;
            justify-content: space-between;
            flex-wrap: wrap;
            gap: 6px;
        }

        .empty-state {
            text-align: center;
            padding: 36px 16px;
            color: var(--muted);
        }
        .empty-icon { font-size: 2.2rem; margin-bottom: 8px; }

        /* Club Fixture Secretaries Directory Table */
        .sec-table-wrap {
            overflow-x: auto;
            border: 1px solid var(--border);
            border-radius: 10px;
            background: #ffffff;
        }
        .sec-table {
            width: 100%;
            border-collapse: collapse;
            font-size: 0.85rem;
        }
        .sec-table th {
            text-align: left;
            padding: 10px 12px;
            background: #f4f7f5;
            color: var(--primary);
            font-weight: 800;
            font-size: 0.74rem;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            border-bottom: 2px solid var(--border);
            white-space: nowrap;
        }
        .sec-table td {
            padding: 10px 12px;
            border-bottom: 1px solid var(--border);
            vertical-align: middle;
        }
        .sec-table tr:last-child td { border-bottom: none; }
        .sec-table tr:hover td { background: #fbfdfb; }
        .sec-contact-link {
            color: var(--primary);
            text-decoration: none;
            font-weight: 600;
        }
        .sec-contact-link:hover { text-decoration: underline; }
        .autofill-hint {
            display: none;
            font-size: 0.76rem;
            font-weight: 700;
            color: #166534;
            background: #dcfce7;
            border: 1px solid #86efac;
            padding: 4px 10px;
            border-radius: 8px;
            margin-top: -6px;
            margin-bottom: 10px;
        }
        .autofill-hint.visible { display: block; }
        .input-locked {
            background: #f1f5f9 !important;
            color: #475569 !important;
            border-color: #cbd5e1 !important;
            cursor: not-allowed;
        }
        .field-lock-tag {
            display: inline-block;
            font-size: 0.7rem;
            font-weight: 700;
            color: #475569;
            background: #e2e8f0;
            padding: 1px 6px;
            border-radius: 4px;
            margin-left: 6px;
            vertical-align: middle;
        }
        .sec-details-panel {
            background: #f8fafc;
            border: 1px solid #cbd5e1;
            border-radius: 10px;
            padding: 12px 14px 4px;
            margin-bottom: 12px;
        }
        .sec-details-panel-title {
            font-size: 0.78rem;
            font-weight: 800;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            color: var(--primary);
            margin-bottom: 8px;
        }
        .danger-area-card {
            background: #fff;
            border: 1.5px solid #fecaca;
            border-top: 4px solid #dc2626;
            border-radius: 14px;
            padding: 20px 22px;
            margin-bottom: 18px;
        }
        .danger-area-banner {
            background: #fef2f2;
            border: 1px solid #fecaca;
            border-radius: 10px;
            padding: 12px 14px;
            color: #991b1b;
            font-size: 0.88rem;
            margin-bottom: 16px;
        }
        .footer-danger-link {
            color: #fca5a5 !important;
            border-left: 1px solid rgba(255,255,255,0.22);
            padding-left: 14px;
            margin-left: 4px;
            font-weight: 700 !important;
        }
        .footer-danger-link:hover {
            color: #fee2e2 !important;
        }
        .mobile-danger-section {
            margin-top: 12px;
            padding-top: 12px;
            border-top: 1px dashed #fca5a5;
        }
        .mobile-danger-link {
            color: #b91c1c !important;
            font-weight: 700 !important;
        }

        /* Subtle Secretary Login button */
        .btn-secretary-subtle {
            display: inline-flex;
            align-items: center;
            gap: 5px;
            background: transparent;
            color: var(--ink-muted);
            border: 1px solid rgba(15, 23, 42, 0.14);
            padding: 6px 11px;
            border-radius: 6px;
            font-family: inherit;
            font-size: 0.78rem;
            font-weight: 500;
            cursor: pointer;
            transition: color 0.15s ease, border-color 0.15s ease, background 0.15s ease;
            white-space: nowrap;
        }
        .btn-secretary-subtle:hover {
            color: var(--navy);
            border-color: rgba(15, 23, 42, 0.28);
            background: rgba(15, 23, 42, 0.04);
        }
        .mobile-sec-login-btn {
            display: block;
            width: 100%;
            background: transparent;
            color: var(--ink-muted);
            border: 1px solid var(--ivory-border);
            padding: 9px 12px;
            border-radius: 6px;
            font-family: inherit;
            font-size: 0.84rem;
            font-weight: 500;
            cursor: pointer;
            text-align: center;
        }
        .mobile-sec-login-btn:hover {
            color: var(--navy);
            background: rgba(15, 23, 42, 0.04);
        }

        /* All Games Summary card */
        .stat-card-allgames {
            background: linear-gradient(180deg, #ffffff 0%, #f8fafc 100%);
            border: 1px solid var(--border);
            padding: 12px 14px;
        }
        .all-games-rows {
            display: flex;
            flex-direction: column;
            gap: 6px;
        }
        .all-games-row {
            display: grid;
            grid-template-columns: 1.1fr repeat(3, 1fr);
            align-items: center;
            gap: 6px;
            background: #ffffff;
            border: 1px solid #e2e8f0;
            border-radius: 7px;
            padding: 5px 8px;
            font-size: 0.78rem;
        }
        .all-games-cat {
            text-align: left;
            font-weight: 800;
            color: var(--text);
            font-size: 0.76rem;
            letter-spacing: 0.01em;
        }
        .wdl-chip {
            display: inline-flex;
            align-items: baseline;
            justify-content: center;
            gap: 2px;
            font-weight: 800;
            font-size: 0.86rem;
            padding: 2px 4px;
            border-radius: 5px;
        }
        .wdl-chip small {
            font-size: 0.66rem;
            font-weight: 700;
            opacity: 0.82;
        }
        .wdl-win { background: #dcfce7; color: #166534; }
        .wdl-draw { background: #f1f5f9; color: #475569; }
        .wdl-loss { background: #fee2e2; color: #991b1b; }

        /* Compact rink score pills on merged Fixtures & Results cards */
        .fixture-rinks-strip {
            display: flex;
            flex-wrap: wrap;
            gap: 6px;
            margin-top: 6px;
        }
        .fixture-rink-pill {
            font-size: 0.74rem;
            font-weight: 700;
            padding: 2px 8px;
            border-radius: 6px;
            background: #ffffff;
            border: 1px solid var(--border);
            color: var(--text);
        }
        .fixture-rink-pill.r-win { background: #f0fdf4; border-color: #bbf7d0; color: #166534; }
        .fixture-rink-pill.r-loss { background: #fef2f2; border-color: #fecaca; color: #991b1b; }

        /* Secretary Mode Hub Page */
        .sec-hub-grid {
            display: grid;
            grid-template-columns: repeat(auto-fill, minmax(250px, 1fr));
            gap: 14px;
            margin-top: 14px;
        }
        .sec-hub-tile {
            display: flex;
            flex-direction: column;
            align-items: flex-start;
            text-align: left;
            gap: 6px;
            padding: 16px 18px;
            background: #ffffff;
            border: 1px solid var(--border);
            border-radius: 12px;
            text-decoration: none;
            color: var(--text);
            cursor: pointer;
            font-family: inherit;
            transition: border-color 0.15s ease, box-shadow 0.15s ease, transform 0.12s ease;
            position: relative;
        }
        .sec-hub-tile:hover {
            border-color: var(--primary);
            box-shadow: 0 4px 12px rgba(11, 70, 40, 0.08);
            transform: translateY(-1px);
        }
        .sec-hub-tile-highlight {
            background: linear-gradient(180deg, #ffffff 0%, #fffbeb 100%);
            border-color: #fde68a;
        }
        .sec-hub-tile-highlight:hover {
            border-color: #f59e0b;
        }
        .sec-hub-tile-top {
            width: 100%;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 8px;
        }
        .sec-hub-tile-icon {
            font-size: 1.35rem;
            line-height: 1;
        }
        .sec-hub-tile-title {
            font-size: 0.98rem;
            font-weight: 800;
            color: var(--text);
            margin-top: 2px;
        }
        .sec-hub-tile-desc {
            font-size: 0.8rem;
            color: var(--muted);
            line-height: 1.4;
        }
        .sec-hub-footer-bar {
            margin-top: 22px;
            padding-top: 16px;
            border-top: 1px dashed var(--border);
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
        }

        /* Unconfirmed Fixtures & Clubs Without Fixture Report */
        .unconfirmed-kpi-grid {
            display: grid;
            grid-template-columns: repeat(3, 1fr);
            gap: 12px;
            margin-bottom: 18px;
        }
        @media (max-width: 680px) {
            .unconfirmed-kpi-grid { grid-template-columns: 1fr; }
        }
        .unconfirmed-kpi {
            background: var(--card-bg);
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 14px 16px;
            text-align: center;
        }
        .unconfirmed-kpi-val {
            font-size: 1.55rem;
            font-weight: 800;
            line-height: 1.1;
        }
        .unconfirmed-kpi-lbl {
            font-size: 0.74rem;
            font-weight: 800;
            text-transform: uppercase;
            letter-spacing: 0.04em;
            color: var(--muted);
            margin-top: 4px;
        }
        .unconfirmed-item {
            border: 1px solid var(--border);
            border-left: 4px solid #f59e0b;
            border-radius: 10px;
            padding: 13px 15px;
            margin-bottom: 10px;
            background: #ffffff;
            display: flex;
            align-items: center;
            justify-content: space-between;
            gap: 12px;
            flex-wrap: wrap;
        }

        footer {
            text-align: center;
            margin-top: 32px;
            font-size: 0.8rem;
            color: var(--muted);
        }
        footer a { color: var(--primary); text-decoration: none; font-weight: 600; }
    </style>
</head>
<body>
    <!-- Unified Heritage Top Navigation Bar (Matches northwickbowlingclub.uk with updated menu items) -->
    <header class="site-header">
        <div class="site-header-inner">
            <a href="/" class="site-brand">Northwick Bowling Club</a>

            <nav class="site-nav" aria-label="Primary">
                <a href="/?view=fixtures" class="site-nav-link {% if active_view in ('fixtures', 'fixture_detail') %}active{% endif %}">Fixtures &amp; Results</a>
                <a href="/#news" class="site-nav-link">News</a>
                <a href="/#membership" class="site-nav-link">Membership</a>
                <a href="/#location" class="site-nav-link">Find Us</a>
                {% if can_access_calendar %}
                <a href="/?view=calendar" class="site-nav-link {% if active_view == 'calendar' %}active{% endif %}">{{ active_season_year }} Calendar</a>
                {% endif %}
                {% if is_secretary %}
                <a href="/?view=secretary" class="site-nav-link {% if active_view in ('secretary', 'secretaries', 'unconfirmed', 'danger', 'record') %}active{% endif %}">Secretary</a>
                {% endif %}
            </nav>

            <div class="site-header-actions">
                {% if not is_secretary %}
                    <button type="button" class="btn-secretary-subtle site-header-desktop-cta" onclick="openModal('secretaryAuthModal')">Secretary Login</button>
                {% endif %}
                <button type="button" class="mobile-menu-btn" id="mobileMenuBtn" aria-label="Open navigation menu" aria-expanded="false" onclick="toggleMobileNav()">☰</button>
            </div>
        </div>

        <nav id="mobileNavDrawer" class="mobile-nav-drawer" aria-label="Mobile navigation">
            <a href="/" onclick="toggleMobileNav(false)">Home</a>
            <a href="/?view=fixtures" onclick="toggleMobileNav(false)">Fixtures &amp; Results</a>
            <a href="/#news" onclick="toggleMobileNav(false)">Club News</a>
            <a href="/#membership" onclick="toggleMobileNav(false)">Membership</a>
            <a href="/#location" onclick="toggleMobileNav(false)">Find Us</a>
            {% if can_access_calendar %}
            <a href="/?view=calendar" onclick="toggleMobileNav(false)">{{ active_season_year }} Calendar</a>
            {% endif %}
            {% if is_secretary %}
            <a href="/?view=secretary" onclick="toggleMobileNav(false)">Secretary</a>
            {% endif %}
            {% if not is_secretary %}
            <div style="padding-top:10px;">
                <button type="button" class="mobile-sec-login-btn" onclick="toggleMobileNav(false); openModal('secretaryAuthModal')">Secretary Login</button>
            </div>
            {% else %}
            <div class="mobile-danger-section">
                <a href="/?view=danger" class="mobile-danger-link" onclick="toggleMobileNav(false)">⚠️ Danger Area</a>
            </div>
            {% endif %}
        </nav>
    </header>

{% if active_view == 'home' %}
    <!-- ====================================================== -->
    <!-- HOME LANDING PAGE (MATCHES northwickbowlingclub.uk)    -->
    <!-- ====================================================== -->
    <main class="home-main">
        {% if is_secretary %}
        <div class="nbc-wrap" style="padding:18px 24px 0;">
            <div class="secretary-banner" style="margin-bottom:0;">
                <div class="secretary-banner-title">
                    <a href="/?view=secretary" style="color:#ffffff; text-decoration:none;">Secretary Mode</a>
                    {% if cal_data.counts.pending > 0 %}
                        <span class="badge" style="background:#f59e0b; color:#fff;">{{ cal_data.counts.pending }} Pending</span>
                    {% endif %}
                </div>
                <div class="secretary-banner-actions">
                    <a href="/?view=secretary" class="btn-action btn-dark">Secretary Menu</a>
                    <a href="/?view=record" class="btn-action btn-primary">📝 Record Score</a>
                    <a href="/?view=unconfirmed" class="btn-action btn-dark">Unconfirmed{% if unconfirmed_fixtures|length > 0 %} ({{ unconfirmed_fixtures|length }}){% endif %}</a>
                    <a href="/?view=calendar" class="btn-action btn-dark">{{ active_season_year }} Calendar</a>
                    <form method="POST" action="/secretary/logout" style="margin:0;">
                        <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                        <button type="submit" class="btn-action btn-danger">Sign Out</button>
                    </form>
                </div>
            </div>
        </div>
        {% endif %}

        {% with messages = get_flashed_messages(with_categories=true) %}
          {% if messages %}
          <div class="nbc-wrap" style="padding:16px 24px 0;">
            {% for category, message in messages %}
              <div class="flash {% if category == 'error' %}flash-error{% endif %}" style="margin-bottom:8px;">
                <span>{% if category == 'error' %}⚠️{% else %}✅{% endif %}</span>
                <span>{{ message }}</span>
              </div>
            {% endfor %}
          </div>
          {% endif %}
        {% endwith %}

        <!-- Hero Split -->
        <section class="nbc-section nbc-section-hero">
            <div class="nbc-wrap">
                <div class="nbc-hero-grid">
                    <div class="nbc-hero-left">
                        <div>
                            <p class="nbc-kicker">Blockley Village &middot; Gloucestershire</p>
                            <h1 class="nbc-hero-h1">Welcome to Northwick Bowling Club</h1>
                            <p class="nbc-hero-lead">
                                Located in the centre of Blockley Village &mdash; a welcoming Cotswold lawn green for local members, visiting teams, and bowlers of every ability.
                            </p>
                            <div class="nbc-hero-ctas">
                                <a href="#membership" class="btn-heritage-primary">Become a Member</a>
                                <a href="/?view=fixtures" class="nbc-text-link">Fixtures &amp; Results &rarr;</a>
                            </div>
                        </div>

                        <div class="nbc-crest-lockup">
                            <img src="/static/club_arms.png" alt="Northwick Coat of Arms">
                            <div>
                                <p class="font-serif" style="font-style:italic; font-size:1.05rem; color:var(--navy); margin:0; line-height:1.3;">
                                    Par Ternis Suppar
                                </p>
                                <p class="tabular-nums" style="font-size:0.78rem; color:var(--ink-muted); margin:4px 0 0;">
                                    Registered Charity &middot; Postcode GL56 9BB
                                </p>
                            </div>
                        </div>
                    </div>

                    <div id="gallery" class="nbc-hero-photo-col">
                        <button type="button" class="nbc-hero-photo-btn" onclick="openModal('photoLightboxModal')" aria-label="Open full-size view of the Northwick Bowling Club green">
                            <img src="/static/green_pavilion.jpeg" alt="A view of the Northwick Bowling Club green and pavilion in Blockley">
                            <span class="nbc-photo-caption-btn">View Full Green</span>
                        </button>
                        <div class="nbc-photo-meta">
                            <span class="font-serif" style="font-style:italic; font-size:0.9rem;">The Bowling Green &amp; Pavilion, Blockley Village</span>
                            <span>Gloucestershire &middot; Cotswolds</span>
                        </div>
                    </div>
                </div>

                <!-- 3-Column Operational Utility Strip -->
                <dl class="nbc-utility-strip">
                    <div class="nbc-utility-item">
                        <dt>Location</dt>
                        <dd class="tabular-nums">Blockley Village &middot; GL56 9BB</dd>
                    </div>
                    <div class="nbc-utility-item">
                        <dt>Club Purpose</dt>
                        <dd>Registered Charity &middot; Open to All</dd>
                    </div>
                    <div class="nbc-utility-item">
                        <dt>Parking</dt>
                        <dd>Reserved Grass Parking at Gates</dd>
                    </div>
                </dl>
            </div>
        </section>

        <!-- Upcoming Fixtures Preview (Live from Club Database) -->
        <section id="fixtures" class="nbc-section nbc-section-white">
            <div class="nbc-wrap">
                <div style="display:flex; flex-wrap:wrap; align-items:flex-end; justify-content:space-between; gap:16px; padding-bottom:28px; border-bottom:1px solid var(--ivory-border);">
                    <div>
                        <p class="nbc-kicker">Season Schedule &middot; Live Fixtures</p>
                        <h2 class="nbc-section-h2">Upcoming Fixtures &amp; Events</h2>
                    </div>
                    <div style="display:flex; gap:20px; align-items:center; flex-wrap:wrap;">
                        <a href="/?view=fixtures" class="nbc-text-link">All Fixtures &amp; Results &rarr;</a>
                    </div>
                </div>

                {% if upcoming_fixtures_home %}
                <div class="nbc-fixtures-grid">
                    {% for f in upcoming_fixtures_home %}
                    <a href="/fixture/{{ f.fixture_id }}" class="nbc-fixture-card">
                        <div>
                            <div class="nbc-fixture-card-top">
                                <div class="tabular-nums" style="display:flex; align-items:baseline; gap:8px;">
                                    <span class="nbc-fixture-day">{{ f.day_num }}</span>
                                    <span style="font-size:0.78rem; font-weight:500; color:var(--ink-muted);">{{ f.month_year }}</span>
                                </div>
                                <span style="font-size:0.78rem; color:var(--ink-muted);">{{ f.weekday }}</span>
                            </div>
                            <h3 class="font-serif" style="font-size:1.45rem; font-weight:600; color:var(--navy); margin:0 0 8px; line-height:1.2;">
                                {{ f.opponent }}
                            </h3>
                            <div style="font-size:0.8rem; color:var(--ink-muted); display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
                                <span>{{ f.match_type }}</span>
                                <span aria-hidden="true">&middot;</span>
                                <span>{% if f.venue == 'Home' %}At Home{% else %}Away{% endif %}</span>
                                {% if f.start_time %}
                                <span aria-hidden="true">&middot;</span>
                                <span class="tabular-nums">{{ f.start_time }}</span>
                                {% endif %}
                            </div>
                        </div>
                        <div style="margin-top:16px; font-size:0.8rem; font-weight:500; color:var(--primary);">
                            View details &rarr;
                        </div>
                    </a>
                    {% endfor %}
                </div>
                {% else %}
                <div style="margin-top:28px; padding:36px 24px; background:var(--ivory); border:1px solid var(--ivory-border); border-radius:3px; text-align:center;">
                    <p class="font-serif" style="font-size:1.5rem; font-weight:600; color:var(--navy); margin:0 0 6px;">
                        Season fixtures will appear here
                    </p>
                    <p style="font-size:0.88rem; color:var(--ink-muted); margin:0 0 18px;">
                        Browse the full fixtures schedule or view previous match scorecards.
                    </p>
                    <div style="display:flex; justify-content:center; gap:12px; flex-wrap:wrap;">
                        <a href="/?view=fixtures" class="btn-heritage-primary">View Fixtures &amp; Results</a>
                    </div>
                </div>
                {% endif %}
            </div>
        </section>

        <!-- Latest Club News (Managed in Secretary Mode) -->
        <section id="news" class="nbc-section nbc-section-ivory">
            <div class="nbc-wrap">
                <div style="display:flex; flex-wrap:wrap; align-items:flex-end; justify-content:space-between; gap:16px; padding-bottom:28px; border-bottom:1px solid var(--ivory-border);">
                    <div>
                        <p class="nbc-kicker">Club Announcements &middot; News &amp; Reports</p>
                        <h2 class="nbc-section-h2">Latest Club News</h2>
                    </div>
                    {% if is_secretary %}
                    <button type="button" class="btn-heritage-primary" onclick="openNewsEditor()">
                        + Add News Item
                    </button>
                    {% endif %}
                </div>

                {% if club_news %}
                <div id="clubNewsGrid" class="nbc-news-grid {% if club_news|length == 1 %}nbc-news-grid--1{% elif club_news|length == 2 %}nbc-news-grid--2{% endif %}">
                    {% for item in club_news %}
                    <article class="nbc-news-card {% if loop.index > 6 %}nbc-news-hidden-item{% endif %}">
                        <button type="button" class="nbc-news-card-clickable" onclick="openNewsReader({{ item.id }})">
                            <div class="nbc-news-meta tabular-nums">
                                {% if item.is_pinned %}
                                <span class="nbc-news-pinned">Pinned</span>
                                <span aria-hidden="true">&middot;</span>
                                {% endif %}
                                <span>{{ item.pretty_date }}</span>
                                <span aria-hidden="true">&middot;</span>
                                <span>{{ item.category }}</span>
                            </div>
                            <h3 class="nbc-news-title">{{ item.title }}</h3>
                            <p class="nbc-news-excerpt">{{ item.excerpt }}</p>
                        </button>

                        <div class="nbc-news-card-footer">
                            <button type="button" class="nbc-news-read-link" onclick="openNewsReader({{ item.id }})">
                                Read article &rarr;
                            </button>

                            {% if is_secretary %}
                            <div class="nbc-news-sec-controls">
                                <button type="button" class="nbc-news-mini-btn" onclick="openNewsEditor({{ item.id }})">Edit</button>
                                <form method="POST" action="/news/{{ item.id }}/pin" style="margin:0;">
                                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                                    <input type="hidden" name="next_url" value="/#news">
                                    <button type="submit" class="nbc-news-mini-btn">{% if item.is_pinned %}Unpin{% else %}Pin{% endif %}</button>
                                </form>
                                <button type="button" class="nbc-news-mini-btn nbc-news-mini-btn--danger" onclick="toggleNewsDeleteConfirm({{ item.id }})">Delete</button>
                            </div>
                            {% endif %}
                        </div>

                        {% if is_secretary %}
                        <div id="newsDeleteConfirm-{{ item.id }}" style="display:none; margin-top:12px; padding-top:12px; border-top:1px dashed #fecaca; align-items:center; justify-content:space-between; gap:8px; flex-wrap:wrap;">
                            <span style="font-size:0.78rem; color:#991b1b;">Delete this news item?</span>
                            <div style="display:flex; gap:6px;">
                                <button type="button" class="nbc-news-mini-btn" onclick="toggleNewsDeleteConfirm({{ item.id }}, false)">Cancel</button>
                                <form method="POST" action="/news/{{ item.id }}/delete" style="margin:0;">
                                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                                    <input type="hidden" name="next_url" value="/#news">
                                    <button type="submit" class="nbc-news-mini-btn nbc-news-mini-btn--danger" style="font-weight:700;">Confirm Delete</button>
                                </form>
                            </div>
                        </div>
                        {% endif %}
                    </article>
                    {% endfor %}
                </div>

                {% if club_news|length > 6 %}
                <div style="margin-top:26px; text-align:center;">
                    <button type="button" id="toggleAllNewsBtn" class="btn-heritage-outline" onclick="toggleAllClubNews(this)">
                        Show all {{ club_news|length }} news items
                    </button>
                </div>
                {% endif %}
                {% else %}
                <div style="margin-top:28px; padding:36px 24px; background:#ffffff; border:1px solid var(--ivory-border); border-radius:3px; text-align:center;">
                    <p class="font-serif" style="font-size:1.5rem; font-weight:600; color:var(--navy); margin:0 0 6px;">
                        Club updates &amp; news coming soon
                    </p>
                    <p style="font-size:0.88rem; color:var(--ink-muted); margin:0 {% if is_secretary %}0 18px{% endif %};">
                        {% if is_secretary %}
                            Publish your first club announcement, match report, or green update directly from Secretary Mode.
                        {% else %}
                            Check back soon for match reports, green updates, and village social events from the Club Secretary.
                        {% endif %}
                    </p>
                    {% if is_secretary %}
                    <button type="button" class="btn-heritage-primary" onclick="openNewsEditor()">
                        + Publish First News Item
                    </button>
                    {% endif %}
                </div>
                {% endif %}
            </div>
        </section>

        <!-- Membership & Heritage -->
        <section id="membership" class="nbc-section nbc-section-white">
            <div class="nbc-wrap">
                <div class="nbc-two-col">
                    <div>
                        <p class="nbc-kicker">Membership &middot; Registered Charity</p>
                        <h2 class="nbc-section-h2">Join Our Club</h2>

                        <div class="nbc-arms-card" style="background:var(--ivory);">
                            <img src="/static/club_arms.png" alt="Northwick Bowling Club Coat of Arms">
                            <p class="font-serif" style="font-style:italic; font-size:1.15rem; color:var(--navy); line-height:1.55; margin:0;">
                                &ldquo;To provide bowling facilities for local members, visiting teams, and others in the village who wish to play.&rdquo;
                            </p>
                            <p style="font-size:0.78rem; color:var(--ink-muted); margin:12px 0 0;">
                                Northwick Bowling Club &middot; Blockley
                            </p>
                        </div>
                    </div>

                    <div>
                        <div style="font-size:1.02rem; color:#44403C; line-height:1.7; max-width:62ch;">
                            <p style="margin-top:0;">
                                We welcome bowlers of all abilities, from seasoned players to complete beginners. Membership includes access to our green, participation in club fixtures, and social events.
                            </p>
                            <p style="margin-bottom:0;">
                                As a registered charity, our stated purpose is to provide bowling facilities for local members, visiting teams, and others in the village who wish to play.
                            </p>
                        </div>

                        <ol class="nbc-numbered-list">
                            <li>
                                <span class="font-serif" style="font-size:1.15rem; font-weight:600; color:var(--navy);">01. All Abilities Welcome</span>
                                <span style="font-size:0.88rem; color:var(--ink-muted); line-height:1.6;">Whether you have bowled for years or are stepping onto a green for the very first time, you will find a warm welcome.</span>
                            </li>
                            <li>
                                <span class="font-serif" style="font-size:1.15rem; font-weight:600; color:var(--navy);">02. Green &amp; Club Fixtures</span>
                                <span style="font-size:0.88rem; color:var(--ink-muted); line-height:1.6;">Access to our village bowling green throughout the season alongside club matches and fixtures against visiting teams.</span>
                            </li>
                            <li>
                                <span class="font-serif" style="font-size:1.15rem; font-weight:600; color:var(--navy);">03. Village Social Events</span>
                                <span style="font-size:0.88rem; color:var(--ink-muted); line-height:1.6;">Regular friendly roll-ups, pavilion gatherings, and community social occasions right in the centre of Blockley.</span>
                            </li>
                        </ol>

                        <div style="margin-top:32px; display:flex; flex-wrap:wrap; align-items:center; gap:18px;">
                            <a href="mailto:secretary@northwickbowlingclub.uk" class="btn-heritage-primary">
                                Email the Club Secretary
                            </a>
                            <button type="button" class="btn-heritage-outline" onclick="openModal('visitorPolicyModal')">
                                Visitor Policy
                            </button>
                        </div>
                    </div>
                </div>
            </div>
        </section>

        <!-- Find Us & Contacts -->
        <section id="location" class="nbc-section nbc-section-ivory">
            <div class="nbc-wrap">
                <div class="nbc-two-col-even">
                    <div>
                        <p class="nbc-kicker">Visit the Green</p>
                        <h2 class="nbc-section-h2">Find Us in Blockley</h2>
                        <p style="font-size:0.98rem; color:var(--ink-muted); line-height:1.65; margin-top:14px;">
                            Situated in the heart of Blockley Village in the North Cotswolds, with grass parking directly outside the club gates.
                        </p>

                        <dl class="nbc-dl-list">
                            <div class="nbc-dl-row">
                                <div>
                                    <dt style="font-size:0.75rem; color:var(--ink-muted);">Postcode</dt>
                                    <dd class="tabular-nums" style="font-size:1rem; font-weight:500; color:var(--navy); margin:2px 0 0;">GL56 9BB</dd>
                                </div>
                                <button type="button" class="nbc-copy-btn" onclick="copyTextValue('GL56 9BB', this)">Copy Postcode</button>
                            </div>
                            <div class="nbc-dl-row" style="display:block;">
                                <dt style="font-size:0.75rem; color:var(--ink-muted);">Parking</dt>
                                <dd style="font-size:0.88rem; color:var(--ink); margin:4px 0 0; line-height:1.6;">Reserved parking is available on the grass in front of the club gates.</dd>
                            </div>
                            <div class="nbc-dl-row">
                                <div>
                                    <dt style="font-size:0.75rem; color:var(--ink-muted);">Visitor Policy</dt>
                                    <dd class="tabular-nums" style="font-size:0.88rem; color:var(--ink); margin:2px 0 0;">&pound;3 per day when accompanied by a Full Member</dd>
                                </div>
                                <button type="button" class="nbc-copy-btn" onclick="openModal('visitorPolicyModal')">View Policy</button>
                            </div>
                        </dl>

                        <div style="margin-top:28px;">
                            <a href="https://maps.app.goo.gl/PenRF1spJ5hiNSD3A" target="_blank" rel="noopener noreferrer" class="btn-heritage-primary">
                                View on Google Maps &#8599;
                            </a>
                        </div>
                    </div>

                    <div id="socials">
                        <p class="nbc-kicker">Get in Touch</p>
                        <h2 class="nbc-section-h2">Club Contacts &amp; Socials</h2>
                        <p style="font-size:0.98rem; color:var(--ink-muted); line-height:1.65; margin-top:14px;">
                            Reach out directly for general membership enquiries, visiting matches, or village updates.
                        </p>

                        <div class="nbc-dl-list">
                            <div class="nbc-dl-row">
                                <div style="min-width:0;">
                                    <div style="font-size:0.75rem; color:var(--ink-muted);">Club &amp; Fixtures Secretary</div>
                                    <a href="mailto:secretary@northwickbowlingclub.uk" style="display:block; font-size:0.98rem; font-weight:500; color:var(--navy); margin-top:2px; text-decoration:underline; text-underline-offset:4px;">
                                        secretary@northwickbowlingclub.uk
                                    </a>
                                </div>
                                <button type="button" class="nbc-copy-btn" onclick="copyTextValue('secretary@northwickbowlingclub.uk', this)">Copy Email</button>
                            </div>
                        </div>

                        <div style="margin-top:32px;">
                            <p class="nbc-kicker" style="margin-bottom:14px;">Community Channels</p>
                            <div class="nbc-social-grid">
                                <a href="https://nextdoor.co.uk/g/hkeox2dxh/" target="_blank" rel="noopener noreferrer" class="nbc-social-card">
                                    <div style="display:flex; justify-content:space-between; align-items:center; gap:8px;">
                                        <span style="font-size:0.88rem; font-weight:500;">Nextdoor</span>
                                        <span style="color:var(--ink-muted);">&#8599;</span>
                                    </div>
                                    <span style="font-size:0.75rem; color:var(--ink-muted); margin-top:6px;">Village group</span>
                                </a>
                                <a href="https://www.facebook.com/groups/1956228275018181/" target="_blank" rel="noopener noreferrer" class="nbc-social-card">
                                    <div style="display:flex; justify-content:space-between; align-items:center; gap:8px;">
                                        <span style="font-size:0.88rem; font-weight:500;">Facebook</span>
                                        <span style="color:var(--ink-muted);">&#8599;</span>
                                    </div>
                                    <span style="font-size:0.75rem; color:var(--ink-muted); margin-top:6px;">Club community</span>
                                </a>
                                <a href="https://www.instagram.com/northwickbowlingblockley/" target="_blank" rel="noopener noreferrer" class="nbc-social-card">
                                    <div style="display:flex; justify-content:space-between; align-items:center; gap:8px;">
                                        <span style="font-size:0.88rem; font-weight:500;">Instagram</span>
                                        <span style="color:var(--ink-muted);">&#8599;</span>
                                    </div>
                                    <span style="font-size:0.75rem; color:var(--ink-muted); margin-top:6px; overflow:hidden; text-overflow:ellipsis;">@northwickbowlingblockley</span>
                                </a>
                            </div>
                        </div>
                    </div>
                </div>
            </div>
        </section>
    </main>
{% else %}
<div class="container">

    <!-- Secretary Mode Active Bar -->
    {% if is_secretary and active_view != 'secretary' %}
    <div class="secretary-banner">
        <div class="secretary-banner-title">
            <a href="/?view=secretary" style="color:#ffffff; text-decoration:none;">Secretary Mode</a>
            {% if cal_data.counts.pending > 0 %}
                <span class="badge" style="background:#f59e0b; color:#fff;">{{ cal_data.counts.pending }} Pending</span>
            {% endif %}
        </div>
        <div class="secretary-banner-actions">
            {% if active_view == 'calendar' %}
                {% if cal_dow == 'all_days' %}
                    <a href="/?view=calendar&dow=target" class="btn-action btn-dark">Match Days Only</a>
                {% else %}
                    <a href="/?view=calendar&dow=all_days" class="btn-action btn-dark">Show All Days</a>
                {% endif %}
            {% endif %}
            <a href="/?view=secretary" class="btn-action btn-dark">Secretary Menu</a>
            <a href="/?view=record" class="btn-action btn-primary">📝 Record Score</a>
            <a href="/?view=unconfirmed" class="btn-action btn-dark">Unconfirmed{% if unconfirmed_fixtures|length > 0 %} ({{ unconfirmed_fixtures|length }}){% endif %}</a>
            <button type="button" class="btn-action btn-dark" onclick="openModal('summaryModal')">Fixture Summary</button>
            <a href="/?view=secretaries" class="btn-action btn-dark">Secretaries</a>
            <form method="POST" action="/secretary/logout" style="margin:0;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <button type="submit" class="btn-action btn-danger">Sign Out</button>
            </form>
        </div>
    </div>
    {% elif is_calendar_guest and active_view == 'calendar' %}
    <div class="guest-cal-banner">
        <span><strong>Visiting Fixtures Secretary Access:</strong> You are viewing Northwick Bowling Club's private {{ active_season_year }} fixture availability calendar. Click any Available date below to propose a fixture.</span>
    </div>
    {% endif %}

    <!-- Flash Notifications -->
    {% with messages = get_flashed_messages(with_categories=true) %}
      {% if messages %}
        {% for category, message in messages %}
          <div class="flash {% if category == 'error' %}flash-error{% endif %}">
            <span>{% if category == 'error' %}⚠️{% else %}✅{% endif %}</span>
            <span>{{ message }}</span>
          </div>
        {% endfor %}
      {% endif %}
    {% endwith %}

    <!-- Season Overview Statistics (Shown on Fixtures & Results / Record Score Views) -->
    {% if active_view in ('fixtures', 'record') %}
    <div class="stats-grid">
        <div class="stat-card stat-card-ncl">
            <div class="stat-card-title">🏆 NCL Summary</div>
            <div class="ncl-summary-grid">
                <div class="ncl-metric">
                    <span class="ncl-val" style="color: var(--text);">{{ stats.ncl_played }}</span>
                    <span class="ncl-lbl"># Matches</span>
                </div>
                <div class="ncl-metric">
                    <span class="ncl-val" style="color: var(--primary);">{{ stats.ncl_home_pts }}</span>
                    <span class="ncl-lbl">Points</span>
                </div>
                <div class="ncl-metric">
                    <span class="ncl-val" style="color: #166534;">{{ stats.ncl_shots_for }}</span>
                    <span class="ncl-lbl">Shots For</span>
                </div>
                <div class="ncl-metric">
                    <span class="ncl-val" style="color: #991b1b;">{{ stats.ncl_shots_against }}</span>
                    <span class="ncl-lbl">Shots Against</span>
                </div>
            </div>
        </div>

        <div class="stat-card">
            <div class="stat-value">{{ season_counts.total }}</div>
            <div class="stat-label">Total Matches</div>
            <div class="stat-sub">
                {{ stats.ncl_played }} NCL &bull; {{ stats.friendly_played }} Friendly
            </div>
        </div>

        <div class="stat-card stat-card-allgames">
            <div class="stat-card-title">📊 All Games Summary</div>
            <div class="all-games-rows">
                <div class="all-games-row">
                    <span class="all-games-cat">🏆 NCL</span>
                    <span class="wdl-chip wdl-win" title="NCL Wins">{{ stats.ncl_wins }}<small>W</small></span>
                    <span class="wdl-chip wdl-draw" title="NCL Draws">{{ stats.ncl_draws }}<small>D</small></span>
                    <span class="wdl-chip wdl-loss" title="NCL Losses">{{ stats.ncl_losses }}<small>L</small></span>
                </div>
                <div class="all-games-row">
                    <span class="all-games-cat">🤝 Friendlies</span>
                    <span class="wdl-chip wdl-win" title="Friendly Wins">{{ stats.friendly_wins }}<small>W</small></span>
                    <span class="wdl-chip wdl-draw" title="Friendly Draws">{{ stats.friendly_draws }}<small>D</small></span>
                    <span class="wdl-chip wdl-loss" title="Friendly Losses">{{ stats.friendly_losses }}<small>L</small></span>
                </div>
            </div>
            <div class="stat-sub" style="margin-top:6px;">
                Overall: {{ stats.wins }}W &bull; {{ stats.draws }}D &bull; {{ stats.losses }}L
            </div>
        </div>
    </div>
    {% endif %}

    <!-- ====================================================== -->
    <!-- VIEW 0: 2027 SEASON CALENDAR & VISITING CLUB REQUESTS  -->
    <!-- ====================================================== -->
    {% if active_view == 'calendar' %}

        <!-- Secretary Pending Requests Review Queue -->
        {% if is_secretary and cal_data.pending_requests %}
        <div class="pending-queue-card">
            <div style="display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:8px;">
                <h2 style="margin:0; font-size:1.05rem; color:#92400e;">⏳ Pending Fixture Requests Awaiting Approval ({{ cal_data.pending_requests|length }})</h2>
                <span style="font-size:0.78rem; color:#92400e; font-weight:600;">Only visible in Secretary Mode</span>
            </div>

            {% for req in cal_data.pending_requests %}
            <div class="pending-req-item">
                <div style="display:flex; justify-content:space-between; align-items:flex-start; gap:10px; flex-wrap:wrap;">
                    <div>
                        <div style="font-size:1.02rem; font-weight:800; color:var(--text);">
                            {{ req.visiting_club }} &mdash; <span style="color:var(--primary);">{{ req.pretty_date }}</span>{% if req.proposed_time %} <span style="color:#92400e;">&bull; 🕒 {{ req.proposed_time }}</span>{% endif %}
                        </div>
                        <div style="font-size:0.8rem; color:var(--muted);">
                            Submitted: {{ req.created_at }} &bull; Venue: <strong>{{ req.preferred_venue }}</strong>{% if req.bowling_format %} &bull; Format: <strong>{{ req.bowling_format }}</strong>{% endif %}
                        </div>
                    </div>
                    <div style="display:flex; gap:8px; flex-wrap:wrap;">
                        <button type="button" class="btn-action btn-primary"
                            data-req-id="{{ req.id }}"
                            data-slot-date="{{ req.slot_date }}"
                            data-pretty-date="{{ req.pretty_date }}"
                            data-club="{{ req.visiting_club }}"
                            data-contact="{{ req.contact_name }}"
                            data-email="{{ req.contact_email }}"
                            data-phone="{{ req.contact_phone }}"
                            data-venue="{{ req.preferred_venue }}"
                            data-address="{{ req.display_address }}"
                            data-format="{{ req.format_rinks }}"
                            data-bowling-format="{{ req.bowling_format }}"
                            data-time="{{ req.proposed_time }}"
                            data-notes="{{ req.notes }}"
                            onclick="openApproveModal(this)">
                            ✅ Review &amp; Approve
                        </button>
                        <button type="button" class="btn-action btn-danger"
                            data-req-id="{{ req.id }}"
                            data-pretty-date="{{ req.pretty_date }}"
                            data-club="{{ req.visiting_club }}"
                            onclick="openDeclineModal(this)">
                            ✕ Decline
                        </button>
                    </div>
                </div>

                <div class="pending-req-grid">
                    {% if req.contact_name %}<div><strong>Contact:</strong> {{ req.contact_name }}</div>{% endif %}
                    {% if req.contact_email %}<div><strong>Email:</strong> {{ req.contact_email }}</div>{% endif %}
                    {% if req.contact_phone %}<div><strong>Phone:</strong> {{ req.contact_phone }}</div>{% endif %}
                    <div><strong>Competition:</strong> {{ req.format_rinks }}</div>
                    <div><strong>Proposed Time:</strong> {{ req.proposed_time or 'TBC' }}</div>
                    <div><strong>Venue:</strong> {{ req.preferred_venue }}</div>
                    {% if req.preferred_venue == 'Away' and req.display_address %}
                    <div style="grid-column: 1 / -1;">
                        <strong>Away Address:</strong> {{ req.display_address }}
                        <a href="{{ req.maps_url }}" target="_blank" rel="noopener noreferrer" class="maps-link" style="margin-left:6px;">📍 Google Maps</a>
                    </div>
                    {% endif %}
                </div>
                {% if req.notes %}
                <div style="font-size:0.82rem; color:#334155; background:#fefce8; padding:8px 10px; border-radius:6px; border:1px solid #fef08a;">
                    <strong>Notes &amp; Contact Details:</strong> {{ req.notes }}
                </div>
                {% endif %}
            </div>
            {% endfor %}
        </div>
        {% endif %}

        <div class="card">
            <div class="card-header" style="align-items:flex-start; margin-bottom:12px;">
                <div>
                    <h1 class="card-title" style="font-size: 1.3rem;">{{ active_season_year }} Fixture Dates</h1>
                    <p style="margin: 4px 0 0; font-size: 0.9rem; color: var(--muted);">
                        Click any Available date below to propose a fixture ({{ season_range_label }}).
                    </p>
                </div>
                <button type="button" class="btn-action btn-primary" onclick="openAddDateModal()">
                    + Add Another Date
                </button>
            </div>

            <!-- LAYOUT A: SCHEDULE LIST VIEW -->
            {% if cal_layout == 'list' %}
                {% if cal_data.filtered_total == 0 %}
                    <div class="empty-state">
                        <div style="font-weight:700; color:var(--text);">No {{ active_season_year }} dates found</div>
                        <div style="font-size:0.86rem; margin-top:6px;">
                            <a href="/?view=calendar" style="color:var(--primary); font-weight:700;">Show {{ active_season_year }} dates</a>
                        </div>
                    </div>
                {% else %}
                    {% for mgroup in cal_data.months_grouped %}
                        {% if mgroup.slots %}
                        <div class="month-section-header">
                            <span>{{ mgroup.month_name }}</span>
                        </div>

                        {% for s in mgroup.slots %}
                        <div class="slot-card {% if s.state == 'Available' %}is-available clickable-slot{% elif s.state == 'Pending Request' %}is-pending{% elif s.state == 'Confirmed' %}is-confirmed{% elif s.state == 'Club Event' %}is-club-event{% else %}is-blocked{% endif %}"
                             {% if s.state == 'Available' %}
                             data-slot-date="{{ s.slot_date }}"
                             data-pretty-date="{{ s.pretty_date }}"
                             data-venue-pref="{{ s.venue_preference }}"
                             onclick="openRequestModalFromCard(event, this)"
                             title="Click to propose a fixture on {{ s.pretty_date }}"
                             {% endif %}>
                            <div class="slot-main">
                                <div class="slot-date-col">
                                    <div class="slot-day-box {% if s.is_target_day %}target-day{% endif %}">
                                        <span class="slot-day-dow">{{ s.day_of_week }}</span>
                                        <span class="slot-day-num">{{ s.day_num }}</span>
                                    </div>
                                    <div class="slot-info">
                                        <div class="slot-headline">
                                            {% if s.state == 'Available' %}
                                                <span>{{ s.pretty_date }}</span>
                                                {% if s.venue_preference and s.venue_preference != 'Either' %}
                                                    <span class="badge {% if 'Home' in s.venue_preference %}badge-home{% else %}badge-away{% endif %}">{{ s.venue_preference }}</span>
                                                {% endif %}
                                            {% elif s.state == 'Pending Request' %}
                                                <span>{% if s.req_club %}{{ s.req_club }}{% elif s.opponent %}{{ s.opponent }}{% else %}Fixture Request{% endif %}</span>
                                            {% elif s.state == 'Confirmed' %}
                                                <span>{{ s.opponent or 'TBC' }}</span>
                                                {% if s.venue == 'Home' %}
                                                    <span class="badge badge-home">Home</span>
                                                {% elif s.venue == 'Away' %}
                                                    <span class="badge badge-away">Away</span>
                                                {% endif %}
                                            {% elif s.state == 'Club Event' %}
                                                <span>{{ s.event_title or 'Club Event' }}</span>
                                            {% else %}
                                                <span>{{ s.event_title or 'Blocked' }}</span>
                                            {% endif %}
                                        </div>

                                        {% if s.state != 'Available' or s.public_notes %}
                                        <div class="slot-meta">
                                            {% if s.state == 'Available' %}
                                                <span>{{ s.public_notes }}</span>
                                            {% elif s.state == 'Pending Request' %}
                                                {% set pend_time = s.req_time or s.start_time %}
                                                <span><strong>{{ s.pretty_date }}</strong>{% if pend_time %} &bull; <strong>{{ pend_time }}</strong>{% endif %}</span>
                                                {% if is_secretary and (s.req_contact or s.req_venue or s.req_format or s.req_bowling_format) %}
                                                    <span>&bull; {% if s.req_contact %}{{ s.req_contact }} {% endif %}({{ s.req_venue or 'Home' }}{% if s.req_format %} &bull; {{ s.req_format }}{% endif %}{% if s.req_bowling_format %} &bull; {{ s.req_bowling_format }}{% endif %})</span>
                                                {% endif %}
                                                {% if s.public_notes %}<span>&bull; {{ s.public_notes }}</span>{% endif %}
                                            {% elif s.state == 'Confirmed' %}
                                                <span><strong>{{ s.pretty_date }}</strong></span>
                                                {% if s.start_time %}<span>&bull; {{ s.start_time }}</span>{% endif %}
                                                {% if s.bowling_format %}<span>&bull; 🎳 {{ s.bowling_format }}</span>{% endif %}
                                                {% if s.public_notes %}<span>&bull; {{ s.public_notes }}</span>{% endif %}
                                            {% else %}
                                                <span><strong>{{ s.pretty_date }}</strong></span>
                                                {% if s.start_time %}<span>&bull; {{ s.start_time }}</span>{% endif %}
                                                {% if s.public_notes %}<span>&bull; {{ s.public_notes }}</span>{% endif %}
                                            {% endif %}
                                        </div>
                                        {% endif %}

                                        {% if is_secretary and s.internal_notes %}
                                        <div class="slot-internal-note">
                                            <strong>Secretary Note:</strong> {{ s.internal_notes }}
                                        </div>
                                        {% endif %}
                                    </div>
                                </div>

                                <div class="slot-right-col">
                                    {% if s.state == 'Available' %}
                                        <span class="state-badge state-available">Available</span>
                                    {% elif s.state == 'Pending Request' %}
                                        <span class="state-badge state-pending">Pending Request</span>
                                    {% elif s.state == 'Confirmed' %}
                                        <span class="state-badge state-confirmed">Confirmed</span>
                                    {% elif s.state == 'Club Event' %}
                                        <span class="state-badge state-club-event">Club Event</span>
                                    {% else %}
                                        <span class="state-badge state-blocked">Blocked</span>
                                    {% endif %}

                                    {% if (s.state == 'Confirmed' and s.is_played) or (s.state == 'Pending Request' and is_secretary and s.req_id) or is_secretary %}
                                    <div class="slot-actions">
                                        {% if s.state == 'Confirmed' and s.is_played %}
                                            <span class="outcome-badge {{ s.match_result_class }}">
                                                {{ s.match_result }} &bull; {{ s.hp_disp }}-{{ s.ap_disp }}
                                            </span>
                                        {% elif s.state == 'Pending Request' and is_secretary and s.req_id %}
                                            <button type="button" class="btn-action btn-amber"
                                                data-req-id="{{ s.req_id }}"
                                                data-slot-date="{{ s.slot_date }}"
                                                data-pretty-date="{{ s.pretty_date }}"
                                                data-club="{{ s.req_club }}"
                                                data-contact="{{ s.req_contact }}"
                                                data-email="{{ s.req_email }}"
                                                data-phone="{{ s.req_phone }}"
                                                data-venue="{{ s.req_venue }}"
                                                data-address="{{ s.display_address }}"
                                                data-format="{{ s.req_format }}"
                                                data-bowling-format="{{ s.req_bowling_format }}"
                                                data-time="{{ s.req_time }}"
                                                data-notes="{{ s.req_notes }}"
                                                onclick="openApproveModal(this)">
                                                Review Request
                                            </button>
                                        {% endif %}

                                        {% if is_secretary %}
                                            <button type="button" class="btn-action btn-secondary"
                                                data-slot-date="{{ s.slot_date }}"
                                                data-pretty-date="{{ s.pretty_date }}"
                                                data-is-target="{{ s.is_target_day }}"
                                                data-state="{{ s.state }}"
                                                data-venue-pref="{{ s.venue_preference }}"
                                                data-opponent="{{ s.opponent }}"
                                                data-venue="{{ s.venue }}"
                                                data-address="{{ s.display_address or s.venue_address }}"
                                                data-match-type="{{ s.match_type }}"
                                                data-bowling-format="{{ s.bowling_format }}"
                                                data-time="{{ s.start_time }}"
                                                data-event-title="{{ s.event_title }}"
                                                data-public-notes="{{ s.public_notes }}"
                                                data-internal-notes="{{ s.internal_notes }}"
                                                onclick="openEditSlotModal(this)">
                                                Edit
                                            </button>
                                        {% endif %}
                                    </div>
                                    {% endif %}
                                </div>
                            </div>
                        </div>
                        {% endfor %}
                        {% endif %}
                    {% endfor %}
                {% endif %}

            <!-- LAYOUT B: MONTHLY CALENDAR GRID VIEW -->
            {% else %}
                {% for mg in cal_data.month_grids %}
                <div class="month-section-header">
                    <span>{{ mg.month_name }}</span>
                    <span style="font-size:0.75rem;">Click Available dates to request{% if is_secretary %} (or any date to edit){% endif %}</span>
                </div>
                <div class="cal-grid-wrap">
                    <div class="cal-grid">
                        <div class="cal-grid-head">Mon</div>
                        <div class="cal-grid-head target-col">★ Tue</div>
                        <div class="cal-grid-head">Wed</div>
                        <div class="cal-grid-head target-col">★ Thu</div>
                        <div class="cal-grid-head">Fri</div>
                        <div class="cal-grid-head">Sat</div>
                        <div class="cal-grid-head target-col">★ Sun</div>

                        {% for week in mg.weeks %}
                            {% for cell in week %}
                                {% set s = cell.slot %}
                                {% if not cell.in_season or not cell.in_month %}
                                    <div class="cal-cell out-season">
                                        <div class="cal-cell-top"><span class="cal-cell-num">{{ cell.day_num }}</span></div>
                                    </div>
                                {% else %}
                                    {% set st_cls = 'state-available' if s.state == 'Available' else ('state-pending' if s.state == 'Pending Request' else ('state-confirmed' if s.state == 'Confirmed' else ('state-club-event' if s.state == 'Club Event' else 'state-blocked'))) %}
                                    {% set can_click = is_secretary or (s.state == 'Available') %}
                                    <div class="cal-cell {{ st_cls }} {% if cell.dimmed %}dimmed{% endif %} {% if can_click %}clickable{% endif %}"
                                        {% if is_secretary %}
                                            data-slot-date="{{ s.slot_date }}"
                                            data-pretty-date="{{ s.pretty_date }}"
                                            data-is-target="{{ s.is_target_day }}"
                                            data-state="{{ s.state }}"
                                            data-venue-pref="{{ s.venue_preference }}"
                                            data-opponent="{{ s.opponent }}"
                                            data-venue="{{ s.venue }}"
                                            data-address="{{ s.display_address or s.venue_address }}"
                                            data-match-type="{{ s.match_type }}"
                                            data-bowling-format="{{ s.bowling_format }}"
                                            data-time="{{ s.start_time }}"
                                            data-event-title="{{ s.event_title }}"
                                            data-public-notes="{{ s.public_notes }}"
                                            data-internal-notes="{{ s.internal_notes }}"
                                            onclick="openEditSlotModal(this)"
                                        {% elif s.state == 'Available' %}
                                            data-slot-date="{{ s.slot_date }}"
                                            data-pretty-date="{{ s.pretty_date }}"
                                            data-venue-pref="{{ s.venue_preference }}"
                                            onclick="openRequestModal(this)"
                                        {% endif %}>
                                        <div class="cal-cell-top">
                                            <span class="cal-cell-num">{{ cell.day_num }}</span>
                                            {% if s.is_target_day %}
                                                <span style="font-size:0.65rem; font-weight:800; color:var(--primary);">★</span>
                                            {% endif %}
                                        </div>
                                        <div class="cal-cell-body">
                                            {% if s.state == 'Available' %}
                                                <span style="color:var(--slot-avail-text);">Available</span>
                                                {% if s.venue_preference and s.venue_preference != 'Either' %}
                                                    <div class="cal-cell-sub">{{ s.venue_preference }}</div>
                                                {% endif %}
                                            {% elif s.state == 'Pending Request' %}
                                                {% set pend_club = s.req_club or s.opponent %}
                                                {% set pend_time = s.req_time or s.start_time %}
                                                <span style="color:var(--slot-pend-text);">{% if pend_club %}{{ pend_club }}{% else %}Pending{% endif %}</span>
                                                <div class="cal-cell-sub">{{ s.short_date }}{% if pend_time %} &bull; {{ pend_time }}{% endif %}</div>
                                            {% elif s.state == 'Confirmed' %}
                                                <span style="color:var(--slot-conf-text);">{{ s.opponent }}</span>
                                                <div class="cal-cell-sub" style="color:var(--slot-conf-text);">{{ s.venue }} {{ s.start_time }}</div>
                                            {% elif s.state == 'Club Event' %}
                                                <span style="color:var(--slot-club-text); font-weight:700;">{{ s.event_title or 'Club Event' }}</span>
                                            {% else %}
                                                <span style="color:var(--slot-block-text); font-weight:700;">{{ s.event_title or 'Blocked' }}</span>
                                            {% endif %}
                                        </div>
                                    </div>
                                {% endif %}
                            {% endfor %}
                        {% endfor %}
                    </div>
                </div>
                {% endfor %}
            {% endif %}
        </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 1: FIXTURES & RESULTS (MERGED)        -->
    <!-- ========================================== -->
    {% if active_view == 'fixtures' %}
    <div class="card">
        <div class="card-header" style="align-items:flex-start;">
            <div>
                <h2 class="card-title">Fixtures &amp; Results</h2>
                <p style="margin:4px 0 0; font-size:0.86rem; color:var(--muted);">
                    Season schedule and match results. Click any fixture to open full details, directions, and head-to-head history.
                </p>
            </div>
            {% if is_secretary %}
            <div style="display:flex; gap:8px; flex-wrap:wrap;">
                <button type="button" class="upload-toggle-btn" style="background:var(--primary);" onclick="toggleTeamAddressesBox()">
                    📋 Team Details
                </button>
                <button type="button" class="upload-toggle-btn" onclick="toggleUploadBox()">
                    + Add / Upload Fixtures
                </button>
                <button type="button" class="upload-toggle-btn" style="background:#475569;" onclick="toggleOldResultsBox()">
                    📥 Load Old Results
                </button>
            </div>
            {% endif %}
        </div>

        {% if is_secretary or open_import_old %}
        <div id="oldResultsBox" class="upload-section {% if open_import_old %}active{% endif %}">
            <h3 style="margin-top:0; font-size:1rem; color:#0369a1; display:flex; align-items:center; gap:6px;">
                <span>📥</span> Load Old / Past Season Results
            </h3>
            <p style="font-size:0.84rem; color:var(--muted); margin:0 0 12px;">
                Loaded old results appear in the head-to-head history box on every Match Details page without changing current-season Score Tracker stats.
            </p>
            <div class="import-mode-tabs">
                <button type="button" id="tabOldBulk" class="import-mode-btn active" onclick="switchOldResultsTab('bulk')">Upload CSV / Paste List</button>
                <button type="button" id="tabOldSingle" class="import-mode-btn" onclick="switchOldResultsTab('single')">Add One Past Result</button>
            </div>

            <form id="oldBulkForm" method="POST" action="/results/import_historical" enctype="multipart/form-data">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="import_mode" value="bulk">
                <input type="hidden" name="next_url" value="/?view=fixtures">

                <div class="sample-format-box">
                    <strong>Format:</strong> Date, Opponent, Venue (Home/Away), Competition (NCL/Friendly/Club), Northwick Shots, Opponent Shots, [NW Pts, Opp Pts], [Notes]<br>
                    <em>Examples:</em><br>
                    2026-06-14, Broadway, Away, NCL, 74, 68, 8, 2<br>
                    12/07/2025, Overbury, Home, Friendly, 62-71<br>
                    2025-05-22, Chipping Campden, Home, NCL, 80, 64, 10, 0, Great evening
                </div>

                <label for="hist_file_res">Select Results File (.csv, .txt)</label>
                <input type="file" id="hist_file_res" name="historical_file" accept=".csv,.txt" style="margin-bottom:10px;">

                <label for="hist_text_res">Or Paste Past Result Lines</label>
                <textarea id="hist_text_res" name="historical_text" rows="5" placeholder="2026-06-14, Broadway, Away, NCL, 74, 68, 8, 2&#10;12/07/2025, Overbury, Home, Friendly, 62-71"></textarea>

                {% if not is_secretary %}
                <div class="pin-wrapper" style="margin-top:0; margin-bottom:12px;">
                    <label for="hist_res_bulk_pin">Club PIN / Secretary Passcode</label>
                    <input type="password" id="hist_res_bulk_pin" name="pin" placeholder="Enter PIN to import" required style="margin-bottom:0;">
                </div>
                {% endif %}

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">📥 Import Old Results</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleOldResultsBox()">Cancel</button>
                </div>
            </form>

            <form id="oldSingleForm" method="POST" action="/results/import_historical" style="display:none;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="import_mode" value="single">
                <input type="hidden" name="next_url" value="/?view=fixtures">

                <div class="form-grid-2">
                    <div>
                        <label for="res_hist_date">Match Date</label>
                        <input type="date" id="res_hist_date" name="match_date" required>
                    </div>
                    <div>
                        <label for="res_hist_opp">Opposing Club</label>
                        <input type="text" id="res_hist_opp" name="opponent" list="knownClubsList" placeholder="e.g. Broadway" required maxlength="120">
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="res_hist_venue">Venue</label>
                        <select id="res_hist_venue" name="venue">
                            <option value="Home">Home</option>
                            <option value="Away">Away</option>
                        </select>
                    </div>
                    <div>
                        <label for="res_hist_type">Competition</label>
                        <select id="res_hist_type" name="match_type">
                            <option value="NCL">NCL</option>
                            <option value="Friendly">Friendly</option>
                            <option value="Club Event">Club Event</option>
                        </select>
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="res_hist_nws">Northwick Shots</label>
                        <input type="number" id="res_hist_nws" name="northwick_shots" min="0" max="500" placeholder="e.g. 74">
                    </div>
                    <div>
                        <label for="res_hist_ops">Opponent Shots</label>
                        <input type="number" id="res_hist_ops" name="opponent_shots" min="0" max="500" placeholder="e.g. 68">
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="res_hist_nwp">Northwick Points (optional)</label>
                        <input type="number" step="0.5" id="res_hist_nwp" name="northwick_points" min="0" max="100" placeholder="e.g. 8">
                    </div>
                    <div>
                        <label for="res_hist_opp_p">Opponent Points (optional)</label>
                        <input type="number" step="0.5" id="res_hist_opp_p" name="opponent_points" min="0" max="100" placeholder="e.g. 2">
                    </div>
                </div>
                <div>
                    <label for="res_hist_notes">Notes (optional)</label>
                    <input type="text" id="res_hist_notes" name="notes" maxlength="300" placeholder="Optional match note">
                </div>

                {% if not is_secretary %}
                <div class="pin-wrapper" style="margin-top:0; margin-bottom:12px;">
                    <label for="hist_res_single_pin">Club PIN / Secretary Passcode</label>
                    <input type="password" id="hist_res_single_pin" name="pin" placeholder="Enter PIN to save" required style="margin-bottom:0;">
                </div>
                {% endif %}

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">Save Past Result</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleOldResultsBox()">Cancel</button>
                </div>
            </form>

            {% if historical_results %}
            <div style="margin-top:14px; padding-top:10px; border-top:1px dashed var(--border); display:flex; justify-content:flex-end;">
                <form method="POST" action="/results/historical/clear" style="display:flex; align-items:center; gap:6px;">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <input type="hidden" name="next_url" value="/?view=fixtures">
                    {% if not is_secretary %}
                        <input type="password" name="pin" class="delete-pin-input" placeholder="PIN to clear all" required>
                    {% endif %}
                    <button type="submit" class="btn-delete-confirm">Clear All Old Results</button>
                </form>
            </div>
            {% endif %}
        </div>
        {% endif %}

        {% if is_secretary %}
        <div id="teamAddressesBox" class="upload-section {% if open_addresses %}active{% endif %}">
            <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap; margin-bottom:4px;">
                <h3 id="teamDetailsFormTitle" style="margin:0; font-size:1rem; color:var(--primary); display:flex; align-items:center; gap:6px;">
                    <span>📋</span> Team Details (Secretary Only)
                </h3>
                <button type="button" id="teamDetailsResetBtn" class="btn-action btn-neutral" style="display:none;" onclick="resetTeamDetailsForm()">
                    + Add New Team
                </button>
            </div>
            <p style="font-size:0.84rem; color:var(--muted); margin:0 0 12px;">
                Store each team's ground address (auto-linked to Google Maps on away games), Fixtures Secretary contact details, and notes. Only visible in Secretary Mode.
            </p>

            <div class="import-mode-tabs">
                <button type="button" id="tabAddrSingle" class="import-mode-btn active" onclick="switchAddressTab('single')">Add / Edit Team Details</button>
                <button type="button" id="tabAddrBulk" class="import-mode-btn" onclick="switchAddressTab('bulk')">Upload / Paste Multiple</button>
            </div>

            <form id="addrSingleForm" method="POST" action="/secretaries/save">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/?view=fixtures&team_details=1">
                <input type="hidden" name="secretary_id" id="teamDetailsEditId" value="">

                <div class="form-grid-2">
                    <div>
                        <label for="teamAddrClub">Team / Club Name *</label>
                        <input type="text" id="teamAddrClub" name="club_name" list="knownClubsList" placeholder="e.g. Broadway" required maxlength="120">
                    </div>
                    <div>
                        <label for="teamAddrValue">Ground Address</label>
                        <input type="text" id="teamAddrValue" name="address" placeholder="Street, Village/Town, Postcode" maxlength="300">
                    </div>
                </div>

                <div class="form-grid-2">
                    <div>
                        <label for="teamSecName">Fixtures Secretary Name</label>
                        <input type="text" id="teamSecName" name="contact_name" placeholder="Full name" maxlength="120">
                    </div>
                    <div>
                        <label for="teamSecEmail">Secretary Email</label>
                        <input type="email" id="teamSecEmail" name="contact_email" placeholder="secretary@club.uk" maxlength="160">
                    </div>
                </div>

                <div class="form-grid-2">
                    <div>
                        <label for="teamSecPhone">Secretary Phone</label>
                        <input type="tel" id="teamSecPhone" name="contact_phone" placeholder="Phone / mobile number" maxlength="40">
                    </div>
                    <div>
                        <label for="teamSecNotes">Notes</label>
                        <input type="text" id="teamSecNotes" name="notes" placeholder="Preferred match days, parking, assistant contact..." maxlength="400">
                    </div>
                </div>

                <div style="display:flex; gap:10px; align-items:center; margin-bottom:16px;">
                    <button type="submit" id="teamDetailsSubmitBtn" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">💾 Save Team Details</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleTeamAddressesBox()">Close</button>
                </div>
            </form>

            <form id="addrBulkForm" method="POST" action="/clubs/address/import" enctype="multipart/form-data" style="display:none; margin-bottom:16px;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/?view=fixtures&team_details=1">

                <div class="sample-format-box">
                    <strong>Format (Addresses Only):</strong> Team Name, Full Ground Address<br>
                    <strong>Format (Full Details):</strong> Team Name | Ground Address | Secretary Name | Email | Phone | Notes<br>
                    <em>Example:</em><br>
                    Broadway | Club Lane, Broadway, WR12 7AA | Jane Smith | jane@broadwaybc.uk | 07700 900123 | Parking behind clubhouse
                </div>

                <label for="addrFileInput">Select CSV / TXT File</label>
                <input type="file" id="addrFileInput" name="addresses_file" accept=".csv,.txt" style="margin-bottom:10px;">

                <label for="addrTextInput">Or Paste Team Detail Lines</label>
                <textarea id="addrTextInput" name="addresses_text" rows="4" placeholder="Broadway | Club Lane, Broadway, WR12 7AA | Jane Smith | jane@broadwaybc.uk | 07700 900123 | Notes"></textarea>

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">📥 Import Team Details</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleTeamAddressesBox()">Close</button>
                </div>
            </form>

            {% if club_secretaries %}
            <div style="border-top:1px dashed var(--border); padding-top:12px;">
                <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap; margin-bottom:10px;">
                    <div style="font-size:0.82rem; font-weight:800; text-transform:uppercase; color:var(--muted);">
                        Team Details ({{ club_secretaries|length }})
                    </div>
                    <input type="search" id="teamDetailsSearchInput" placeholder="Filter teams, secretaries, or notes..." oninput="filterTeamDetailsTable(this.value)" style="width:230px; margin-bottom:0; padding:6px 10px; font-size:0.82rem;">
                </div>
                <div class="sec-table-wrap">
                    <table class="sec-table" id="teamDetailsTable">
                        <thead>
                            <tr>
                                <th>Team / Club</th>
                                <th>Ground Address</th>
                                <th>Fixtures Secretary</th>
                                <th>Notes</th>
                                <th style="text-align:right;">Actions</th>
                            </tr>
                        </thead>
                        <tbody>
                            {% for s in club_secretaries %}
                            <tr class="team-details-row" style="cursor:pointer;" onclick="editTeamDetailsFromRow(event, this)" data-search="{{ (s.club_name ~ ' ' ~ s.contact_name ~ ' ' ~ s.contact_email ~ ' ' ~ s.contact_phone ~ ' ' ~ s.address ~ ' ' ~ s.notes)|lower }}">
                                <td><strong>{{ s.club_name }}</strong></td>
                                <td style="font-size:0.8rem; max-width:210px;">
                                    {% if s.address %}
                                        <div>{{ s.address }}</div>
                                        <a href="{{ s.maps_url }}" target="_blank" rel="noopener noreferrer" class="maps-link" style="margin-top:4px;">📍 Google Maps</a>
                                    {% else %}
                                        <span style="color:#94a3b8;">&mdash;</span>
                                    {% endif %}
                                </td>
                                <td style="font-size:0.8rem;">
                                    {% if s.contact_name or s.contact_email or s.contact_phone %}
                                        {% if s.contact_name %}<div style="font-weight:700; color:var(--text);">{{ s.contact_name }}</div>{% endif %}
                                        {% if s.contact_email %}<div><a href="mailto:{{ s.contact_email }}" class="sec-contact-link">{{ s.contact_email }}</a></div>{% endif %}
                                        {% if s.contact_phone %}<div><a href="tel:{{ s.contact_phone }}" class="sec-contact-link">{{ s.contact_phone }}</a></div>{% endif %}
                                    {% else %}
                                        <span style="color:#94a3b8; font-style:italic;">Not set</span>
                                    {% endif %}
                                </td>
                                <td style="font-size:0.8rem; color:var(--muted); max-width:190px;">{{ s.notes or '—' }}</td>
                                <td style="text-align:right; white-space:nowrap;">
                                    <button type="button" class="btn-action btn-primary"
                                        data-club="{{ s.club_name }}"
                                        data-name="{{ s.contact_name }}"
                                        data-email="{{ s.contact_email }}"
                                        onclick="openDraftEmailModal(this)"
                                        title="Draft fixture invitation email">
                                        ✉️ Draft Email
                                    </button>
                                    <button type="button" class="btn-action btn-view-scorecard js-edit-sec-btn"
                                        data-id="{{ s.id }}"
                                        data-club="{{ s.club_name }}"
                                        data-name="{{ s.contact_name }}"
                                        data-email="{{ s.contact_email }}"
                                        data-phone="{{ s.contact_phone }}"
                                        data-address="{{ s.address }}"
                                        data-notes="{{ s.notes }}"
                                        data-next="/?view=fixtures&team_details=1"
                                        onclick="editTeamDetails(this)">
                                        ✏️ Edit
                                    </button>
                                    <button type="button" class="btn-delete-toggle" onclick="toggleDelete('td-{{ s.id }}')" title="Remove team">🗑️</button>
                                    <form id="delete-form-td-{{ s.id }}" class="delete-form" method="POST" action="/secretaries/delete/{{ s.id }}" style="justify-content:flex-end;">
                                        <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                                        <input type="hidden" name="next_url" value="/?view=fixtures&team_details=1">
                                        <button type="submit" class="btn-delete-confirm">Confirm Remove</button>
                                        <button type="button" class="btn-delete-toggle" onclick="toggleDelete('td-{{ s.id }}')" style="color:#64748b;">Cancel</button>
                                    </form>
                                </td>
                            </tr>
                            {% endfor %}
                        </tbody>
                    </table>
                </div>
            </div>
            {% endif %}
        </div>
        {% endif %}

        {% if is_secretary %}
        <div id="uploadBox" class="upload-section">
            <h3 style="margin-top: 0; font-size: 1rem; color: #0369a1; display: flex; align-items: center; gap: 6px;">
                <span>📅</span> Add Fixture, Club Event, or Bulk Upload
            </h3>

            <div class="import-mode-tabs">
                <button type="button" id="tabFixSingle" class="import-mode-btn active" onclick="switchUploadTab('single')">Add Fixture / Club Event</button>
                <button type="button" id="tabFixBulk" class="import-mode-btn" onclick="switchUploadTab('bulk')">Bulk Upload CSV / Paste</button>
            </div>

            <form id="fixSingleForm" method="POST" action="/fixtures/add">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <div class="form-grid-2">
                    <div>
                        <label for="fixSingleDate">Date *</label>
                        <input type="date" id="fixSingleDate" name="fixture_date" required>
                    </div>
                    <div>
                        <label for="fixSingleType">Type *</label>
                        <select id="fixSingleType" name="match_type" onchange="toggleFixtureSingleType()">
                            <option value="NCL">🏆 NCL League</option>
                            <option value="Friendly">🤝 Friendly</option>
                            <option value="Club Event">🏅 Club Event</option>
                        </select>
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="fixSingleOppSelect" id="fixSingleOppLabel">Opposing Club Name *</label>
                        <select id="fixSingleOppSelect" name="opponent" required onchange="handleFixSingleClubSelect()">
                            <option value="" disabled selected>-- Select Opposing Club --</option>
                            {% for t in known_clubs %}
                            <option value="{{ t }}">{{ t }}</option>
                            {% endfor %}
                            <option value="__other__">Other (Enter club name)...</option>
                        </select>
                        <input type="text" id="fixSingleOppCustom" name="opponent_custom" placeholder="Enter opposing club name" maxlength="120" style="display:none; margin-top:-4px;" oninput="autoFillFixSingleAddress(this.value)" onchange="autoFillFixSingleAddress(this.value)">
                    </div>
                    <div>
                        <label for="fixSingleVenue">Venue</label>
                        <select id="fixSingleVenue" name="venue" onchange="toggleAwayAddressField('fixSingleVenue', 'fixSingleAddrWrap')">
                            <option value="Home">🏠 Home (Northwick)</option>
                            <option value="Away">🚌 Away</option>
                        </select>
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="fixSingleTime">Start Time (Optional)</label>
                        <input type="time" id="fixSingleTime" name="start_time">
                    </div>
                    <div id="fixSingleBowlingFormatWrap">
                        <label for="fixSingleBowlingFormat">Bowling Format</label>
                        <select id="fixSingleBowlingFormat" name="bowling_format">
                            {% for bf in bowling_formats %}
                            <option value="{{ bf }}" {% if bf == default_bowling_format %}selected{% endif %}>{{ bf }}</option>
                            {% endfor %}
                        </select>
                    </div>
                </div>
                <div id="fixSingleAddrWrap" style="display:none;">
                    <label for="fixSingleAddr">Away Ground Address (Optional)</label>
                    <input type="text" id="fixSingleAddr" name="venue_address" placeholder="Club address or postcode" maxlength="300" oninput="this.dataset.autofilled='0'">
                </div>

                <label for="fixSingleNotes">Notes</label>
                <input type="text" id="fixSingleNotes" name="notes" value="{{ default_fixture_notes }}" maxlength="500">

                <div style="display: flex; gap: 10px; align-items: center;">
                    <button type="submit" class="btn-submit" style="padding: 10px 16px; font-size: 0.9rem;">💾 Add to Fixtures</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleUploadBox()">Cancel</button>
                </div>
            </form>

            <form id="fixBulkForm" method="POST" action="/upload_fixtures" enctype="multipart/form-data" style="display:none;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <p style="font-size: 0.82rem; color: var(--muted); margin: 0 0 6px;">
                    Upload a <strong>.CSV</strong> or <strong>.TXT</strong> file, or paste fixture lines below. Dates inside {{ season_range_label }} also sync onto the {{ active_season_year }} Calendar.
                </p>
                <div class="sample-format-box">
                    <strong>Format:</strong> Date, Opponent or Event Name, Venue (Home/Away), Type (NCL/Friendly/Club Event), Away Address (optional)<br>
                    <em>Example:</em><br>
                    {{ active_season_year }}-05-13, Overbury, Home, NCL<br>
                    {{ active_season_year }}-05-20, Broadway, Away, NCL, Club Lane, Village, Postcode<br>
                    {{ active_season_year }}-06-15, Club Finals Day, Home, Club Event
                </div>

                <label for="fixtures_file">Select Fixture File (.csv, .txt)</label>
                <input type="file" id="fixtures_file" name="fixtures_file" accept=".csv,.txt" style="margin-bottom: 10px;">

                <label for="fixtures_text">Or Paste Fixture Lines</label>
                <textarea id="fixtures_text" name="fixtures_text" rows="5" placeholder="{{ active_season_year }}-05-13, Overbury, Home, NCL&#10;{{ active_season_year }}-06-15, Club Finals Day, Home, Club Event"></textarea>

                <div style="display: flex; gap: 10px; align-items: center;">
                    <button type="submit" class="btn-submit" style="padding: 10px 16px; font-size: 0.9rem;">
                        📥 Import Fixtures
                    </button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleUploadBox()">Cancel</button>
                </div>
            </form>
        </div>
        {% endif %}

        {% if not fixtures %}
            <div class="empty-state">
                <div class="empty-icon">📅</div>
                <div style="font-weight: 600; font-size: 1rem; color: var(--text);">No fixtures recorded yet</div>
                <div style="font-size: 0.84rem; margin-top: 4px; margin-bottom: 16px;">
                    {% if is_secretary %}Confirm dates on the {{ active_season_year }} Season Calendar or add fixtures above.{% else %}Season fixtures will appear here once published by the Fixtures Secretary.{% endif %}
                </div>
                {% if can_access_calendar or is_secretary %}
                <div style="display:flex; justify-content:center; gap:10px; flex-wrap:wrap;">
                    {% if can_access_calendar %}
                    <a href="/?view=calendar" class="btn-action btn-primary">🗓️ Open {{ active_season_year }} Calendar</a>
                    {% endif %}
                    {% if is_secretary %}
                    <button type="button" class="upload-toggle-btn" onclick="toggleUploadBox()">📤 Upload Fixtures</button>
                    {% endif %}
                </div>
                {% endif %}
            </div>
        {% else %}
            {% for f in fixtures %}
            <div class="fixture-item clickable-fixture {% if f.is_played %}fixture-played{% else %}fixture-upcoming{% endif %}"
                 role="link"
                 tabindex="0"
                 title="Click to open fixture details"
                 onclick="openFixtureDetailFromCard(event, '/fixture/{{ f.fixture_id }}')"
                 onkeydown="if(event.key==='Enter'||event.key===' '){event.preventDefault();window.location.href='/fixture/{{ f.fixture_id }}';}">
                <div class="fixture-row">
                    <div class="fixture-left">
                        <div class="fixture-date">
                            <span>📅 {{ f.fixture_date }}</span>
                            <span>&bull;</span>
                            <span>
                                {% if f.venue == 'Home' %}
                                    🏠 At Home
                                {% elif f.match_type == 'Club Event' %}
                                    🚌 Away Venue
                                {% else %}
                                    🚌 Away (@ {{ f.opponent }})
                                {% endif %}
                            </span>
                            {% if f.start_time %}<span>&bull; 🕒 {{ f.start_time }}</span>{% endif %}
                            {% if f.match_type != 'Club Event' and f.bowling_format %}<span>&bull; 🎳 {{ f.bowling_format }}</span>{% endif %}
                        </div>
                        <div class="fixture-opp">
                            <a href="/fixture/{{ f.fixture_id }}" class="fixture-title-link">{{ f.opponent }}</a>
                            {% if f.match_type == 'NCL' %}
                                <span class="badge badge-ncl">🏆 NCL League</span>
                            {% elif f.match_type == 'Club Event' %}
                                <span class="badge badge-club">🏅 Club Event</span>
                            {% else %}
                                <span class="badge badge-friendly">🤝 Friendly</span>
                            {% endif %}
                            {% if f.match_type != 'Club Event' %}
                                {% if f.venue == 'Home' %}
                                    <span class="badge badge-home">Home</span>
                                {% else %}
                                    <span class="badge badge-away">Away</span>
                                {% endif %}
                            {% endif %}
                        </div>
                        {% if f.display_notes %}
                        <div style="margin-top:4px; font-size:0.82rem; color:#475569;">
                            📝 {{ f.display_notes }}
                        </div>
                        {% endif %}
                    </div>

                    {% if f.is_played %}
                    <div class="fixture-right">
                        <span class="outcome-badge {{ f.result_class }}">
                            {{ f.result }} &bull; {{ f.hp_disp }} - {{ f.ap_disp }}
                        </span>
                    </div>
                    {% endif %}
                </div>

                {% if f.is_played %}
                <div class="fixture-details-bar" style="flex-direction:column; align-items:flex-start; gap:6px;">
                    <div style="display:flex; align-items:center; justify-content:space-between; width:100%; flex-wrap:wrap; gap:8px;">
                        <span>
                            <strong>Score:</strong> Northwick <strong>{{ f.agg_home }} &ndash; {{ f.agg_away }}</strong> {{ f.opponent }}
                            {% set diff = f.agg_home - f.agg_away %}
                            <span style="font-weight: 700; color: {% if diff > 0 %}#166534{% elif diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                                ({% if diff > 0 %}+{% endif %}{{ diff }})
                            </span>
                            &nbsp;&bull;&nbsp;
                            Points: <strong>{{ f.hp_disp }} &ndash; {{ f.ap_disp }}</strong>
                        </span>
                    </div>
                    {% if f.rink1_home is not none %}
                    <div class="fixture-rinks-strip">
                        <span class="fixture-rink-pill {% if f.rink1_home > f.rink1_away %}r-win{% elif f.rink1_away > f.rink1_home %}r-loss{% endif %}">R1: {{ f.rink1_home }}&ndash;{{ f.rink1_away }}</span>
                        <span class="fixture-rink-pill {% if f.rink2_home > f.rink2_away %}r-win{% elif f.rink2_away > f.rink2_home %}r-loss{% endif %}">R2: {{ f.rink2_home }}&ndash;{{ f.rink2_away }}</span>
                        <span class="fixture-rink-pill {% if f.rink3_home > f.rink3_away %}r-win{% elif f.rink3_away > f.rink3_home %}r-loss{% endif %}">R3: {{ f.rink3_home }}&ndash;{{ f.rink3_away }}</span>
                        <span class="fixture-rink-pill {% if f.rink4_home > f.rink4_away %}r-win{% elif f.rink4_away > f.rink4_home %}r-loss{% endif %}">R4: {{ f.rink4_home }}&ndash;{{ f.rink4_away }}</span>
                    </div>
                    {% endif %}
                </div>
                {% endif %}
            </div>
            {% endfor %}
        {% endif %}
    </div>

    {% if unlinked_matches %}
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">Additional Recorded Results ({{ unlinked_matches|length }})</h2>
        </div>
        {% for m in unlinked_matches %}
        {% set h_pts = m.home_points %}
        {% set a_pts = m.away_points %}
        {% set m_venue = m.venue if m.venue else 'Home' %}
        {% set m_type = m.match_type if m.match_type else 'NCL' %}
        {% set agg_home = m.rink1_home + m.rink2_home + m.rink3_home + m.rink4_home %}
        {% set agg_away = m.rink1_away + m.rink2_away + m.rink3_away + m.rink4_away %}
        {% set agg_diff = agg_home - agg_away %}
        <div class="match-item">
            <div class="match-top">
                <div>
                    <div class="opponent-name">
                        <span>Northwick BC vs {{ m.opponent }}</span>
                        {% if m_type == 'NCL' %}
                            <span class="badge badge-ncl">🏆 NCL League</span>
                        {% else %}
                            <span class="badge badge-friendly">🤝 Friendly</span>
                        {% endif %}
                        {% if m_venue == 'Home' %}
                            <span class="badge badge-home">🏠 Home</span>
                        {% else %}
                            <span class="badge badge-away">🚌 Away</span>
                        {% endif %}
                    </div>
                    <div class="match-meta">
                        <span>📅 Date: <strong>{{ m.match_date }}</strong></span>
                        <span>&bull;</span>
                        <span>Venue: <strong>{% if m_venue == 'Home' %}At Home{% else %}Away (@ {{ m.opponent }}){% endif %}</strong></span>
                    </div>
                </div>
                <div>
                    {% if h_pts > a_pts %}
                        <span class="outcome-badge outcome-win">WON &bull; {{ h_pts|int if h_pts % 1 == 0 else h_pts }} - {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</span>
                    {% elif a_pts > h_pts %}
                        <span class="outcome-badge outcome-loss">LOST &bull; {{ h_pts|int if h_pts % 1 == 0 else h_pts }} - {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</span>
                    {% else %}
                        <span class="outcome-badge outcome-draw">DRAW &bull; {{ h_pts|int if h_pts % 1 == 0 else h_pts }} - {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</span>
                    {% endif %}
                </div>
            </div>

            <div class="aggregate-row">
                <span class="agg-label">Aggregate Shots (All 4 Rinks):</span>
                <span class="agg-score">
                    Northwick <strong>{{ agg_home }}</strong> &ndash; <strong>{{ agg_away }}</strong> {{ m.opponent }}
                    <span style="font-weight: 600; color: {% if agg_diff > 0 %}#166534{% elif agg_diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                        ({% if agg_diff > 0 %}+{% endif %}{{ agg_diff }})
                    </span>
                </span>
            </div>

            <div class="rinks-grid">
                <div class="rink-card {% if m.rink1_home > m.rink1_away %}rink-win{% elif m.rink1_away > m.rink1_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 1</div>
                    <div class="rink-score">{{ m.rink1_home }} &ndash; {{ m.rink1_away }}</div>
                </div>
                <div class="rink-card {% if m.rink2_home > m.rink2_away %}rink-win{% elif m.rink2_away > m.rink2_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 2</div>
                    <div class="rink-score">{{ m.rink2_home }} &ndash; {{ m.rink2_away }}</div>
                </div>
                <div class="rink-card {% if m.rink3_home > m.rink3_away %}rink-win{% elif m.rink3_away > m.rink3_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 3</div>
                    <div class="rink-score">{{ m.rink3_home }} &ndash; {{ m.rink3_away }}</div>
                </div>
                <div class="rink-card {% if m.rink4_home > m.rink4_away %}rink-win{% elif m.rink4_away > m.rink4_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 4</div>
                    <div class="rink-score">{{ m.rink4_home }} &ndash; {{ m.rink4_away }}</div>
                </div>
            </div>

            {% if is_secretary %}
            <div class="match-actions">
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete('{{ m.id }}')">
                    🗑️ Delete Match...
                </button>
            </div>
            <form id="delete-form-{{ m.id }}" class="delete-form" method="POST" action="/delete/{{ m.id }}">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <button type="submit" class="btn-delete-confirm">Confirm Delete</button>
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete('{{ m.id }}')" style="color: #64748b;">Cancel</button>
            </form>
            {% endif %}
        </div>
        {% endfor %}
    </div>
    {% endif %}

    {% if historical_results %}
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">Loaded Past Results ({{ historical_results|length }})</h2>
        </div>
        {% for h in historical_results %}
        <div class="h2h-row">
            <div>
                <div style="font-weight:700; font-size:0.95rem; color:var(--text); display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                    <span>vs {{ h.opponent }}</span>
                    {% if h.venue == 'Home' %}
                        <span class="badge badge-home">Home</span>
                    {% else %}
                        <span class="badge badge-away">Away</span>
                    {% endif %}
                    {% if h.match_type == 'NCL' %}
                        <span class="badge badge-ncl">NCL</span>
                    {% else %}
                        <span class="badge badge-friendly">{{ h.match_type }}</span>
                    {% endif %}
                </div>
                <div style="font-size:0.85rem; color:var(--muted); margin-top:4px;">
                    <span>📅 {{ h.match_date }}</span>
                    {% if h.northwick_shots is not none and h.opponent_shots is not none %}
                        &bull; Shots: <strong style="color:var(--text);">Northwick {{ h.northwick_shots }} &ndash; {{ h.opponent_shots }} {{ h.opponent }}</strong>
                        {% if h.shot_diff is not none %}
                            <span style="font-weight:700; color:{% if h.shot_diff > 0 %}#166534{% elif h.shot_diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                                ({% if h.shot_diff > 0 %}+{% endif %}{{ h.shot_diff }})
                            </span>
                        {% endif %}
                    {% endif %}
                    {% if h.nw_pts_disp != '' and h.opp_pts_disp != '' %}
                        &bull; Points: <strong style="color:var(--text);">{{ h.nw_pts_disp }} &ndash; {{ h.opp_pts_disp }}</strong>
                    {% endif %}
                    {% if h.notes %}
                        <div style="margin-top:2px; font-style:italic;">{{ h.notes }}</div>
                    {% endif %}
                </div>
            </div>
            <div style="display:flex; align-items:center; gap:8px; flex-wrap:wrap;">
                <span class="outcome-badge {{ h.result_class }}">{{ h.outcome }}</span>
                {% if is_secretary %}
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete('hist-{{ h.id }}')">🗑️</button>
                {% endif %}
            </div>
            {% if is_secretary %}
            <form id="delete-form-hist-{{ h.id }}" class="delete-form" method="POST" action="/results/historical/{{ h.id }}/delete" style="width:100%;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/?view=fixtures">
                <button type="submit" class="btn-delete-confirm">Confirm Delete</button>
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete('hist-{{ h.id }}')" style="color:#64748b;">Cancel</button>
            </form>
            {% endif %}
        </div>
        {% endfor %}
    </div>
    {% endif %}

    {% if archived_matches %}
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">Archived Season Results ({{ archived_matches|length }})</h2>
            <span style="font-size:0.8rem; color:var(--muted);">Automatically included in Previous Results on every fixture</span>
        </div>
        {% for m in archived_matches %}
        {% set h_pts = m.home_points %}
        {% set a_pts = m.away_points %}
        {% set m_venue = m.venue if m.venue else 'Home' %}
        {% set m_type = m.match_type if m.match_type else 'NCL' %}
        {% set agg_home = m.rink1_home + m.rink2_home + m.rink3_home + m.rink4_home %}
        {% set agg_away = m.rink1_away + m.rink2_away + m.rink3_away + m.rink4_away %}
        {% set agg_diff = agg_home - agg_away %}
        <div class="h2h-row">
            <div>
                <div style="font-weight:700; font-size:0.95rem; color:var(--text); display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                    <span>vs {{ m.opponent }}</span>
                    {% if m_venue == 'Home' %}
                        <span class="badge badge-home">Home</span>
                    {% else %}
                        <span class="badge badge-away">Away</span>
                    {% endif %}
                    {% if m_type == 'NCL' %}
                        <span class="badge badge-ncl">NCL</span>
                    {% else %}
                        <span class="badge badge-friendly">{{ m_type }}</span>
                    {% endif %}
                </div>
                <div style="font-size:0.85rem; color:var(--muted); margin-top:4px;">
                    <span>📅 {{ m.match_date }}</span>
                    &bull; Shots: <strong style="color:var(--text);">Northwick {{ agg_home }} &ndash; {{ agg_away }} {{ m.opponent }}</strong>
                    <span style="font-weight:700; color:{% if agg_diff > 0 %}#166534{% elif agg_diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                        ({% if agg_diff > 0 %}+{% endif %}{{ agg_diff }})
                    </span>
                    &bull; Points: <strong style="color:var(--text);">{{ h_pts|int if h_pts % 1 == 0 else h_pts }} &ndash; {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</strong>
                </div>
            </div>
            <div>
                {% if h_pts > a_pts %}
                    <span class="outcome-badge outcome-win">WON</span>
                {% elif a_pts > h_pts %}
                    <span class="outcome-badge outcome-loss">LOST</span>
                {% else %}
                    <span class="outcome-badge outcome-draw">DRAW</span>
                {% endif %}
            </div>
        </div>
        {% endfor %}
    </div>
    {% endif %}
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 1B: FIXTURE / MATCH DETAILS PAGE      -->
    <!-- ========================================== -->
    {% if active_view == 'fixture_detail' and fixture_detail %}
    <a href="/?view=fixtures" class="detail-back-link">&larr; Back to Fixtures &amp; Results</a>

    <div class="card">
        <div class="card-header" style="align-items:flex-start;">
            <div>
                <h2 class="card-title" style="font-size:1.3rem;">{{ fixture_detail.opponent }}</h2>
                <div style="display:flex; gap:6px; flex-wrap:wrap; margin-top:6px;">
                    {% if fixture_detail.match_type == 'NCL' %}
                        <span class="badge badge-ncl">🏆 NCL League</span>
                    {% elif fixture_detail.match_type == 'Club Event' %}
                        <span class="badge badge-club">🏅 Club Event</span>
                    {% else %}
                        <span class="badge badge-friendly">🤝 Friendly</span>
                    {% endif %}
                    {% if fixture_detail.venue == 'Home' %}
                        <span class="badge badge-home">🏠 Home</span>
                    {% else %}
                        <span class="badge badge-away">🚌 Away</span>
                    {% endif %}
                </div>
            </div>
            <div>
                {% if fixture_detail.match_type == 'Club Event' %}
                    <span class="outcome-badge" style="background:#f3e8ff; color:#6b21a8; border:1px solid #d8b4fe;">🏅 Club Event</span>
                {% elif fixture_detail.is_played %}
                    <span class="outcome-badge {{ fixture_detail.result_class }}">
                        {{ fixture_detail.result }} &bull; {{ fixture_detail.hp_disp }} - {{ fixture_detail.ap_disp }}
                    </span>
                {% elif fixture_detail.fixture_status == 'Confirmed' %}
                    <span class="outcome-badge" style="background:#dcfce7; color:#166534; border:1px solid #86efac;">✅ Confirmed</span>
                {% else %}
                    <span class="outcome-badge" style="background:#fef3c7; color:#92400e; border:1px solid #fcd34d;">🔄 In Progress</span>
                {% endif %}
            </div>
        </div>

        <div class="detail-info-grid">
            <div class="detail-info-item">
                <div class="detail-info-label">Date</div>
                <div class="detail-info-value">📅 {{ fixture_detail.pretty_date }}</div>
            </div>
            <div class="detail-info-item">
                <div class="detail-info-label">Start Time</div>
                <div class="detail-info-value">🕒 {{ fixture_detail.start_time or 'TBC' }}</div>
            </div>
            <div class="detail-info-item">
                <div class="detail-info-label">Venue</div>
                <div class="detail-info-value">
                    {% if fixture_detail.venue == 'Home' %}
                        🏠 At Home
                    {% else %}
                        🚌 Away (@ {{ fixture_detail.opponent }})
                    {% endif %}
                </div>
            </div>
            {% if fixture_detail.match_type != 'Club Event' %}
            <div class="detail-info-item">
                <div class="detail-info-label">Bowling Format</div>
                <div class="detail-info-value">🎳 {{ fixture_detail.bowling_format or default_bowling_format }}</div>
            </div>
            <div class="detail-info-item">
                <div class="detail-info-label">Fixture Status</div>
                {% if is_secretary %}
                <form method="POST" action="/fixture/{{ fixture_detail.fixture_id }}/status" style="margin:4px 0 0;">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">
                    <select id="detailFixtureStatusSelect" name="fixture_status" aria-label="Fixture Status" onchange="this.form.submit()" style="margin:0; padding:6px 10px; font-weight:700; font-size:0.88rem; border-radius:6px; {% if fixture_detail.fixture_status == 'Confirmed' %}background:#dcfce7; color:#166534; border:1px solid #86efac;{% else %}background:#fef3c7; color:#92400e; border:1px solid #fcd34d;{% endif %}">
                        {% for fst in fixture_statuses %}
                        <option value="{{ fst }}" {% if fixture_detail.fixture_status == fst %}selected{% endif %}>{{ fst }}</option>
                        {% endfor %}
                    </select>
                </form>
                {% else %}
                <div class="detail-info-value" style="{% if fixture_detail.fixture_status == 'Confirmed' %}color:#166534;{% else %}color:#92400e;{% endif %}">
                    {% if fixture_detail.fixture_status == 'Confirmed' %}✅ Confirmed{% else %}🔄 In Progress{% endif %}
                </div>
                {% endif %}
            </div>
            {% endif %}
        </div>

        {% if fixture_detail.venue == 'Away' %}
        <div class="detail-away-box" style="flex-direction:column; align-items:stretch;">
            <div style="display:flex; align-items:center; justify-content:space-between; gap:12px; flex-wrap:wrap;">
                <div>
                    <div class="detail-info-label" style="color:#1d4ed8;">Away Ground Address</div>
                    {% if fixture_detail.venue_address %}
                        <div class="detail-away-address">📍 {{ fixture_detail.venue_address }}</div>
                    {% else %}
                        <div style="font-size:0.9rem; color:#475569; margin-top:2px;">
                            No ground address saved for {{ fixture_detail.opponent }} yet.
                        </div>
                    {% endif %}
                </div>
                <div style="display:flex; gap:8px; flex-wrap:wrap; align-items:center;">
                    {% if fixture_detail.maps_url %}
                        <a href="{{ fixture_detail.maps_url }}" target="_blank" rel="noopener noreferrer" class="btn-maps-primary">
                            🗺️ Open in Google Maps
                        </a>
                    {% endif %}
                    {% if is_secretary %}
                    <button type="button" class="btn-action btn-view-scorecard" onclick="toggleDetailAddressForm()">
                        {% if fixture_detail.venue_address %}✏️ Edit Address{% else %}➕ Add Address{% endif %}
                    </button>
                    {% endif %}
                </div>
            </div>

            {% if is_secretary %}
            <form id="detailAddressForm" method="POST" action="/clubs/address/save" style="display:none; margin-top:12px; padding-top:12px; border-top:1px dashed #93c5fd;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="club_name" value="{{ fixture_detail.opponent }}">
                <input type="hidden" name="fixture_id" value="{{ fixture_detail.fixture_id }}">
                <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">

                <label for="detailAwayAddrInput" style="color:#1e3a8a;">Club Ground Address for {{ fixture_detail.opponent }}</label>
                <input type="text" id="detailAwayAddrInput" name="address" value="{{ fixture_detail.venue_address }}" placeholder="Street, Village/Town, Postcode" maxlength="300">

                <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                    <button type="submit" class="btn-submit" style="width:auto; padding:9px 16px; font-size:0.88rem;">💾 Save Address</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleDetailAddressForm()">Cancel</button>
                </div>
            </form>
            {% endif %}
        </div>
        {% endif %}

        <div style="background:#f8faf9; border:1px solid var(--border); border-radius:10px; padding:12px 14px; margin:12px 0; font-size:0.9rem;">
            <div style="display:flex; align-items:center; justify-content:space-between; gap:10px; flex-wrap:wrap;">
                <div class="detail-info-label" style="margin:0;">Event Notes</div>
                {% if is_secretary %}
                <button type="button" class="btn-action btn-view-scorecard" onclick="toggleDetailNotesForm()">
                    {% if fixture_detail.display_notes %}✏️ Edit Notes{% else %}➕ Add Notes{% endif %}
                </button>
                {% endif %}
            </div>
            {% if fixture_detail.display_notes %}
                <div style="margin-top:6px; white-space:pre-line;">{{ fixture_detail.display_notes }}</div>
            {% else %}
                <div style="margin-top:6px; color:var(--muted); font-size:0.85rem;">No notes added for this event yet.</div>
            {% endif %}

            {% if is_secretary %}
            <form id="detailNotesForm" method="POST" action="/fixture/{{ fixture_detail.fixture_id }}/notes" style="display:none; margin-top:12px; padding-top:12px; border-top:1px dashed var(--border);">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">

                <label for="detailNotesInput">Notes for {{ fixture_detail.opponent }}</label>
                <textarea id="detailNotesInput" name="notes" rows="3" placeholder="e.g. Dress code, teas, rink details, car sharing..." maxlength="500">{{ fixture_detail.display_notes }}</textarea>

                <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                    <button type="submit" class="btn-submit" style="width:auto; padding:9px 16px; font-size:0.88rem;">💾 Save Notes</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleDetailNotesForm()">Cancel</button>
                </div>
            </form>
            {% endif %}
        </div>

        {% if is_secretary %}
        <div id="detailEditFixtureWrap" style="display:none; background:#f8fafc; border:1px solid #cbd5e1; border-radius:10px; padding:14px 16px; margin:14px 0;">
            <div style="font-weight:800; font-size:0.95rem; color:var(--primary); margin-bottom:10px;">✏️ Edit Fixture Details</div>
            <form id="detailEditFixtureForm" method="POST" action="/fixture/{{ fixture_detail.fixture_id }}/edit">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">

                <div class="form-grid-2">
                    <div>
                        <label for="detailEditDate">Date *</label>
                        <input type="date" id="detailEditDate" name="fixture_date" value="{{ fixture_detail.fixture_date }}" required>
                    </div>
                    <div>
                        <label for="detailEditType">Type *</label>
                        <select id="detailEditType" name="match_type" onchange="toggleDetailEditType()">
                            <option value="NCL" {% if fixture_detail.match_type == 'NCL' %}selected{% endif %}>🏆 NCL League</option>
                            <option value="Friendly" {% if fixture_detail.match_type == 'Friendly' %}selected{% endif %}>🤝 Friendly</option>
                            <option value="Club Event" {% if fixture_detail.match_type == 'Club Event' %}selected{% endif %}>🏅 Club Event</option>
                        </select>
                    </div>
                </div>

                <div class="form-grid-2">
                    <div>
                        <label for="detailEditOpp" id="detailEditOppLabel">{% if fixture_detail.match_type == 'Club Event' %}Event Name *{% else %}Opposing Team *{% endif %}</label>
                        <input type="text" id="detailEditOpp" name="opponent" value="{{ fixture_detail.opponent }}" list="knownClubsList" required maxlength="120">
                    </div>
                    <div>
                        <label for="detailEditVenue">Venue</label>
                        <select id="detailEditVenue" name="venue" onchange="toggleAwayAddressField('detailEditVenue', 'detailEditAddrWrap')">
                            <option value="Home" {% if fixture_detail.venue == 'Home' %}selected{% endif %}>🏠 Home (Northwick)</option>
                            <option value="Away" {% if fixture_detail.venue == 'Away' %}selected{% endif %}>🚌 Away</option>
                        </select>
                    </div>
                </div>

                <div class="form-grid-2">
                    <div>
                        <label for="detailEditTime">Start Time</label>
                        <input type="time" id="detailEditTime" name="start_time" value="{{ fixture_detail.start_time }}">
                    </div>
                    <div id="detailEditBowlingFormatWrap" {% if fixture_detail.match_type == 'Club Event' %}style="display:none;"{% endif %}>
                        <label for="detailEditBowlingFormat">Bowling Format</label>
                        <select id="detailEditBowlingFormat" name="bowling_format">
                            {% for bf in bowling_formats %}
                            <option value="{{ bf }}" {% if (fixture_detail.bowling_format or default_bowling_format) == bf %}selected{% endif %}>{{ bf }}</option>
                            {% endfor %}
                        </select>
                    </div>
                </div>

                <div id="detailEditStatusWrap" {% if fixture_detail.match_type == 'Club Event' %}style="display:none;"{% endif %}>
                    <label for="detailEditStatus">Fixture Status</label>
                    <select id="detailEditStatus" name="fixture_status">
                        {% for fst in fixture_statuses %}
                        <option value="{{ fst }}" {% if fixture_detail.fixture_status == fst %}selected{% endif %}>{{ fst }}</option>
                        {% endfor %}
                    </select>
                </div>

                <div id="detailEditAddrWrap" {% if fixture_detail.venue != 'Away' %}style="display:none;"{% endif %}>
                    <label for="detailEditAddr">Away Ground Address (Synced with Club Ground Address)</label>
                    <input type="text" id="detailEditAddr" name="venue_address" value="{% if fixture_detail.venue == 'Away' %}{{ fixture_detail.venue_address }}{% endif %}" placeholder="Street, Village/Town, Postcode" maxlength="300">
                </div>

                <label for="detailEditNotes">Event Notes</label>
                <textarea id="detailEditNotes" name="notes" rows="2" placeholder="Optional match or event notes..." maxlength="500">{{ fixture_detail.display_notes }}</textarea>

                <div style="display:flex; gap:10px; align-items:center; flex-wrap:wrap; margin-top:6px;">
                    <button type="submit" class="btn-submit" style="width:auto; padding:9px 18px; font-size:0.88rem;">💾 Save Fixture Changes</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleDetailEditForm()">Cancel</button>
                </div>
            </form>
        </div>
        {% endif %}

        {% if fixture_detail.is_played %}
        <div style="margin-top:16px;">
            <div class="aggregate-row">
                <span class="agg-label">Match Result (All 4 Rinks):</span>
                <span class="agg-score">
                    Northwick <strong>{{ fixture_detail.agg_home }}</strong> &ndash; <strong>{{ fixture_detail.agg_away }}</strong> {{ fixture_detail.opponent }}
                    <span style="font-weight: 600; color: {% if fixture_detail.agg_diff > 0 %}#166534{% elif fixture_detail.agg_diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                        ({% if fixture_detail.agg_diff > 0 %}+{% endif %}{{ fixture_detail.agg_diff }})
                    </span>
                </span>
            </div>
            <div class="rinks-grid">
                <div class="rink-card {% if fixture_detail.rink1_home > fixture_detail.rink1_away %}rink-win{% elif fixture_detail.rink1_away > fixture_detail.rink1_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 1</div>
                    <div class="rink-score">{{ fixture_detail.rink1_home }} &ndash; {{ fixture_detail.rink1_away }}</div>
                </div>
                <div class="rink-card {% if fixture_detail.rink2_home > fixture_detail.rink2_away %}rink-win{% elif fixture_detail.rink2_away > fixture_detail.rink2_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 2</div>
                    <div class="rink-score">{{ fixture_detail.rink2_home }} &ndash; {{ fixture_detail.rink2_away }}</div>
                </div>
                <div class="rink-card {% if fixture_detail.rink3_home > fixture_detail.rink3_away %}rink-win{% elif fixture_detail.rink3_away > fixture_detail.rink3_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 3</div>
                    <div class="rink-score">{{ fixture_detail.rink3_home }} &ndash; {{ fixture_detail.rink3_away }}</div>
                </div>
                <div class="rink-card {% if fixture_detail.rink4_home > fixture_detail.rink4_away %}rink-win{% elif fixture_detail.rink4_away > fixture_detail.rink4_home %}rink-loss{% endif %}">
                    <div class="rink-num">Rink 4</div>
                    <div class="rink-score">{{ fixture_detail.rink4_home }} &ndash; {{ fixture_detail.rink4_away }}</div>
                </div>
            </div>
        </div>
        {% endif %}

        <div style="display:flex; gap:10px; flex-wrap:wrap; align-items:center; margin-top:16px; padding-top:14px; border-top:1px solid var(--border);">
            {% if fixture_detail.match_type != 'Club Event' %}
                {% if not fixture_detail.is_played %}
                    <a href="/?view=record&date={{ fixture_detail.fixture_date }}&opponent={{ fixture_detail.opponent|urlencode }}&venue={{ fixture_detail.venue }}&type={{ fixture_detail.match_type }}&fixture_id={{ fixture_detail.fixture_id }}&calendar_date={{ fixture_detail.calendar_date or fixture_detail.fixture_date }}"
                       class="btn-action btn-record-score">
                        📝 Record Match Score
                    </a>
                {% else %}
                    <a href="/?view=fixtures" class="btn-action btn-view-scorecard">All Fixtures &amp; Results</a>
                {% endif %}
            {% endif %}
            {% if can_access_calendar %}
            <a href="/?view=calendar" class="btn-action btn-view-scorecard">🗓️ {{ active_season_year }} Calendar</a>
            {% endif %}

            {% if is_secretary %}
            {% if fixture_detail.match_type != 'Club Event' %}
            <button type="button" class="btn-action btn-primary" onclick="openFixtureConfirmationEmail()">
                ✉️ Send Confirmation
            </button>
            {% endif %}
            <button type="button" class="btn-action btn-secondary" onclick="toggleDetailEditForm()">
                ✏️ Edit Fixture
            </button>
            <button type="button" class="btn-delete-toggle" onclick="toggleDelete('detail-fix')" style="margin-left:auto;">
                🗑️ Remove Fixture...
            </button>
            {% endif %}
        </div>

        {% if is_secretary %}
        <form id="delete-form-detail-fix" class="delete-form" method="POST" action="/delete_fixture/{{ fixture_detail.fixture_id }}" style="margin-top:10px; justify-content:flex-end;">
            <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
            <button type="submit" class="btn-delete-confirm">Confirm Remove Fixture</button>
            <button type="button" class="btn-delete-toggle" onclick="toggleDelete('detail-fix')" style="color:#64748b;">Cancel</button>
        </form>
        {% endif %}
    </div>

    {% if fixture_detail.match_type != 'Club Event' %}
    <!-- Scheduled Matches vs Opponent -->
    <div class="card">
        <div class="card-header" style="align-items:center;">
            <div>
                <h2 class="card-title">Scheduled Matches vs {{ fixture_detail.opponent }} ({{ active_season_year }})</h2>
                <div style="font-size:0.82rem; color:var(--muted); margin-top:2px;">
                    {{ opponent_fixtures|length }} {{ active_season_year }} fixture{{ '' if (opponent_fixtures|length) == 1 else 's' }} scheduled against {{ fixture_detail.opponent }}
                </div>
            </div>
            {% if is_secretary %}
            <button type="button" class="btn-action btn-primary" onclick="openFixtureConfirmationEmail()">
                ✉️ Send Confirmation
            </button>
            {% endif %}
        </div>

        {% if opponent_fixtures %}
        <div style="display:flex; flex-direction:column; gap:10px;">
            {% for sf in opponent_fixtures %}
            <div style="display:flex; justify-content:space-between; align-items:center; gap:12px; flex-wrap:wrap; padding:12px 14px; border-radius:10px; border:1px solid {% if sf.fixture_id == fixture_detail.fixture_id %}#86efac{% else %}var(--border){% endif %}; background:{% if sf.fixture_id == fixture_detail.fixture_id %}#f0fdf4{% else %}#f8fafc{% endif %};">
                <div style="min-width:220px; flex:1;">
                    <div style="font-weight:700; font-size:0.95rem; color:var(--text); display:flex; align-items:center; gap:8px; flex-wrap:wrap;">
                        {% if sf.fixture_id == fixture_detail.fixture_id %}
                            <span>📅 {{ sf.pretty_date }}</span>
                            <span style="font-size:0.72rem; font-weight:700; color:#166534; background:#dcfce7; border:1px solid #86efac; padding:2px 7px; border-radius:4px;">Current Fixture</span>
                        {% else %}
                            <a href="/fixture/{{ sf.fixture_id }}" style="color:var(--primary); text-decoration:none;">📅 {{ sf.pretty_date }} &rarr;</a>
                        {% endif %}
                    </div>
                    <div style="font-size:0.83rem; color:#475569; margin-top:4px; display:flex; gap:8px; flex-wrap:wrap; align-items:center;">
                        <span>🕒 {{ sf.start_time or 'TBC' }}</span>
                        <span>&bull;</span>
                        <span>{% if sf.venue == 'Home' %}🏠 At Home{% else %}🚌 Away{% if sf.venue_address %} ({{ sf.venue_address }}){% endif %}{% endif %}</span>
                        <span>&bull;</span>
                        <span>{% if sf.match_type == 'NCL' %}🏆 NCL League{% else %}🤝 Friendly{% endif %}</span>
                        {% if sf.bowling_format %}
                        <span>&bull;</span>
                        <span>🎳 {{ sf.bowling_format }}</span>
                        {% endif %}
                    </div>
                </div>
                <div>
                    {% if sf.is_played %}
                        <span class="outcome-badge {{ sf.result_class }}">
                            {{ sf.result }} &bull; {{ sf.hp_disp }} - {{ sf.ap_disp }}
                        </span>
                    {% elif sf.fixture_status == 'Confirmed' %}
                        <span class="outcome-badge" style="background:#dcfce7; color:#166534; border:1px solid #86efac;">✅ Confirmed</span>
                    {% else %}
                        <span class="outcome-badge" style="background:#fef3c7; color:#92400e; border:1px solid #fcd34d;">🔄 In Progress</span>
                    {% endif %}
                </div>
            </div>
            {% endfor %}
        </div>
        {% else %}
        <div style="font-size:0.88rem; color:var(--muted); padding:8px 0;">
            No scheduled matches recorded for {{ fixture_detail.opponent }} in {{ active_season_year }}.
        </div>
        {% endif %}
    </div>

    <!-- Results History Box -->
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">Results History vs {{ fixture_detail.opponent }}</h2>
            <button type="button" class="upload-toggle-btn" onclick="toggleOldResultsBox()">
                📥 Load Old Results
            </button>
        </div>

        <div id="oldResultsBox" class="upload-section {% if open_import_old %}active{% endif %}">
            <div class="import-mode-tabs">
                <button type="button" id="tabOldSingle" class="import-mode-btn active" onclick="switchOldResultsTab('single')">Add One Past Result</button>
                <button type="button" id="tabOldBulk" class="import-mode-btn" onclick="switchOldResultsTab('bulk')">Upload CSV / Paste List</button>
            </div>

            <form id="oldSingleForm" method="POST" action="/results/import_historical">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="import_mode" value="single">
                <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">

                <div class="form-grid-2">
                    <div>
                        <label for="hist_single_date">Match Date</label>
                        <input type="date" id="hist_single_date" name="match_date" required>
                    </div>
                    <div>
                        <label for="hist_single_opp">Opposing Club</label>
                        <input type="text" id="hist_single_opp" name="opponent" value="{{ fixture_detail.opponent }}" required maxlength="120">
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="hist_single_venue">Venue</label>
                        <select id="hist_single_venue" name="venue">
                            <option value="Home">Home</option>
                            <option value="Away" {% if fixture_detail.venue == 'Away' %}selected{% endif %}>Away</option>
                        </select>
                    </div>
                    <div>
                        <label for="hist_single_type">Competition</label>
                        <select id="hist_single_type" name="match_type">
                            <option value="NCL" {% if fixture_detail.match_type == 'NCL' %}selected{% endif %}>NCL</option>
                            <option value="Friendly" {% if fixture_detail.match_type == 'Friendly' %}selected{% endif %}>Friendly</option>
                            <option value="Club Event" {% if fixture_detail.match_type == 'Club Event' %}selected{% endif %}>Club Event</option>
                        </select>
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="hist_single_nws">Northwick Shots</label>
                        <input type="number" id="hist_single_nws" name="northwick_shots" min="0" max="500" placeholder="e.g. 74">
                    </div>
                    <div>
                        <label for="hist_single_ops">{{ fixture_detail.opponent }} Shots</label>
                        <input type="number" id="hist_single_ops" name="opponent_shots" min="0" max="500" placeholder="e.g. 68">
                    </div>
                </div>
                <div class="form-grid-2">
                    <div>
                        <label for="hist_single_nwp">Northwick Points (optional)</label>
                        <input type="number" step="0.5" id="hist_single_nwp" name="northwick_points" min="0" max="100" placeholder="e.g. 8">
                    </div>
                    <div>
                        <label for="hist_single_opp_p">{{ fixture_detail.opponent }} Points (optional)</label>
                        <input type="number" step="0.5" id="hist_single_opp_p" name="opponent_points" min="0" max="100" placeholder="e.g. 2">
                    </div>
                </div>
                <div>
                    <label for="hist_single_notes">Notes (optional)</label>
                    <input type="text" id="hist_single_notes" name="notes" maxlength="300" placeholder="e.g. 2026 season, rain shortened">
                </div>

                {% if not is_secretary %}
                <div class="pin-wrapper" style="margin-top:0; margin-bottom:12px;">
                    <label for="hist_single_pin">Club PIN / Secretary Passcode</label>
                    <input type="password" id="hist_single_pin" name="pin" placeholder="Enter PIN to save" required style="margin-bottom:0;">
                </div>
                {% endif %}

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">Save Past Result</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleOldResultsBox()">Cancel</button>
                </div>
            </form>

            <form id="oldBulkForm" method="POST" action="/results/import_historical" enctype="multipart/form-data" style="display:none;">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="import_mode" value="bulk">
                <input type="hidden" name="next_url" value="/fixture/{{ fixture_detail.fixture_id }}">

                <p style="font-size:0.84rem; color:var(--muted); margin:0 0 8px;">
                    Upload a <strong>.CSV</strong> or <strong>.TXT</strong> file, or paste past results below. Past results are kept separate from current season stats.
                </p>
                <div class="sample-format-box">
                    <strong>Format:</strong> Date, Opponent, Venue, Competition, Northwick Shots, Opponent Shots, [NW Pts, Opp Pts]<br>
                    <em>Examples:</em><br>
                    2026-06-14, {{ fixture_detail.opponent }}, Away, NCL, 74, 68, 8, 2<br>
                    12/07/2025, {{ fixture_detail.opponent }}, Home, Friendly, 62-71
                </div>

                <label for="hist_file_det">Select Results File (.csv, .txt)</label>
                <input type="file" id="hist_file_det" name="historical_file" accept=".csv,.txt" style="margin-bottom:10px;">

                <label for="hist_text_det">Or Paste Past Result Lines</label>
                <textarea id="hist_text_det" name="historical_text" rows="5" placeholder="2026-06-14, {{ fixture_detail.opponent }}, Away, NCL, 74, 68, 8, 2"></textarea>

                {% if not is_secretary %}
                <div class="pin-wrapper" style="margin-top:0; margin-bottom:12px;">
                    <label for="hist_bulk_pin">Club PIN / Secretary Passcode</label>
                    <input type="password" id="hist_bulk_pin" name="pin" placeholder="Enter PIN to import" required style="margin-bottom:0;">
                </div>
                {% endif %}

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-submit" style="padding:10px 16px; font-size:0.9rem;">📥 Import Old Results</button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleOldResultsBox()">Cancel</button>
                </div>
            </form>
        </div>

        {% if h2h_history and h2h_history.played > 0 %}
            <div class="h2h-summary-strip">
                <span class="h2h-stat-pill">Played: {{ h2h_history.played }}</span>
                <span class="h2h-stat-pill" style="color:#166534;">Won: {{ h2h_history.wins }}</span>
                <span class="h2h-stat-pill" style="color:#475569;">Drawn: {{ h2h_history.draws }}</span>
                <span class="h2h-stat-pill" style="color:#991b1b;">Lost: {{ h2h_history.losses }}</span>
                {% if h2h_history.has_shots %}
                <span class="h2h-stat-pill">
                    Shots: {{ h2h_history.shots_for }} &ndash; {{ h2h_history.shots_against }}
                    ({% if h2h_history.shot_diff > 0 %}+{% endif %}{{ h2h_history.shot_diff }})
                </span>
                {% endif %}
            </div>

            {% for r in h2h_history.records %}
            <div class="h2h-row">
                <div>
                    <div style="font-weight:700; font-size:0.95rem; color:var(--text); display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                        <span>📅 {{ r.match_date }}</span>
                        {% if r.venue == 'Home' %}
                            <span class="badge badge-home">Home</span>
                        {% else %}
                            <span class="badge badge-away">Away</span>
                        {% endif %}
                        {% if r.match_type == 'NCL' %}
                            <span class="badge badge-ncl">NCL</span>
                        {% else %}
                            <span class="badge badge-friendly">{{ r.match_type }}</span>
                        {% endif %}
                    </div>
                    <div style="font-size:0.86rem; color:var(--muted); margin-top:4px;">
                        {% if r.northwick_shots is not none and r.opponent_shots is not none %}
                            Shots: <strong style="color:var(--text);">Northwick {{ r.northwick_shots }} &ndash; {{ r.opponent_shots }} {{ r.opponent }}</strong>
                            {% if r.shot_diff is not none %}
                                <span style="font-weight:700; color:{% if r.shot_diff > 0 %}#166534{% elif r.shot_diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                                    ({% if r.shot_diff > 0 %}+{% endif %}{{ r.shot_diff }})
                                </span>
                            {% endif %}
                        {% endif %}
                        {% if r.has_points %}
                            {% if r.northwick_shots is not none %} &bull; {% endif %}
                            Points: <strong style="color:var(--text);">{{ r.nw_pts_disp }} &ndash; {{ r.opp_pts_disp }}</strong>
                        {% endif %}
                        {% if r.notes %}
                            <div style="margin-top:2px; font-style:italic;">{{ r.notes }}</div>
                        {% endif %}
                    </div>
                </div>
                <div>
                    <span class="outcome-badge {{ r.result_class }}">{{ r.outcome }}</span>
                </div>
            </div>
            {% endfor %}
        {% else %}
            <div class="empty-state" style="padding:26px 14px;">
                <div style="font-weight:600; font-size:0.98rem; color:var(--text);">
                    No previous results against {{ fixture_detail.opponent }} yet
                </div>
                <div style="font-size:0.84rem; margin:6px 0 14px;">
                    Load past season scores by CSV or add them one at a time to build your head-to-head history.
                </div>
                <button type="button" class="upload-toggle-btn" onclick="toggleOldResultsBox()">
                    📥 Load Old Results
                </button>
            </div>
        {% endif %}
    </div>
    {% endif %}
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 2A: SECRETARY MODE PAGE (HUB)         -->
    <!-- ========================================== -->
    {% if active_view == 'secretary' and is_secretary %}
    <div class="card" style="border-top: 4px solid var(--primary);">
        <div class="card-header" style="align-items:flex-start;">
            <div>
                <h2 class="card-title" style="font-size:1.3rem;">🛡️ Secretary Mode &mdash; {{ active_season_year }} Season</h2>
                <p style="margin:4px 0 0; font-size:0.86rem; color:var(--muted);">
                    Manage fixtures, scores, club secretaries, calendar invites, and season reports in one place.
                </p>
            </div>
            <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                {% if cal_data.counts.pending > 0 %}
                    <a href="/?view=calendar" class="badge" style="background:#f59e0b; color:#fff; text-decoration:none; padding:5px 10px;">⏳ {{ cal_data.counts.pending }} Pending Request{{ '' if cal_data.counts.pending == 1 else 's' }}</a>
                {% endif %}
                <form method="POST" action="/secretary/logout" style="margin:0;">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <button type="submit" class="btn-action btn-danger">Sign Out</button>
                </form>
            </div>
        </div>

        <div class="sec-hub-grid">
            <a href="/?view=record" class="sec-hub-tile">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">📝</span>
                    <span class="badge badge-home">Scores</span>
                </div>
                <div class="sec-hub-tile-title">Record Score</div>
                <div class="sec-hub-tile-desc">Enter rink scores and points for played NCL and Friendly matches.</div>
            </a>

            <a href="/?view=unconfirmed" class="sec-hub-tile {% if unconfirmed_fixtures or clubs_without_fixtures or cal_data.counts.pending > 0 %}sec-hub-tile-highlight{% endif %}">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">⚠️</span>
                    <div style="display:flex; gap:4px; flex-wrap:wrap; justify-content:flex-end;">
                        <span class="badge" style="background:#fef3c7; color:#92400e;">{{ unconfirmed_fixtures|length }} Unconfirmed</span>
                        <span class="badge" style="background:#f1f5f9; color:#334155;">{{ clubs_without_fixtures|length }} No Fixture</span>
                    </div>
                </div>
                <div class="sec-hub-tile-title">Unconfirmed &amp; No Fixture</div>
                <div class="sec-hub-tile-desc">View fixtures not yet confirmed, pending requests, and clubs with no fixture booked.</div>
            </a>

            <a href="/?view=calendar" class="sec-hub-tile">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">🗓️</span>
                    {% if cal_data.counts.pending > 0 %}
                        <span class="badge" style="background:#f59e0b; color:#fff;">{{ cal_data.counts.pending }} Pending</span>
                    {% else %}
                        <span class="badge badge-ncl">{{ active_season_year }}</span>
                    {% endif %}
                </div>
                <div class="sec-hub-tile-title">{{ active_season_year }} Calendar</div>
                <div class="sec-hub-tile-desc">Manage date availability, approve visiting club requests, and add events.</div>
            </a>

            <a href="/?view=secretaries" class="sec-hub-tile">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">📇</span>
                    <span class="badge badge-away">{{ secretaries_filled_count }}/{{ club_secretaries|length }} Saved</span>
                </div>
                <div class="sec-hub-tile-title">Club Fixture Secretaries</div>
                <div class="sec-hub-tile-desc">Maintain opposing club contacts, ground addresses, notes, and draft invitation emails.</div>
            </a>

            <button type="button" class="sec-hub-tile" onclick="openModal('summaryModal')">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">📋</span>
                    <span class="badge badge-friendly">Reports &amp; CSV</span>
                </div>
                <div class="sec-hub-tile-title">Fixture Summary</div>
                <div class="sec-hub-tile-desc">View fixtures by Date or Club Name, copy text to clipboard, or download .csv.</div>
            </button>

            <button type="button" class="sec-hub-tile" onclick="openModal('inviteShareModal')">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">🔗</span>
                    <span class="badge badge-club">Invite Link</span>
                </div>
                <div class="sec-hub-tile-title">Share {{ active_season_year }} Calendar</div>
                <div class="sec-hub-tile-desc">Copy or rotate the private availability link for visiting Fixtures Secretaries.</div>
            </button>

            <button type="button" class="sec-hub-tile" onclick="openNewsEditor()">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">📰</span>
                    <span class="badge badge-home">Home Page</span>
                </div>
                <div class="sec-hub-tile-title">+ Add Club News</div>
                <div class="sec-hub-tile-desc">Publish announcements, club results, or social updates to the home page.</div>
            </button>

            <a href="/calendar/export.ics" class="sec-hub-tile">
                <div class="sec-hub-tile-top">
                    <span class="sec-hub-tile-icon">📆</span>
                    <span class="badge" style="background:#f1f5f9; color:#334155;">.ics Export</span>
                </div>
                <div class="sec-hub-tile-title">Download .ics Calendar</div>
                <div class="sec-hub-tile-desc">Export confirmed {{ active_season_year }} fixtures for Outlook, Apple, or Google Calendar.</div>
            </a>
        </div>

        <div class="sec-hub-footer-bar">
            <div style="font-size:0.82rem; color:var(--muted);">
                End-of-season rollover and archival tools are kept separate from day-to-day options.
            </div>
            <div style="display:flex; align-items:center; gap:10px; flex-wrap:wrap;">
                <a href="/?view=danger" class="btn-action" style="background:#fef2f2; color:#991b1b; border:1px solid #fecaca;">⚠️ Danger Area</a>
            </div>
        </div>
    </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 2B: UNCONFIRMED & NO FIXTURE REPORT   -->
    <!-- ========================================== -->
    {% if active_view == 'unconfirmed' and is_secretary %}
    <a href="/?view=secretary" class="detail-back-link">&larr; Back to Secretary Mode</a>

    <div class="unconfirmed-kpi-grid">
        <div class="unconfirmed-kpi" style="border-top: 3px solid #f59e0b;">
            <div class="unconfirmed-kpi-val" style="color:#b45309;">{{ unconfirmed_fixtures|length }}</div>
            <div class="unconfirmed-kpi-lbl">Unconfirmed Fixtures</div>
        </div>
        <div class="unconfirmed-kpi" style="border-top: 3px solid #2563eb;">
            <div class="unconfirmed-kpi-val" style="color:#1d4ed8;">{{ cal_data.pending_requests|length }}</div>
            <div class="unconfirmed-kpi-lbl">Pending Calendar Requests</div>
        </div>
        <div class="unconfirmed-kpi" style="border-top: 3px solid #64748b;">
            <div class="unconfirmed-kpi-val" style="color:var(--text);">{{ clubs_without_fixtures|length }}</div>
            <div class="unconfirmed-kpi-lbl">Clubs With No Fixture</div>
        </div>
    </div>

    <div class="card">
        <div class="card-header">
            <div>
                <h2 class="card-title">⏳ Fixtures Not Confirmed ({{ unconfirmed_fixtures|length }})</h2>
                <p style="margin:4px 0 0; font-size:0.84rem; color:var(--muted);">
                    Scheduled {{ active_season_year }} matches currently marked as <strong>In Progress</strong> rather than <strong>Confirmed</strong>.
                </p>
            </div>
            <a href="/?view=calendar" class="btn-action btn-dark">🗓️ Open Calendar</a>
        </div>

        {% if unconfirmed_fixtures %}
            {% for f in unconfirmed_fixtures %}
            <div class="unconfirmed-item">
                <div>
                    <div style="font-size:0.82rem; color:var(--muted); font-weight:600; display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                        <span>📅 {{ f.pretty_date }}</span>
                        {% if f.start_time %}<span>&bull; 🕒 {{ f.start_time }}</span>{% endif %}
                        {% if f.bowling_format %}<span>&bull; 🎳 {{ f.bowling_format }}</span>{% endif %}
                    </div>
                    <div style="font-size:1.02rem; font-weight:800; color:var(--text); margin-top:4px; display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                        <a href="/fixture/{{ f.fixture_id }}" class="fixture-title-link">{{ f.opponent }}</a>
                        {% if f.match_type == 'NCL' %}
                            <span class="badge badge-ncl">🏆 NCL</span>
                        {% else %}
                            <span class="badge badge-friendly">🤝 Friendly</span>
                        {% endif %}
                        {% if f.venue == 'Home' %}
                            <span class="badge badge-home">Home</span>
                        {% else %}
                            <span class="badge badge-away">Away</span>
                        {% endif %}
                        <span class="badge" style="background:#fef3c7; color:#92400e;">⏳ {{ f.fixture_status }}</span>
                    </div>
                </div>
                <div style="display:flex; align-items:center; gap:8px; flex-wrap:wrap;">
                    <form method="POST" action="/fixture/{{ f.fixture_id }}/status" style="margin:0;">
                        <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                        <input type="hidden" name="fixture_status" value="Confirmed">
                        <input type="hidden" name="next_url" value="/?view=unconfirmed">
                        <button type="submit" class="btn-action btn-primary">✅ Mark Confirmed</button>
                    </form>
                    <a href="/fixture/{{ f.fixture_id }}" class="btn-action btn-view-scorecard">Details &rarr;</a>
                </div>
            </div>
            {% endfor %}
        {% else %}
            <div class="empty-state" style="padding:26px 14px;">
                <div style="font-size:1.8rem; margin-bottom:6px;">✅</div>
                <div style="font-weight:700; color:#166534;">All scheduled {{ active_season_year }} fixtures are confirmed!</div>
            </div>
        {% endif %}

        {% if cal_data.pending_requests %}
        <div style="margin-top:18px; padding-top:16px; border-top:1px dashed var(--border);">
            <h3 style="margin:0 0 10px; font-size:0.98rem; color:#92400e;">📩 Pending Visiting Club Calendar Requests ({{ cal_data.pending_requests|length }})</h3>
            {% for req in cal_data.pending_requests %}
            <div class="unconfirmed-item" style="border-left-color:#2563eb; background:#f8fafc;">
                <div>
                    <div style="font-size:0.96rem; font-weight:800; color:var(--text);">
                        {{ req.visiting_club }} &mdash; <span style="color:var(--primary);">{{ req.pretty_date }}</span>{% if req.proposed_time %} &bull; 🕒 {{ req.proposed_time }}{% endif %}
                    </div>
                    <div style="font-size:0.8rem; color:var(--muted); margin-top:2px;">
                        Venue: <strong>{{ req.preferred_venue }}</strong>{% if req.bowling_format %} &bull; Format: <strong>{{ req.bowling_format }}</strong>{% endif %}{% if req.contact_name %} &bull; Contact: {{ req.contact_name }}{% endif %}
                    </div>
                </div>
                <a href="/?view=calendar" class="btn-action btn-primary">Review on Calendar &rarr;</a>
            </div>
            {% endfor %}
        </div>
        {% endif %}
    </div>

    <div class="card">
        <div class="card-header">
            <div>
                <h2 class="card-title">📋 Clubs With No Fixture ({{ clubs_without_fixtures|length }})</h2>
                <p style="margin:4px 0 0; font-size:0.84rem; color:var(--muted);">
                    Known clubs that do not yet have any fixture scheduled in {{ active_season_year }}.
                </p>
            </div>
            {% if clubs_without_fixtures %}
            <input type="search" id="unbookedClubSearch" placeholder="Filter clubs..." oninput="filterUnbookedClubsTable(this.value)" style="width:200px; margin-bottom:0; padding:7px 10px; font-size:0.84rem;">
            {% endif %}
        </div>

        {% if clubs_without_fixtures %}
        <div class="sec-table-wrap">
            <table class="sec-table" id="unbookedClubsTable">
                <thead>
                    <tr>
                        <th>Club</th>
                        <th>Fixture Secretary</th>
                        <th>Contact</th>
                        <th style="text-align:right;">Actions</th>
                    </tr>
                </thead>
                <tbody>
                    {% for c in clubs_without_fixtures %}
                    <tr class="unbooked-club-row" data-search="{{ (c.club_name ~ ' ' ~ c.contact_name ~ ' ' ~ c.contact_email ~ ' ' ~ c.contact_phone)|lower }}">
                        <td>
                            <strong>{{ c.club_name }}</strong>
                            {% if c.pending_date %}
                            <div style="margin-top:3px;">
                                <span class="badge" style="background:#fef3c7; color:#92400e;">⏳ Pending Request: {{ c.pending_date }}</span>
                            </div>
                            {% endif %}
                        </td>
                        <td>
                            {% if c.contact_name %}
                                {{ c.contact_name }}
                            {% else %}
                                <span style="color:#94a3b8; font-style:italic;">Not set</span>
                            {% endif %}
                        </td>
                        <td style="font-size:0.82rem;">
                            {% if c.contact_email %}
                                <div><a href="mailto:{{ c.contact_email }}" class="sec-contact-link">{{ c.contact_email }}</a></div>
                            {% endif %}
                            {% if c.contact_phone %}
                                <div><a href="tel:{{ c.contact_phone }}" class="sec-contact-link">{{ c.contact_phone }}</a></div>
                            {% endif %}
                            {% if not c.contact_email and not c.contact_phone %}
                                <span style="color:#94a3b8;">&mdash;</span>
                            {% endif %}
                        </td>
                        <td style="text-align:right; white-space:nowrap;">
                            <button type="button" class="btn-action btn-primary"
                                data-club="{{ c.club_name }}"
                                data-name="{{ c.contact_name }}"
                                data-email="{{ c.contact_email }}"
                                onclick="openDraftEmailModal(this)"
                                title="Draft fixture invitation email">
                                ✉️ Draft Email
                            </button>
                            <a href="/?view=secretaries" class="btn-action btn-neutral">📇 Directory</a>
                        </td>
                    </tr>
                    {% endfor %}
                </tbody>
            </table>
        </div>
        {% else %}
            <div class="empty-state" style="padding:26px 14px;">
                <div style="font-size:1.8rem; margin-bottom:6px;">🎉</div>
                <div style="font-weight:700; color:#166534;">Every known club has at least one {{ active_season_year }} fixture scheduled!</div>
            </div>
        {% endif %}
    </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 3: RECORD NEW MATCH SCORE             -->
    <!-- ========================================== -->
    {% if active_view == 'record' %}
    {% if is_secretary %}
    <a href="/?view=secretary" class="detail-back-link">&larr; Back to Secretary Mode</a>
    {% endif %}
    <div class="card" style="border-top: 4px solid var(--primary);">
        <div class="card-header">
            <h2 class="card-title">📝 Record New Match Score</h2>
            {% if is_secretary %}
                <span style="font-size: 0.75rem; background: #dcfce7; color: #166534; padding: 3px 10px; border-radius: 12px; font-weight: 700;">🛡️ Authorized via Secretary Mode</span>
            {% else %}
                <span style="font-size: 0.75rem; background: var(--accent-bg); color: #854d0e; padding: 3px 10px; border-radius: 12px; font-weight: 700;">PIN Protected</span>
            {% endif %}
        </div>

        <form method="POST" action="/add" id="scoreForm">
            <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
            {% if prefill.fixture_id %}
                <input type="hidden" name="fixture_id" value="{{ prefill.fixture_id }}">
            {% endif %}
            {% if prefill.calendar_date %}
                <input type="hidden" name="calendar_date" value="{{ prefill.calendar_date }}">
            {% endif %}

            <div class="form-row-2">
                <div>
                    <label for="match_date">Match Date</label>
                    <input type="date" id="match_date" name="match_date" value="{{ prefill.date }}" required>
                </div>
                <div>
                    <label for="opponent">Opposing Team</label>
                    <select id="opponent" name="opponent" required onchange="handleOpponentChange(this)">
                        <option value="" disabled {% if not prefill.opponent %}selected{% endif %}>-- Select Opposing Team --</option>
                        {% for team in opponent_teams %}
                        <option value="{{ team }}" {% if prefill.opponent == team %}selected{% endif %}>{{ team }}</option>
                        {% endfor %}
                        <option value="__other__" {% if prefill.opponent and prefill.opponent not in opponent_teams %}selected{% endif %}>Other (Enter custom name)...</option>
                    </select>
                    <input type="text" id="opponent_custom" name="opponent_custom" value="{% if prefill.opponent and prefill.opponent not in opponent_teams %}{{ prefill.opponent }}{% endif %}" placeholder="Enter club name" style="{% if prefill.opponent and prefill.opponent not in opponent_teams %}display:block;{% else %}display:none;{% endif %} margin-top: -6px; margin-bottom: 14px;">
                </div>
            </div>

            <div class="form-row-2">
                <div>
                    <label>Venue (Home / Away)</label>
                    <div class="option-group">
                        <div class="option-pill">
                            <input type="radio" id="venue_home" name="venue" value="Home" {% if prefill.venue != 'Away' %}checked{% endif %}>
                            <label for="venue_home">🏠 Home</label>
                        </div>
                        <div class="option-pill">
                            <input type="radio" id="venue_away" name="venue" value="Away" {% if prefill.venue == 'Away' %}checked{% endif %}>
                            <label for="venue_away">🚌 Away</label>
                        </div>
                    </div>
                </div>
                <div>
                    <label>Match Competition Type</label>
                    <div class="option-group">
                        <div class="option-pill">
                            <input type="radio" id="type_ncl" name="match_type" value="NCL" {% if prefill.match_type != 'Friendly' %}checked{% endif %}>
                            <label for="type_ncl">🏆 NCL (League)</label>
                        </div>
                        <div class="option-pill">
                            <input type="radio" id="type_friendly" name="match_type" value="Friendly" {% if prefill.match_type == 'Friendly' %}checked{% endif %}>
                            <label for="type_friendly">🤝 Friendly</label>
                        </div>
                    </div>
                </div>
            </div>

            <label>Rink Scores (Northwick BC vs Opponent)</label>
            <div class="rink-entry-header">
                <span>Rink</span>
                <span>Northwick</span>
                <span></span>
                <span>Opponent</span>
            </div>

            <div class="rink-entry-row">
                <span class="rink-entry-label">Rink 1</span>
                <input type="number" id="r1_h" name="r1_h" placeholder="0" min="0" required oninput="updateLiveCalc()">
                <span class="rink-vs">&ndash;</span>
                <input type="number" id="r1_a" name="r1_a" placeholder="0" min="0" required oninput="updateLiveCalc()">
            </div>
            <div class="rink-entry-row">
                <span class="rink-entry-label">Rink 2</span>
                <input type="number" id="r2_h" name="r2_h" placeholder="0" min="0" required oninput="updateLiveCalc()">
                <span class="rink-vs">&ndash;</span>
                <input type="number" id="r2_a" name="r2_a" placeholder="0" min="0" required oninput="updateLiveCalc()">
            </div>
            <div class="rink-entry-row">
                <span class="rink-entry-label">Rink 3</span>
                <input type="number" id="r3_h" name="r3_h" placeholder="0" min="0" required oninput="updateLiveCalc()">
                <span class="rink-vs">&ndash;</span>
                <input type="number" id="r3_a" name="r3_a" placeholder="0" min="0" required oninput="updateLiveCalc()">
            </div>
            <div class="rink-entry-row">
                <span class="rink-entry-label">Rink 4</span>
                <input type="number" id="r4_h" name="r4_h" placeholder="0" min="0" required oninput="updateLiveCalc()">
                <span class="rink-vs">&ndash;</span>
                <input type="number" id="r4_a" name="r4_a" placeholder="0" min="0" required oninput="updateLiveCalc()">
            </div>

            <div class="live-preview" id="livePreview">
                <div><strong>Total Shots:</strong> <span id="previewShots">Northwick 0 &ndash; 0 Opponent</span></div>
                <div><strong>Projected Points:</strong> <span id="previewPoints">Northwick 0 &ndash; 0 Opponent (0/10 pts)</span></div>
            </div>

            {% if not is_secretary %}
            <div class="pin-wrapper">
                <label for="pin">Club Security PIN / Secretary Passcode</label>
                {% if has_club_pin_or_sec %}
                    <div id="recordPinLockoutBanner" class="js-pin-lockout-banner" style="{% if pin_lockout_remaining <= 0 %}display:none;{% endif %} background:#fef2f2; border:1px solid #fecaca; color:#991b1b; border-radius:6px; padding:8px 10px; font-size:0.82rem; margin-bottom:8px;">
                        Too many incorrect PIN entries. Please wait <strong class="js-pin-countdown tabular-nums">{{ pin_lockout_remaining }}</strong>s before trying again.
                    </div>
                    <input type="password" id="pin" name="pin" class="js-pin-input" placeholder="Enter Club PIN or Secretary Passcode" required {% if pin_lockout_remaining > 0 %}disabled{% endif %} style="margin-bottom: 0;">
                {% else %}
                    <p style="font-size:0.82rem; color:#854d0e; margin:4px 0 8px;">No Club PIN or Secretary Passcode configured yet. Set up your Secretary Passcode first:</p>
                    <button type="button" class="btn-action btn-amber" onclick="openModal('secretaryAuthModal')">🔐 Set Up Secretary Passcode</button>
                {% endif %}
            </div>
            {% endif %}

            <button type="submit" id="recordScoreSubmitBtn" class="btn-submit {% if not is_secretary %}js-pin-submit{% endif %}" {% if not is_secretary and pin_lockout_remaining > 0 %}disabled{% endif %}>💾 Save Match Score</button>
        </form>
    </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 4: CLUB FIXTURE SECRETARIES DIRECTORY -->
    <!-- ========================================== -->
    {% if active_view == 'secretaries' %}
        {% if not is_secretary %}
        <div class="card" style="text-align:center; padding:36px 22px;">
            <div style="font-size:2.4rem; margin-bottom:8px;">🔒</div>
            <h2 style="margin:0 0 8px; color:var(--primary); font-size:1.2rem;">Club Fixture Secretaries Directory</h2>
            <p style="font-size:0.88rem; color:var(--muted); max-width:480px; margin:0 auto 18px;">
                To protect secretaries&apos; personal email addresses and phone numbers, the club contacts directory and auto-fill are only accessible in Fixtures Secretary Mode.
            </p>
            <button type="button" class="btn-action btn-primary" style="padding:10px 18px; font-size:0.9rem;" onclick="openModal('secretaryAuthModal')">
                {% if sec_auth.needs_setup %}🔐 Set Up Fixtures Secretary Mode{% else %}🔓 Unlock Fixtures Secretary Mode{% endif %}
            </button>
        </div>
        {% else %}
        <a href="/?view=secretary" class="detail-back-link">&larr; Back to Secretary Mode</a>
        <div class="card" id="secFormCard" style="border-top: 4px solid var(--primary);">
            <div class="card-header">
                <div>
                    <h2 class="card-title" id="secFormTitle">➕ Add Club Fixture Secretary</h2>
                    <div style="font-size:0.8rem; color:var(--muted); margin-top:2px;">
                        Add a new club below, or click any existing club row (or <strong>Edit</strong>) in the directory to edit its details without replacing blank fields.
                    </div>
                </div>
                <button type="button" id="secFormResetBtn" class="btn-action btn-neutral" style="display:none;" onclick="resetSecretaryForm()">
                    + Add New Club
                </button>
            </div>

            <form method="POST" action="/secretaries/save" id="clubSecretaryForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="secretary_id" id="secEditId" value="">

                <div class="form-row-2">
                    <div>
                        <label for="secClubName">Club Name *</label>
                        <input type="text" id="secClubName" name="club_name" list="knownClubsList" placeholder="e.g. Broadway" required maxlength="120">
                    </div>
                    <div>
                        <label for="secContactName">Fixture Secretary Name</label>
                        <input type="text" id="secContactName" name="contact_name" placeholder="Full name" maxlength="120">
                    </div>
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="secContactEmail">Email Address</label>
                        <input type="email" id="secContactEmail" name="contact_email" placeholder="secretary@club.uk" maxlength="160">
                    </div>
                    <div>
                        <label for="secContactPhone">Phone Number</label>
                        <input type="tel" id="secContactPhone" name="contact_phone" maxlength="40">
                    </div>
                </div>

                <label for="secAddress">Club Ground Address (Used for Away Games &amp; Google Maps Link)</label>
                <input type="text" id="secAddress" name="address" placeholder="Street, village/town, postcode" maxlength="300">

                <label for="secNotes">Notes (Optional &mdash; e.g. preferred match days, parking, assistant contact)</label>
                <input type="text" id="secNotes" name="notes" placeholder="Optional club notes..." maxlength="400">

                <button type="submit" class="btn-submit" id="secSubmitBtn">💾 Save Club Secretary</button>
            </form>
        </div>

        <div class="card">
            <div class="card-header">
                <div>
                    <h2 class="card-title">📋 Club Fixture Secretaries ({{ club_secretaries|length }})</h2>
                    <div style="font-size:0.8rem; color:var(--muted); margin-top:2px;">
                        {{ secretaries_filled_count }} of {{ club_secretaries|length }} club(s) have details saved &middot; Click any row or Edit to modify
                    </div>
                </div>
                <input type="search" id="secSearchInput" placeholder="Filter clubs or names..." oninput="filterSecretariesTable(this.value)" style="width:220px; margin-bottom:0; padding:7px 10px; font-size:0.84rem;">
            </div>

            <div class="sec-table-wrap">
                <table class="sec-table" id="secretariesTable">
                    <thead>
                        <tr>
                            <th>Club</th>
                            <th>Fixture Secretary</th>
                            <th>Email</th>
                            <th>Phone</th>
                            <th>Ground Address</th>
                            <th>Notes</th>
                            <th style="text-align:right;">Actions</th>
                        </tr>
                    </thead>
                    <tbody>
                        {% for s in club_secretaries %}
                        <tr class="sec-row" style="cursor:pointer;" onclick="editClubSecretaryFromRow(event, this)" data-search="{{ (s.club_name ~ ' ' ~ s.contact_name ~ ' ' ~ s.contact_email ~ ' ' ~ s.contact_phone ~ ' ' ~ s.address ~ ' ' ~ s.notes)|lower }}">
                            <td><strong>{{ s.club_name }}</strong></td>
                            <td>
                                {% if s.contact_name %}
                                    {{ s.contact_name }}
                                {% else %}
                                    <span style="color:#94a3b8; font-style:italic;">Not set</span>
                                {% endif %}
                            </td>
                            <td>
                                {% if s.contact_email %}
                                    <a href="mailto:{{ s.contact_email }}" class="sec-contact-link">{{ s.contact_email }}</a>
                                {% else %}
                                    <span style="color:#94a3b8;">&mdash;</span>
                                {% endif %}
                            </td>
                            <td>
                                {% if s.contact_phone %}
                                    <a href="tel:{{ s.contact_phone }}" class="sec-contact-link">{{ s.contact_phone }}</a>
                                {% else %}
                                    <span style="color:#94a3b8;">&mdash;</span>
                                {% endif %}
                            </td>
                            <td style="font-size:0.8rem; max-width:220px;">
                                {% if s.address %}
                                    <div>{{ s.address }}</div>
                                    <a href="{{ s.maps_url }}" target="_blank" rel="noopener noreferrer" class="maps-link" style="margin-top:4px;">📍 Google Maps</a>
                                {% else %}
                                    <span style="color:#94a3b8;">&mdash;</span>
                                {% endif %}
                            </td>
                            <td style="font-size:0.8rem; color:var(--muted); max-width:180px;">{{ s.notes or '—' }}</td>
                            <td style="text-align:right; white-space:nowrap;">
                                <button type="button" class="btn-action btn-primary"
                                    data-club="{{ s.club_name }}"
                                    data-name="{{ s.contact_name }}"
                                    data-email="{{ s.contact_email }}"
                                    onclick="openDraftEmailModal(this)"
                                    title="Draft fixture invitation email">
                                    ✉️ Draft Email
                                </button>
                                <button type="button" class="btn-action btn-neutral js-edit-sec-btn"
                                    data-id="{{ s.id }}"
                                    data-club="{{ s.club_name }}"
                                    data-name="{{ s.contact_name }}"
                                    data-email="{{ s.contact_email }}"
                                    data-phone="{{ s.contact_phone }}"
                                    data-address="{{ s.address }}"
                                    data-notes="{{ s.notes }}"
                                    data-next="/?view=secretaries"
                                    onclick="editClubSecretary(this)">
                                    ✏️ Edit
                                </button>
                                <button type="button" class="btn-delete-toggle" onclick="toggleDelete('sec-{{ s.id }}')" title="Remove club">🗑️</button>
                                <form id="delete-form-sec-{{ s.id }}" class="delete-form" method="POST" action="/secretaries/delete/{{ s.id }}" style="justify-content:flex-end;">
                                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                                    <button type="submit" class="btn-delete-confirm">Confirm Remove</button>
                                    <button type="button" class="btn-delete-toggle" onclick="toggleDelete('sec-{{ s.id }}')" style="color:#64748b;">Cancel</button>
                                </form>
                            </td>
                        </tr>
                        {% endfor %}
                    </tbody>
                </table>
            </div>
        </div>
        {% endif %}
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 5: DANGER AREA (SECRETARY ONLY)       -->
    <!-- ========================================== -->
    {% if active_view == 'danger' and is_secretary %}
    <a href="/?view=secretary" class="detail-back-link">&larr; Back to Secretary Mode</a>

    <div class="danger-area-card">
        <div class="card-header" style="border-bottom-color:#fee2e2;">
            <div>
                <h2 class="card-title" style="color:#991b1b;">⚠️ Danger Area</h2>
                <p style="margin:4px 0 0; font-size:0.86rem; color:var(--muted);">
                    Infrequent, high-impact end-of-season actions kept separate from day-to-day fixture management.
                </p>
            </div>
            <span class="badge" style="background:#fee2e2; color:#991b1b; border:1px solid #fecaca;">Secretary Only</span>
        </div>

        <div class="danger-area-banner">
            <strong>Caution:</strong> Actions on this page affect the entire club season. Please double-check before proceeding.
        </div>

        <div style="border:1px solid #e2e8f0; border-radius:10px; padding:16px 18px; background:#f8fafc; display:flex; align-items:flex-start; justify-content:space-between; gap:16px; flex-wrap:wrap;">
            <div style="flex:1; min-width:240px;">
                <h3 style="margin:0 0 6px; font-size:1.05rem; color:var(--text);">
                    📦 End {{ active_season_year }} Season &amp; Open {{ next_season_year }} Calendar
                </h3>
                <p style="margin:0 0 8px; font-size:0.87rem; color:#475569; line-height:1.5;">
                    Archives the current <strong>{{ active_season_year }}</strong> fixture list ({{ fixture_counts.total }} fixture{{ '' if fixture_counts.total == 1 else 's' }}) and active results ({{ active_matches_count }} result{{ '' if active_matches_count == 1 else 's' }}) and opens a fresh, blank <strong>{{ next_season_year }}</strong> calendar.
                </p>
                <p style="margin:0; font-size:0.83rem; color:#166534; font-weight:600;">
                    ✓ All historic fixtures and match results are kept permanently and remain visible in Previous Results.
                </p>
            </div>
            <div style="display:flex; align-items:center;">
                <button type="button" class="btn-action btn-danger" style="padding:11px 18px; font-size:0.9rem;" onclick="openModal('seasonRolloverModal')">
                    🗓️ End {{ active_season_year }} Season
                </button>
            </div>
        </div>
    </div>
    {% endif %}

</div>
{% endif %}

<!-- Quiet Heritage Footer (Matches northwickbowlingclub.uk) -->
<footer class="site-footer">
    <div class="site-footer-inner">
        <div class="site-footer-top">
            <div class="site-footer-brand">
                <div class="site-footer-crest">
                    <img src="/static/club_arms.png" alt="Northwick Coat of Arms">
                </div>
                <div>
                    <p class="font-serif" style="font-size:1.35rem; font-weight:600; color:#ffffff; margin:0; letter-spacing:-0.01em;">
                        Northwick Bowling Club
                    </p>
                    <p class="tabular-nums" style="font-size:0.78rem; color:rgba(229,226,218,0.75); margin:3px 0 0;">
                        Blockley Village, Gloucestershire &middot; GL56 9BB
                    </p>
                </div>
            </div>

            <nav class="site-footer-nav" aria-label="Footer navigation">
                <a href="/?view=fixtures">Fixtures &amp; Results</a>
                <a href="/#news">Club News</a>
                <a href="/#membership">Membership</a>
                <a href="/#location">Find Us</a>
                <button type="button" onclick="openModal('visitorPolicyModal')">Visitor Policy</button>
                {% if not is_secretary %}
                <button type="button" onclick="openModal('secretaryAuthModal')">Secretary Login</button>
                {% else %}
                <a href="/?view=secretary">Secretary</a>
                <a href="/?view=danger" class="footer-danger-link">⚠️ Danger Area</a>
                {% endif %}
            </nav>
        </div>

        <div class="site-footer-bottom">
            <p style="margin:0;">&copy; Northwick Bowling Club. All rights reserved.</p>
            <p class="font-serif" style="font-style:italic; font-size:0.92rem; color:var(--gold); margin:0;">
                Par Ternis Suppar &middot; Registered Charity
            </p>
        </div>
    </div>
</footer>

<!-- ====================================================== -->
<!-- VISITOR POLICY MODAL (Matches northwickbowlingclub.uk) -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="visitorPolicyModal" onclick="backdropClose(event, 'visitorPolicyModal')">
    <div class="modal-box" style="max-width:560px; border-radius:4px;">
        <div class="modal-header" style="background:#ffffff; color:var(--navy); border-bottom:1px solid var(--ivory-border);">
            <div>
                <div style="font-size:0.72rem; font-weight:600; letter-spacing:0.14em; color:var(--ochre); margin-bottom:2px;">Club Rules &middot; Visiting the Green</div>
                <h3 class="font-serif" style="margin:0; font-size:1.75rem; color:var(--navy);">Visitor Policy</h3>
            </div>
            <button type="button" class="modal-close" style="color:var(--ink-muted);" onclick="closeModal('visitorPolicyModal')">&times;</button>
        </div>
        <div class="modal-body" style="background:var(--ivory);">
            <p style="font-size:0.95rem; font-weight:500; color:var(--navy); margin-top:0;">
                Visitors may be introduced to the Club by Members subject to the Rules of the Club:
            </p>
            <ol style="list-style:none; padding:0; margin:16px 0 0; border-top:1px solid var(--ivory-border);">
                <li style="display:flex; gap:14px; padding:12px 0; border-bottom:1px solid var(--ivory-border); font-size:0.9rem; color:#44403C;">
                    <span class="font-serif tabular-nums" style="font-size:1.1rem; font-weight:600; color:var(--ochre);">01</span>
                    <span>Each visitor using the green shall pay &pound;3 per day and must be accompanied by a Full Member.</span>
                </li>
                <li style="display:flex; gap:14px; padding:12px 0; border-bottom:1px solid var(--ivory-border); font-size:0.9rem; color:#44403C;">
                    <span class="font-serif tabular-nums" style="font-size:1.1rem; font-weight:600; color:var(--ochre);">02</span>
                    <span>Visitors must sign the Visitors&rsquo; book.</span>
                </li>
                <li style="display:flex; gap:14px; padding:12px 0; border-bottom:1px solid var(--ivory-border); font-size:0.9rem; color:#44403C;">
                    <span class="font-serif tabular-nums" style="font-size:1.1rem; font-weight:600; color:var(--ochre);">03</span>
                    <span>A member may introduce a visitor twice per year &ndash; the visitor is expected to join the club on the third visit.</span>
                </li>
                <li style="display:flex; gap:14px; padding:12px 0; border-bottom:1px solid var(--ivory-border); font-size:0.9rem; color:#44403C;">
                    <span class="font-serif tabular-nums" style="font-size:1.1rem; font-weight:600; color:var(--ochre);">04</span>
                    <span>Visitors must not pay for any intoxicating liquor served on the premises.</span>
                </li>
            </ol>
            <div style="display:flex; justify-content:space-between; align-items:center; gap:12px; flex-wrap:wrap; margin-top:20px;">
                <a href="/#membership" onclick="closeModal('visitorPolicyModal')" style="font-size:0.88rem; font-weight:500; color:var(--navy); text-decoration:underline; text-underline-offset:4px;">Interested in joining the club?</a>
                <button type="button" class="btn-heritage-primary" onclick="closeModal('visitorPolicyModal')">Close</button>
            </div>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- PHOTO LIGHTBOX MODAL                                   -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="photoLightboxModal" onclick="backdropClose(event, 'photoLightboxModal')">
    <div style="max-width:960px; width:94%; position:relative; text-align:center;">
        <button type="button" onclick="closeModal('photoLightboxModal')" aria-label="Close full-size image" style="position:absolute; top:-42px; right:0; background:rgba(22,25,47,0.85); color:#fff; border:1px solid rgba(255,255,255,0.25); border-radius:3px; padding:6px 12px; font-size:0.85rem; cursor:pointer;">Close &times;</button>
        <img src="/static/green_pavilion.jpeg" alt="Full view of the Northwick Bowling Club green and pavilion in Blockley Village" style="width:100%; max-height:80vh; object-fit:contain; border-radius:3px; display:block;">
        <p class="font-serif" style="font-style:italic; color:#FAF9F6; margin:10px 0 0; font-size:0.98rem;">
            Northwick Bowling Club Green &amp; Pavilion &middot; Blockley, Gloucestershire
        </p>
    </div>
</div>

<!-- ====================================================== -->
<!-- CLUB NEWS ARTICLE READER MODAL                         -->
<!-- ====================================================== -->
{% if active_view == 'home' %}
<script type="application/json" id="clubNewsData">{{ club_news | tojson }}</script>
<div class="modal-backdrop" id="newsArticleModal" onclick="backdropClose(event, 'newsArticleModal')">
    <div class="modal-box" style="max-width:640px; border-radius:4px;">
        <div class="modal-header" style="background:#ffffff; color:var(--navy); border-bottom:1px solid var(--ivory-border);">
            <div style="min-width:0; padding-right:12px;">
                <div id="newsReaderMeta" class="tabular-nums" style="font-size:0.75rem; font-weight:600; letter-spacing:0.08em; color:var(--ochre); margin-bottom:4px;"></div>
                <h3 id="newsReaderTitle" class="font-serif" style="margin:0; font-size:1.85rem; line-height:1.15; color:var(--navy);"></h3>
            </div>
            <button type="button" class="modal-close" style="color:var(--ink-muted);" onclick="closeModal('newsArticleModal')">&times;</button>
        </div>
        <div class="modal-body" style="background:var(--ivory);">
            <div id="newsReaderBody" class="nbc-article-body"></div>
            <div style="display:flex; justify-content:space-between; align-items:center; gap:12px; flex-wrap:wrap; margin-top:24px; padding-top:16px; border-top:1px solid var(--ivory-border);">
                <span id="newsReaderAuthor" style="font-size:0.82rem; color:var(--ink-muted);"></span>
                <div style="display:flex; align-items:center; gap:10px;">
                    {% if is_secretary %}
                    <button type="button" id="newsReaderEditBtn" class="btn-heritage-outline">Edit Article</button>
                    {% endif %}
                    <button type="button" class="btn-heritage-primary" onclick="closeModal('newsArticleModal')">Close</button>
                </div>
            </div>
        </div>
    </div>
</div>
{% endif %}

{% if is_secretary %}
<!-- ====================================================== -->
<!-- SECRETARY CLUB NEWS EDITOR MODAL                       -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="newsEditorModal">
    <div class="modal-box" style="max-width:620px; border-radius:4px;">
        <div class="modal-header" style="background:#ffffff; color:var(--navy); border-bottom:1px solid var(--ivory-border);">
            <div>
                <div style="font-size:0.72rem; font-weight:600; letter-spacing:0.12em; color:var(--ochre); margin-bottom:2px;">Secretary Mode &middot; Club News</div>
                <h3 id="newsEditorHeading" class="font-serif" style="margin:0; font-size:1.7rem; color:var(--navy);">Publish Club News</h3>
            </div>
            <button type="button" class="modal-close" style="color:var(--ink-muted);" onclick="closeModal('newsEditorModal')">&times;</button>
        </div>
        <div class="modal-body" style="background:var(--ivory);">
            <form method="POST" action="/news/save" id="newsEditorForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="next_url" value="/#news">
                <input type="hidden" name="news_id" id="newsEditId" value="">

                <label for="newsEditTitle">Headline *</label>
                <input type="text" id="newsEditTitle" name="title" placeholder="e.g. Green Opening Day &amp; Roll-Up — Saturday 25 April" required maxlength="160">

                <div class="form-row-2">
                    <div>
                        <label for="newsEditCategory">Category</label>
                        <select id="newsEditCategory" name="category">
                            {% for cat in news_categories %}
                            <option value="{{ cat }}">{{ cat }}</option>
                            {% endfor %}
                        </select>
                    </div>
                    <div>
                        <label for="newsEditDate">Publication Date *</label>
                        <input type="date" id="newsEditDate" name="published_date" value="{{ today_iso }}" required>
                    </div>
                </div>

                <label for="newsEditAuthor">Author / Signed By</label>
                <input type="text" id="newsEditAuthor" name="author" value="Club Secretary" placeholder="Club Secretary" maxlength="80">

                <label for="newsEditSummary">Short Summary <span style="font-weight:400; color:var(--ink-muted);">(optional — shown on homepage card; auto-generated if blank)</span></label>
                <input type="text" id="newsEditSummary" name="summary" placeholder="One or two sentences summarising this update…" maxlength="320">

                <label for="newsEditBody">Article Text *</label>
                <textarea id="newsEditBody" name="body" rows="7" placeholder="Write your announcement, match report, or green update here. Blank lines create new paragraphs." required maxlength="8000" style="width:100%; resize:vertical; font-family:inherit;"></textarea>

                <label style="display:flex; align-items:center; gap:8px; margin-top:12px; cursor:pointer; font-weight:500;">
                    <input type="checkbox" id="newsEditPinned" name="is_pinned" value="1" style="width:auto; margin:0;">
                    <span>Pin to top of Latest Club News</span>
                </label>

                <div style="display:flex; justify-content:flex-end; gap:10px; flex-wrap:wrap; margin-top:20px; padding-top:14px; border-top:1px solid var(--ivory-border);">
                    <button type="button" class="btn-heritage-outline" onclick="closeModal('newsEditorModal')">Cancel</button>
                    <button type="submit" id="newsEditorSubmitBtn" class="btn-heritage-primary">Publish News</button>
                </div>
            </form>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- SECRETARY PRIVATE 2027 CALENDAR INVITE LINK MODAL      -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="inviteShareModal" onclick="backdropClose(event, 'inviteShareModal')">
    <div class="modal-box" style="max-width:540px;">
        <div class="modal-header">
            <h3>🔗 Private {{ active_season_year }} Calendar Invite Link</h3>
            <button type="button" class="modal-close" onclick="closeModal('inviteShareModal')">&times;</button>
        </div>
        <div class="modal-body">
            <p style="font-size:0.88rem; color:var(--muted); margin-top:0;">
                Share this private link with visiting Fixtures Secretaries so they can view {{ active_season_year }} availability and propose fixture dates. Anyone without this link (or Secretary login) receives a <strong>404 Not Found</strong> page and cannot discover the calendar.
            </p>

            <label for="calendarInviteUrlInput">Secret Visiting Secretary Link</label>
            <div class="invite-url-row">
                <input type="text" id="calendarInviteUrlInput" class="invite-url-input" value="{{ calendar_invite_url }}" readonly onclick="this.select()">
                <button type="button" class="btn-action btn-primary" onclick="copyInviteLink(this)">📋 Copy Link</button>
            </div>

            <div style="margin-top:16px; padding-top:14px; border-top:1px dashed var(--border); display:flex; align-items:center; justify-content:space-between; gap:10px; flex-wrap:wrap;">
                {% if calendar_invite_source == 'env' %}
                <span style="font-size:0.78rem; color:var(--muted);">Managed by <code>CALENDAR_SHARE_TOKEN</code> environment variable.</span>
                {% else %}
                <form method="POST" action="/secretary/invite/rotate" style="margin:0;">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <button type="submit" class="btn-action btn-secondary">🔄 Rotate Invite Link (Revoke Old)</button>
                </form>
                {% endif %}
                <button type="button" class="btn-action btn-neutral" onclick="closeModal('inviteShareModal')">Close</button>
            </div>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- MODAL 0B: END SEASON & ROLL OVER TO NEXT YEAR          -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="seasonRolloverModal">
    <div class="modal-box" style="max-width:520px;">
        <div class="modal-header">
            <h3>📦 End {{ active_season_year }} Season &amp; Start {{ next_season_year }}</h3>
            <button type="button" class="modal-close" onclick="closeModal('seasonRolloverModal')">&times;</button>
        </div>
        <div class="modal-body">
            <p style="font-size:0.9rem; color:var(--text); margin-top:0;">
                Ready to wrap up the <strong>{{ active_season_year }}</strong> season and prepare for <strong>{{ next_season_year }}</strong>?
            </p>
            <div style="background:#f8fafc; border:1px solid var(--border); border-left:4px solid var(--primary); border-radius:8px; padding:12px 14px; margin-bottom:14px; font-size:0.86rem; color:#334155;">
                <div style="margin-bottom:6px;"><strong>What happens when you roll over:</strong></div>
                <ul style="margin:0; padding-left:18px; line-height:1.55;">
                    <li>Hides the current <strong>{{ active_season_year }}</strong> fixture list ({{ fixture_counts.total }} fixture{{ '' if fixture_counts.total == 1 else 's' }}) and active results ({{ active_matches_count }} result{{ '' if active_matches_count == 1 else 's' }}) from the live season views.</li>
                    <li><strong>Keeps all historic fixtures and match results permanently</strong> &mdash; every past result will continue to appear in the <strong>Previous Results</strong> section on each fixture page and under Archived Season Results.</li>
                    <li>Opens a fresh, blank <strong>{{ next_season_year }} Calendar</strong> ready for booking new fixtures.</li>
                    <li>Preserves all club Fixture Secretary contacts and ground addresses.</li>
                </ul>
            </div>

            <form method="POST" action="/secretary/season/rollover" id="seasonRolloverForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="confirm_year" value="{{ active_season_year }}">

                <label style="display:flex; align-items:flex-start; gap:10px; font-size:0.86rem; font-weight:600; color:var(--text); background:#fefce8; border:1px solid #fde68a; border-radius:8px; padding:10px 12px; margin-bottom:16px; cursor:pointer;">
                    <input type="checkbox" id="confirmRolloverCheck" name="confirm_rollover" value="1" required style="width:auto; margin:3px 0 0;" onchange="document.getElementById('confirmRolloverSubmitBtn').disabled = !this.checked;">
                    <span>I want to archive the {{ active_season_year }} season (keeping all results for Previous Results) and switch to a blank {{ next_season_year }} calendar.</span>
                </label>

                <div style="display:flex; gap:10px; align-items:center; flex-wrap:wrap;">
                    <button type="submit" id="confirmRolloverSubmitBtn" class="btn-submit" style="flex:1;" disabled>📦 Archive {{ active_season_year }} &amp; Open {{ next_season_year }} Calendar</button>
                    <button type="button" class="btn-action btn-neutral" style="padding:12px 16px;" onclick="closeModal('seasonRolloverModal')">Cancel</button>
                </div>
            </form>
        </div>
    </div>
</div>
{% endif %}

{% if can_access_calendar %}
<!-- ====================================================== -->
<!-- MODAL 1: VISITING CLUB FIXTURE REQUEST                 -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="requestModal">
    <div class="modal-box">
        <div class="modal-header">
            <h3>📩 Propose a {{ active_season_year }} Fixture</h3>
            <button type="button" class="modal-close" onclick="closeModal('requestModal')">&times;</button>
        </div>
        <div class="modal-body">
            <div class="modal-date-banner">
                <span id="reqModalPrettyDate">Selected Date</span>
            </div>
            <form method="POST" action="/calendar/request">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="slot_date" id="reqSlotDate">

                <label for="reqClubSelect" id="reqClubLabel">Opposing Club Name *</label>
                <select id="reqClubSelect" name="visiting_club" required onchange="handleReqClubSelect()">
                    <option value="" disabled selected>-- Select Opposing Club --</option>
                    {% for t in known_clubs %}
                    <option value="{{ t }}">{{ t }}</option>
                    {% endfor %}
                    <option value="__other__">Other (Enter club name)...</option>
                </select>
                <input type="text" id="reqClubCustom" name="visiting_club_custom" placeholder="Enter opposing club name" maxlength="120" style="display:none; margin-top:-4px;" oninput="autoPopulateSecretary(this.value)" onchange="autoPopulateSecretary(this.value)">
                <div id="reqAutoFillHint" class="autofill-hint"></div>
                <div id="reqSavedAddressBox" style="display:none; background:#eff6ff; border:1px solid #bfdbfe; border-left:4px solid #1d4ed8; border-radius:8px; padding:8px 10px; margin:-4px 0 12px; font-size:0.83rem; color:#1e3a8a;"></div>
                <datalist id="knownClubsList">
                    {% for t in known_clubs %}
                    <option value="{{ t }}"></option>
                    {% endfor %}
                </datalist>

                <div class="form-row-2">
                    <div>
                        <label for="reqVenue">Venue *</label>
                        <select id="reqVenue" name="preferred_venue" required onchange="toggleAwayAddressField('reqVenue', 'reqAddressWrap')">
                            <option value="Home">At Northwick (Home for Northwick)</option>
                            <option value="Away">At Opposing Club (Away for Northwick)</option>
                        </select>
                    </div>
                    <div>
                        <label for="reqFormat">Competition *</label>
                        <select id="reqFormat" name="competition" required onchange="toggleReqClubEventMode()">
                            <option value="NCL" selected>NCL</option>
                            <option value="Friendly">Friendly</option>
                            <option value="Club Event">Club Event</option>
                        </select>
                    </div>
                </div>

                <div id="reqSecDetailsPanel" class="sec-details-panel">
                    <div class="sec-details-panel-title">📇 Fixture Secretary Details</div>
                    <div class="sec-details-panel-note">Details already on file are shown below and locked. You may fill in any blank fields.</div>

                    <label for="reqContactName">Fixture Secretary Name <span id="reqContactNameLock" class="field-lock-tag" style="display:none;">On file</span></label>
                    <input type="text" id="reqContactName" name="contact_name" placeholder="Full name" maxlength="120" oninput="if(!this.readOnly) this.dataset.autofilled='0'">

                    <div class="form-row-2">
                        <div>
                            <label for="reqContactEmail">Secretary Email <span id="reqContactEmailLock" class="field-lock-tag" style="display:none;">On file</span></label>
                            <input type="email" id="reqContactEmail" name="contact_email" placeholder="secretary@club.uk" maxlength="160" oninput="if(!this.readOnly) this.dataset.autofilled='0'">
                        </div>
                        <div>
                            <label for="reqContactPhone">Secretary Phone <span id="reqContactPhoneLock" class="field-lock-tag" style="display:none;">On file</span></label>
                            <input type="tel" id="reqContactPhone" name="contact_phone" placeholder="Phone / mobile number" maxlength="40" oninput="if(!this.readOnly) this.dataset.autofilled='0'">
                        </div>
                    </div>

                    <div id="reqAddressWrap" style="display:none;">
                        <label for="reqAddress">Away Ground Address <span id="reqAddressLock" class="field-lock-tag" style="display:none;">On file</span></label>
                        <input type="text" id="reqAddress" name="venue_address" placeholder="Club address or postcode" maxlength="300" oninput="if(!this.readOnly) this.dataset.autofilled='0'">
                    </div>
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="reqTime">Proposed Start Time</label>
                        <input type="time" id="reqTime" name="proposed_time" value="18:30">
                    </div>
                    <div id="reqBowlingFormatWrap">
                        <label for="reqBowlingFormat">Bowling Format</label>
                        <select id="reqBowlingFormat" name="bowling_format">
                            {% for bf in bowling_formats %}
                            <option value="{{ bf }}" {% if bf == default_bowling_format %}selected{% endif %}>{{ bf }}</option>
                            {% endfor %}
                        </select>
                    </div>
                </div>

                <label for="reqNotes">Notes</label>
                <textarea id="reqNotes" name="notes" rows="3" maxlength="800">{{ default_fixture_notes }}</textarea>

                <div style="display:flex; gap:10px; align-items:center; flex-wrap:wrap;">
                    <button type="submit" class="btn-submit" style="flex:1;">📨 Submit Fixture Request</button>
                    <button type="button" class="btn-action btn-secondary" style="padding:12px 16px;" onclick="closeModal('requestModal')">Cancel</button>
                </div>
            </form>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- MODAL 1B: ADD ANOTHER SEASON DATE (MON/WED/FRI/SAT)    -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="addDateModal">
    <div class="modal-box" style="max-width:460px;">
        <div class="modal-header">
            <h3>📅 Add Another {{ active_season_year }} Date</h3>
            <button type="button" class="modal-close" onclick="closeModal('addDateModal')">&times;</button>
        </div>
        <div class="modal-body">
            <p style="font-size:0.88rem; color:var(--muted); margin-top:0;">
                Regular match days are Tuesdays, Thursdays, and Sundays. Pick any other date between <strong>{{ season_range_long }}</strong> to add it to the calendar.
            </p>
            <div id="addDateError" style="display:none; background:#fef2f2; color:#991b1b; border:1px solid #fecaca; border-radius:8px; padding:8px 10px; font-size:0.84rem; font-weight:600; margin-bottom:10px;"></div>

            <form method="POST" action="/calendar/add_date" id="addDateForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">

                <label for="addExtraDateInput">Choose a {{ active_season_year }} Date *</label>
                <input type="date" id="addExtraDateInput" name="slot_date" min="{{ season_start_iso }}" max="{{ season_end_iso }}" required>

                {% if is_secretary %}
                    <div style="display:flex; gap:10px; align-items:center;">
                        <button type="submit" class="btn-submit" style="flex:1;">✅ Add Date to Calendar</button>
                        <button type="button" class="btn-action btn-secondary" style="padding:12px 16px;" onclick="closeModal('addDateModal')">Cancel</button>
                    </div>
                {% else %}
                    <button type="button" class="btn-submit" style="margin-bottom:12px;" onclick="requestOnPickedDate()">
                        📨 Request Fixture on This Date
                    </button>

                    <div style="border-top:1px dashed var(--border); padding-top:12px; margin-top:4px;">
                        <div style="font-size:0.82rem; font-weight:700; color:var(--muted); margin-bottom:8px;">
                            Or (Club Secretary / PIN) show this date on the calendar as Available:
                        </div>
                        <div class="pin-wrapper" style="margin-top:0; margin-bottom:10px;">
                            <label for="addDatePin">Club PIN / Secretary Passcode</label>
                            <input type="password" id="addDatePin" name="pin" placeholder="Enter PIN to add date" required style="margin-bottom:0;">
                        </div>
                        <div style="display:flex; gap:8px; align-items:center;">
                            <button type="submit" class="btn-action btn-secondary" style="flex:1; justify-content:center; padding:10px;">
                                + Add Date as Available
                            </button>
                            <button type="button" class="btn-action btn-neutral" style="padding:10px 14px;" onclick="closeModal('addDateModal')">Cancel</button>
                        </div>
                    </div>
                {% endif %}
            </form>
        </div>
    </div>
</div>
{% endif %}

<!-- ====================================================== -->
<!-- MODAL 2: SECRETARY LOGIN / FIRST-RUN SETUP             -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="secretaryAuthModal">
    <div class="modal-box" style="max-width:440px;">
        <div class="modal-header">
            <h3>{% if sec_auth.needs_setup %}🔐 Set Up Fixtures Secretary Mode{% else %}🔒 Fixtures Secretary Sign In{% endif %}</h3>
            <button type="button" class="modal-close" onclick="closeModal('secretaryAuthModal')">&times;</button>
        </div>
        <div class="modal-body">
            {% if sec_auth.needs_setup %}
                <p style="font-size:0.86rem; color:var(--muted); margin-top:0;">
                    No <code>FIXTURES_ADMIN_PASSWORD</code> or <code>FIXTURES_ADMIN_PIN</code> environment variable is set yet. Create your Fixtures Secretary passcode below (stored securely hashed in SQLite; setting the environment variable later overrides it).
                </p>
                <form method="POST" action="/secretary/setup">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <label for="setupPass">Choose Secretary Passcode / PIN (min 4 chars)</label>
                    <input type="password" id="setupPass" name="passcode" minlength="4" required autocomplete="new-password">

                    <label for="setupPassConfirm">Confirm Passcode / PIN</label>
                    <input type="password" id="setupPassConfirm" name="confirm_passcode" minlength="4" required autocomplete="new-password">

                    <div style="display:flex; gap:10px; align-items:center;">
                        <button type="submit" class="btn-submit" style="flex:1;">🔐 Claim &amp; Unlock Secretary Mode</button>
                        <button type="button" class="btn-action btn-secondary" style="padding:12px 14px;" onclick="closeModal('secretaryAuthModal')">Cancel</button>
                    </div>
                </form>
            {% else %}
                <p style="font-size:0.86rem; color:var(--muted); margin-top:0;">
                    Enter your Fixtures Secretary password or PIN to manage {{ active_season_year }} dates, approve visiting club requests, and edit confirmed fixtures.
                </p>
                <div id="secPinLockoutBanner" class="js-pin-lockout-banner" style="{% if pin_lockout_remaining <= 0 %}display:none;{% endif %} background:#fef2f2; border:1px solid #fecaca; color:#991b1b; border-radius:6px; padding:10px 12px; font-size:0.84rem; margin-bottom:12px;">
                    Too many incorrect PIN entries. Please wait <strong id="secPinCountdown" class="js-pin-countdown tabular-nums">{{ pin_lockout_remaining }}</strong>s before trying again.
                </div>
                <form method="POST" action="/secretary/login">
                    <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                    <input type="hidden" name="next_view" value="{{ active_view }}">
                    <label for="secPassInput">Secretary Password / PIN</label>
                    <input type="password" id="secPassInput" name="passcode" class="js-pin-input" placeholder="Enter password or PIN" required autocomplete="current-password" {% if pin_lockout_remaining > 0 %}disabled{% endif %}>
                    <div style="display:flex; gap:10px; align-items:center;">
                        <button type="submit" id="secLoginSubmitBtn" class="btn-submit js-pin-submit" style="flex:1;" {% if pin_lockout_remaining > 0 %}disabled{% endif %}>🔓 Unlock Secretary Mode</button>
                        <button type="button" class="btn-action btn-secondary" style="padding:12px 14px;" onclick="closeModal('secretaryAuthModal')">Cancel</button>
                    </div>
                </form>
            {% endif %}
        </div>
    </div>
</div>

{% if is_secretary %}
<!-- ====================================================== -->
<!-- MODAL 2B: EDIT SECRETARY / TEAM DETAILS RECORD         -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="editSecretaryModal">
    <div class="modal-box" style="max-width:580px;">
        <div class="modal-header">
            <div>
                <h3 style="margin:0;">✏️ Edit Secretary Record</h3>
                <div id="modalSecSubtitle" style="font-size:0.78rem; opacity:0.88; margin-top:2px;"></div>
            </div>
            <button type="button" class="modal-close" onclick="closeModal('editSecretaryModal')">&times;</button>
        </div>
        <div class="modal-body">
            <form method="POST" action="/secretaries/save" id="editSecretaryModalForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="secretary_id" id="modalSecEditId" value="">
                <input type="hidden" name="next_url" id="modalSecEditNextUrl" value="/?view=secretaries">

                <div class="form-row-2">
                    <div>
                        <label for="modalSecClubName">Club / Team Name *</label>
                        <input type="text" id="modalSecClubName" name="club_name" required maxlength="120">
                    </div>
                    <div>
                        <label for="modalSecContactName">Fixture Secretary Name</label>
                        <input type="text" id="modalSecContactName" name="contact_name" placeholder="Full name" maxlength="120">
                    </div>
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="modalSecContactEmail">Email Address</label>
                        <input type="email" id="modalSecContactEmail" name="contact_email" placeholder="secretary@club.uk" maxlength="160">
                    </div>
                    <div>
                        <label for="modalSecContactPhone">Phone Number</label>
                        <input type="tel" id="modalSecContactPhone" name="contact_phone" placeholder="Phone / mobile number" maxlength="40">
                    </div>
                </div>

                <label for="modalSecAddress">Club Ground Address (Used for Away Games &amp; Google Maps Link)</label>
                <input type="text" id="modalSecAddress" name="address" placeholder="Street, village/town, postcode" maxlength="300">

                <label for="modalSecNotes">Notes</label>
                <input type="text" id="modalSecNotes" name="notes" placeholder="Preferred match days, parking, assistant contact..." maxlength="400">

                <div style="display:flex; justify-content:space-between; align-items:center; gap:10px; flex-wrap:wrap; margin-top:16px; padding-top:12px; border-top:1px solid var(--border);">
                    <button type="button" class="btn-action btn-secondary" onclick="openDraftEmailFromEditModal()">✉️ Draft Email</button>
                    <div style="display:flex; gap:10px; flex-wrap:wrap;">
                        <button type="button" class="btn-action btn-neutral" onclick="closeModal('editSecretaryModal')">Cancel</button>
                        <button type="submit" class="btn-submit" style="width:auto; padding:10px 20px;">💾 Save Changes</button>
                    </div>
                </div>
            </form>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- MODAL 2C: DRAFT FIXTURE INVITATION EMAIL               -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="draftEmailModal">
    <div class="modal-box" style="max-width:600px;">
        <div class="modal-header">
            <div>
                <h3 id="draftEmailModalTitle" style="margin:0;">✉️ Draft Fixture Email</h3>
                <div id="draftEmailSubtitle" style="font-size:0.78rem; opacity:0.88; margin-top:2px;"></div>
            </div>
            <button type="button" class="modal-close" onclick="closeModal('draftEmailModal')">&times;</button>
        </div>
        <div class="modal-body">
            <div class="form-row-2">
                <div>
                    <label for="draftEmailTo">To</label>
                    <div style="display:flex; gap:6px; align-items:center; margin-bottom:12px;">
                        <input type="email" id="draftEmailTo" placeholder="secretary@club.uk" style="margin-bottom:0;" oninput="syncDraftEmailMailto()">
                        <button type="button" class="btn-action btn-neutral" style="padding:8px 10px; white-space:nowrap;" onclick="copyTextValue(document.getElementById('draftEmailTo').value, this)">Copy</button>
                    </div>
                </div>
                <div>
                    <label for="draftEmailSubject">Subject</label>
                    <div style="display:flex; gap:6px; align-items:center; margin-bottom:12px;">
                        <input type="text" id="draftEmailSubject" style="margin-bottom:0;" oninput="syncDraftEmailMailto()">
                        <button type="button" class="btn-action btn-neutral" style="padding:8px 10px; white-space:nowrap;" onclick="copyTextValue(document.getElementById('draftEmailSubject').value, this)">Copy</button>
                    </div>
                </div>
            </div>

            <label for="draftEmailBody">Email Message</label>
            <textarea id="draftEmailBody" rows="12" style="font-family:inherit; line-height:1.5; background:#f8fafc;" oninput="syncDraftEmailMailto()"></textarea>

            <div style="display:flex; gap:10px; flex-wrap:wrap; align-items:center; justify-content:space-between; margin-top:4px;">
                <div style="display:flex; gap:10px; flex-wrap:wrap; align-items:center;">
                    <a id="draftEmailMailtoLink" href="mailto:" class="btn-action btn-primary" style="padding:10px 16px;">📧 Open in Email App</a>
                    <button type="button" class="btn-action btn-secondary" style="padding:10px 16px;" onclick="copyDraftEmailBody(this)">📋 Copy Email Text</button>
                    <span id="draftEmailCopyFeedback" style="font-size:0.82rem; font-weight:700; color:#166534;"></span>
                </div>
                <button type="button" class="btn-action btn-neutral" style="padding:10px 14px;" onclick="closeModal('draftEmailModal')">Close</button>
            </div>
        </div>
    </div>
</div>
{% endif %}

<!-- ====================================================== -->
<!-- MODAL 3: SECRETARY EDIT SLOT MODAL                     -->
<!-- ====================================================== -->
{% if is_secretary %}
<div class="modal-backdrop" id="editSlotModal">
    <div class="modal-box">
        <div class="modal-header">
            <h3>✏️ Manage {{ active_season_year }} Calendar Slot</h3>
            <button type="button" class="modal-close" onclick="closeModal('editSlotModal')">&times;</button>
        </div>
        <div class="modal-body">
            <div class="modal-date-banner">
                <span id="editModalPrettyDate">Date</span>
            </div>
            <form method="POST" action="/calendar/slot/update" id="editSlotForm">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">
                <input type="hidden" name="slot_date" id="editSlotDate">
                <input type="hidden" name="action" id="editSlotAction" value="save">

                <div class="form-row-2">
                    <div>
                        <label for="editState">Slot State</label>
                        <select id="editState" name="state" onchange="updateEditModalVisibility()">
                            {% for st in slot_states if st != 'Club Event' %}
                            <option value="{{ st }}">{{ st }}</option>
                            {% endfor %}
                        </select>
                    </div>
                    <div id="editVenuePrefWrap">
                        <label for="editVenuePref">Venue Preference (when Available)</label>
                        <select id="editVenuePref" name="venue_preference">
                            {% for vp in venue_preferences %}
                            <option value="{{ vp }}">{{ vp }}</option>
                            {% endfor %}
                        </select>
                    </div>
                </div>

                <!-- Confirmed / Match Fields -->
                <div id="editConfirmedFields">
                    <div class="form-row-2">
                        <div>
                            <label for="editOpponentSelect" id="editOpponentLabel">Opposing Club Name</label>
                            <select id="editOpponentSelect" name="opponent" onchange="handleEditOpponentSelect()">
                                <option value="">-- Select Opposing Club --</option>
                                {% for t in known_clubs %}
                                <option value="{{ t }}">{{ t }}</option>
                                {% endfor %}
                                <option value="__other__">Other (Enter club name)...</option>
                            </select>
                            <input type="text" id="editOpponentCustom" name="opponent_custom" placeholder="Enter club name" maxlength="120" style="display:none; margin-top:-4px;" oninput="updateEditSecretaryHint(this.value)" onchange="updateEditSecretaryHint(this.value)">
                        </div>
                        <div id="editVenueWrap">
                            <label for="editVenue">Venue (Home / Away)</label>
                            <select id="editVenue" name="venue" onchange="toggleAwayAddressField('editVenue', 'editAddressWrap')">
                                <option value="Home">🏠 Home (Northwick)</option>
                                <option value="Away">🚌 Away</option>
                            </select>
                        </div>
                    </div>
                    <div id="editAddressWrap" style="display:none;">
                        <label for="editAddress">Away Ground Address (Links to Google Maps)</label>
                        <input type="text" id="editAddress" name="venue_address" placeholder="Club address or postcode" maxlength="300" oninput="this.dataset.autofilled='0'">
                    </div>
                    <div class="form-row-2">
                        <div>
                            <label for="editMatchType">Competition Type</label>
                            <select id="editMatchType" name="match_type" onchange="updateEditModalVisibility()">
                                <option value="Friendly">🤝 Friendly</option>
                                <option value="NCL">🏆 NCL League</option>
                                <option value="Club Event">🏅 Club Event</option>
                            </select>
                        </div>
                        <div id="editBowlingFormatWrap">
                            <label for="editBowlingFormat">Bowling Format</label>
                            <select id="editBowlingFormat" name="bowling_format">
                                {% for bf in bowling_formats %}
                                <option value="{{ bf }}" {% if bf == default_bowling_format %}selected{% endif %}>{{ bf }}</option>
                                {% endfor %}
                            </select>
                        </div>
                    </div>
                    <div id="editSecRefHint" class="autofill-hint" style="margin-top:0;"></div>
                </div>

                <!-- Blocked Title -->
                <div id="editBlockedFields">
                    <label for="editEventTitle" id="editEventTitleLabel">Block Reason / Title</label>
                    <input type="text" id="editEventTitle" name="event_title" placeholder="e.g. Green Maintenance, Private Function" maxlength="120">
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="editTime">Start Time</label>
                        <input type="time" id="editTime" name="start_time">
                    </div>
                    <div>
                        <label for="editPublicNotes">Public Notes (visible to visitors)</label>
                        <input type="text" id="editPublicNotes" name="public_notes" placeholder="e.g. Whites, tea provided" maxlength="500">
                    </div>
                </div>

                <label for="editInternalNotes">Internal Secretary Notes (private)</label>
                <textarea id="editInternalNotes" name="internal_notes" rows="2" placeholder="Contact details, captain notes, green booking info..." maxlength="800"></textarea>

                <div id="deleteBookingConfirmBar" style="display:none; margin-bottom:12px; padding:10px 12px; background:#fef2f2; border:1px solid #fecaca; border-radius:8px; align-items:center; justify-content:space-between; gap:10px; flex-wrap:wrap;">
                    <span style="font-size:0.84rem; color:#991b1b; font-weight:600;">Delete this booking and reopen the date as Available?</span>
                    <div style="display:flex; gap:8px;">
                        <button type="button" class="btn-action btn-neutral" onclick="toggleDeleteBookingConfirm(false)">Keep</button>
                        <button type="submit" class="btn-action btn-danger" onclick="document.getElementById('editSlotAction').value='delete_booking'">Confirm Delete Booking</button>
                    </div>
                </div>

                <div style="display:flex; gap:10px; flex-wrap:wrap;">
                    <button type="submit" class="btn-submit" style="flex:1;" onclick="document.getElementById('editSlotAction').value='save'">💾 Save Slot Changes</button>
                    <button type="button" id="deleteBookingBtn" class="btn-action btn-danger" style="padding:12px 16px;" onclick="toggleDeleteBookingConfirm(true)">🗑️ Delete Booking</button>
                    <button type="submit" id="hideExtraDateBtn" class="btn-action btn-secondary" style="padding:12px 14px; display:none;" onclick="document.getElementById('editSlotAction').value='hide_date'">Hide Extra Date</button>
                    <button type="button" class="btn-action btn-neutral" style="padding:12px 14px;" onclick="closeModal('editSlotModal')">Cancel</button>
                </div>
            </form>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- MODAL 4: APPROVE PENDING REQUEST MODAL                 -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="approveModal">
    <div class="modal-box">
        <div class="modal-header">
            <h3>✅ Approve Fixture Request</h3>
            <button type="button" class="modal-close" onclick="closeModal('approveModal')">&times;</button>
        </div>
        <div class="modal-body">
            <div class="modal-date-banner">
                <span id="appPrettyDate">Date</span>
                <span class="badge badge-target">Pending Review</span>
            </div>
            <div id="appContactBox" style="background:#f8fafc; border:1px solid var(--border); border-radius:8px; padding:10px 12px; font-size:0.82rem; margin-bottom:14px;"></div>

            <form method="POST" id="approveForm" action="">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">

                <div class="form-row-2">
                    <div>
                        <label for="appOpponent">Confirmed Opponent / Event</label>
                        <input type="text" id="appOpponent" name="opponent" required maxlength="120">
                    </div>
                    <div>
                        <label for="appVenue">Confirmed Venue</label>
                        <select id="appVenue" name="venue" onchange="toggleAwayAddressField('appVenue', 'appAddressWrap')">
                            <option value="Home">🏠 Home (Northwick)</option>
                            <option value="Away">🚌 Away</option>
                        </select>
                    </div>
                </div>

                <div id="appAddressWrap" style="display:none;">
                    <label for="appAddress">Away Ground Address (Links to Google Maps)</label>
                    <input type="text" id="appAddress" name="venue_address" placeholder="Club address or postcode" maxlength="300">
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="appMatchType">Competition Type</label>
                        <select id="appMatchType" name="match_type" onchange="toggleApproveMatchType()">
                            <option value="Friendly">🤝 Friendly</option>
                            <option value="NCL">🏆 NCL League</option>
                            <option value="Club Event">🏅 Club Event</option>
                        </select>
                    </div>
                    <div id="appBowlingFormatWrap">
                        <label for="appBowlingFormat">Bowling Format</label>
                        <select id="appBowlingFormat" name="bowling_format">
                            {% for bf in bowling_formats %}
                            <option value="{{ bf }}" {% if bf == default_bowling_format %}selected{% endif %}>{{ bf }}</option>
                            {% endfor %}
                        </select>
                    </div>
                </div>

                <div class="form-row-2">
                    <div>
                        <label for="appTime">Start Time</label>
                        <input type="time" id="appTime" name="start_time">
                    </div>
                    <div>
                        <label for="appPublicNotes">Public Notes</label>
                        <input type="text" id="appPublicNotes" name="public_notes" placeholder="e.g. Dress code, teas" maxlength="500">
                    </div>
                </div>

                <label for="appInternalNotes">Internal Secretary Notes</label>
                <textarea id="appInternalNotes" name="internal_notes" rows="2" maxlength="800"></textarea>

                <label style="display:flex; align-items:center; gap:8px; font-weight:600; font-size:0.84rem; margin-bottom:14px; cursor:pointer;">
                    <input type="checkbox" name="save_secretary" value="1" checked style="width:auto; margin:0;">
                    <span>Save / update opposing club details in Team Details (ignored for Club Events)</span>
                </label>

                <div style="display:flex; gap:10px; align-items:center; flex-wrap:wrap;">
                    <button type="submit" class="btn-submit" style="flex:1;">✅ Approve &amp; Lock In</button>
                    <button type="button" class="btn-action btn-secondary" style="padding:12px 16px;" onclick="closeModal('approveModal')">Cancel</button>
                </div>
            </form>
        </div>
    </div>
</div>

<!-- ====================================================== -->
<!-- MODAL 5: DECLINE PENDING REQUEST MODAL                 -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="declineModal">
    <div class="modal-box" style="max-width:440px;">
        <div class="modal-header" style="background:linear-gradient(135deg,#991b1b,#dc2626);">
            <h3>✕ Decline Fixture Request</h3>
            <button type="button" class="modal-close" onclick="closeModal('declineModal')">&times;</button>
        </div>
        <div class="modal-body">
            <p id="decSummary" style="font-size:0.9rem; font-weight:700; margin-top:0;"></p>
            <form method="POST" id="declineForm" action="">
                <input type="hidden" name="csrf_token" value="{{ csrf_token }}">

                <label for="decNextState">Set Slot State After Declining</label>
                <select id="decNextState" name="next_state" onchange="document.getElementById('decEventWrap').style.display = (this.value === 'Blocked') ? 'block' : 'none';">
                    <option value="Available">🟢 Return to Available</option>
                    <option value="Blocked">⛔ Mark as Blocked</option>
                </select>

                <div id="decEventWrap" style="display:none;">
                    <label for="decEventTitle">Block Reason / Title</label>
                    <input type="text" id="decEventTitle" name="event_title" placeholder="e.g. Green Maintenance" maxlength="120">
                </div>

                <label for="decNote">Internal Reason / Note (Optional)</label>
                <input type="text" id="decNote" name="secretary_note" placeholder="e.g. Date clash, offered alternative" maxlength="500">

                <div style="display:flex; gap:10px; align-items:center;">
                    <button type="submit" class="btn-action btn-danger" style="flex:1; justify-content:center; padding:12px;">Confirm Decline</button>
                    <button type="button" class="btn-action btn-secondary" style="padding:12px 16px;" onclick="closeModal('declineModal')">Cancel</button>
                </div>
            </form>
        </div>
    </div>
</div>
{% endif %}

{% if is_secretary %}
<!-- ====================================================== -->
<!-- MODAL 6: COPY / EXPORT FIXTURE SUMMARY                 -->
<!-- ====================================================== -->
<div class="modal-backdrop" id="summaryModal" onclick="backdropClose(event, 'summaryModal')">
    <div class="modal-box" style="max-width:660px;">
        <div class="modal-header">
            <h3>📋 {{ active_season_year }} Confirmed Fixtures Summary</h3>
            <button type="button" class="modal-close" onclick="closeModal('summaryModal')">&times;</button>
        </div>
        <div class="modal-body">
            <p style="font-size:0.84rem; color:var(--muted); margin-top:0;">
                Switch between fixtures ordered by date or grouped by club name, copy to share, or download as .txt, .csv, or .ics.
            </p>
            <div class="import-mode-tabs" style="margin-bottom:10px;">
                <button type="button" id="tabSummaryByDate" class="import-mode-btn active" onclick="switchFixtureSummaryTab('date')">📅 By Date</button>
                <button type="button" id="tabSummaryByClub" class="import-mode-btn" onclick="switchFixtureSummaryTab('club')">🏛️ By Club Name</button>
            </div>
            <textarea id="fixtureSummaryText" rows="12" readonly style="font-family:monospace; font-size:0.8rem; background:#f8fafc;">{{ cal_data.fixture_summary_text }}</textarea>
            <textarea id="fixtureSummaryByClubText" rows="12" readonly style="display:none; font-family:monospace; font-size:0.8rem; background:#f8fafc;">{{ cal_data.fixture_summary_by_club_text }}</textarea>
            <div style="display:flex; gap:10px; flex-wrap:wrap; align-items:center;">
                <button type="button" class="btn-action btn-primary" onclick="copyFixtureSummary()">📋 Copy to Clipboard</button>
                <a id="summaryExportTxtLink" href="/calendar/export.txt" class="btn-action btn-secondary">📄 Download .txt</a>
                <a id="summaryExportCsvLink" href="/calendar/export.csv" class="btn-action btn-secondary">📊 Download .csv</a>
                <a href="/calendar/export.ics" class="btn-action btn-secondary">📆 Download .ics Calendar</a>
                <span id="copyFeedback" style="font-size:0.82rem; font-weight:700; color:#166534;"></span>
            </div>
        </div>
    </div>
</div>
{% endif %}

<script type="application/json" id="clubAddressesData">{{ club_addresses_map | tojson }}</script>
{% if can_access_calendar %}
<script type="application/json" id="clubSecretariesData">{{ club_secretaries_map | tojson }}</script>
{% endif %}
{% if is_secretary and fixture_confirm_payload %}
<script type="application/json" id="fixtureConfirmData">{{ fixture_confirm_payload | tojson }}</script>
{% endif %}
<script>
    const ACTIVE_SEASON_YEAR = {{ active_season_year|int }};
    const SEASON_START_ISO = {{ season_start_iso|tojson }};
    const SEASON_END_ISO = {{ season_end_iso|tojson }};
    const SEASON_RANGE_LONG = {{ season_range_long|tojson }};
    const DEFAULT_FIXTURE_NOTES = {{ default_fixture_notes|tojson }};
    const DEFAULT_BOWLING_FORMAT = {{ default_bowling_format|tojson }};
    const CALENDAR_INVITE_URL = {% if is_secretary %}{{ calendar_invite_url|tojson }}{% else %}""{% endif %};

    function extractFirstName(fullName) {
        const cleaned = (fullName || '').trim().replace(/\\s+/g, ' ');
        if (!cleaned) return 'Fixtures Secretary';
        const parts = cleaned.split(' ');
        const titles = ['mr', 'mrs', 'ms', 'miss', 'dr', 'prof', 'rev', 'sir', 'dame'];
        if (parts.length > 1 && titles.indexOf(parts[0].toLowerCase().replace(/\\.$/, '')) !== -1) {
            return parts[1];
        }
        return parts[0];
    }

    function buildSecretaryDraftEmail(clubName, contactName, contactEmail) {
        const firstName = extractFirstName(contactName);
        const yearStr = String(ACTIVE_SEASON_YEAR);
        const inviteUrl = (CALENDAR_INVITE_URL || '').trim();
        const subject = 'Northwick (Blockley) BC - ' + yearStr + ' Fixtures';
        const lines = [
            'Dear ' + firstName,
            '',
            'I am the Fixtures Secretary at Northwick (Blockley) BC and am reaching out to arrange fixtures for ' + yearStr + '. Below is a link to our fixture calendar where you can check availability and reserve a slot, or contact me by return of email, or call 07799 606079.'
        ];
        if (inviteUrl) {
            lines.push('');
            lines.push(inviteUrl);
        }
        lines.push(
            '',
            'I look forward to hearing from you.',
            '',
            'Regards',
            '',
            'Chris Blewitt'
        );
        return {
            to: (contactEmail || '').trim(),
            subject: subject,
            body: lines.join('\\n')
        };
    }

    function syncDraftEmailMailto() {
        const toEl = document.getElementById('draftEmailTo');
        const subjEl = document.getElementById('draftEmailSubject');
        const bodyEl = document.getElementById('draftEmailBody');
        const linkEl = document.getElementById('draftEmailMailtoLink');
        if (!linkEl) return;
        const toVal = toEl ? toEl.value.trim() : '';
        const subjVal = subjEl ? subjEl.value : '';
        const bodyVal = bodyEl ? bodyEl.value : '';
        const params = [];
        if (subjVal) params.push('subject=' + encodeURIComponent(subjVal));
        if (bodyVal) params.push('body=' + encodeURIComponent(bodyVal));
        linkEl.href = 'mailto:' + encodeURIComponent(toVal) + (params.length ? '?' + params.join('&') : '');
    }

    function openDraftEmailWithData(clubName, contactName, contactEmail) {
        const draft = buildSecretaryDraftEmail(clubName, contactName, contactEmail);
        const titleEl = document.getElementById('draftEmailModalTitle');
        const subEl = document.getElementById('draftEmailSubtitle');
        const toEl = document.getElementById('draftEmailTo');
        const subjEl = document.getElementById('draftEmailSubject');
        const bodyEl = document.getElementById('draftEmailBody');
        const fbEl = document.getElementById('draftEmailCopyFeedback');
        if (titleEl) titleEl.textContent = '✉️ Draft Fixture Email';
        if (subEl) subEl.textContent = (clubName || 'Club') + (contactName ? ' · ' + contactName : '');
        if (toEl) toEl.value = draft.to;
        if (subjEl) subjEl.value = draft.subject;
        if (bodyEl) bodyEl.value = draft.body;
        if (fbEl) fbEl.textContent = '';
        syncDraftEmailMailto();
        openModal('draftEmailModal');
    }

    function buildFixtureConfirmationEmail(payload) {
        const sec = (payload && payload.secretary) ? payload.secretary : {};
        const opponent = (payload && payload.opponent) ? payload.opponent : (sec.club_name || 'your club');
        const yearStr = String((payload && payload.active_year) ? payload.active_year : ACTIVE_SEASON_YEAR);
        const homeAddr = (payload && payload.home_address) ? payload.home_address : 'Northwick Bowling Club, Blockley, Moreton-in-Marsh, GL56 9BB';
        const firstName = extractFirstName(sec.contact_name || '');
        const allFixtures = (payload && Array.isArray(payload.fixtures)) ? payload.fixtures : [];
        const upcoming = allFixtures.filter(function(f) { return !f.is_played; });
        const list = upcoming.length > 0 ? upcoming : allFixtures;
        const multi = list.length > 1;
        const subject = 'Northwick (Blockley) BC - ' + yearStr + ' Fixture Confirmation' + (multi ? 's' : '') + ' (' + opponent + ')';

        const lines = [
            'Dear ' + firstName,
            '',
            'Thank you for arranging our ' + yearStr + ' fixture' + (multi ? 's' : '') + ' between Northwick (Blockley) BC and ' + opponent + '. I am writing to confirm the following fixture detail' + (multi ? 's' : '') + ':',
            ''
        ];

        const uniqueNotes = [];
        list.forEach(function(f) {
            const parts = [];
            parts.push(f.pretty_date || f.fixture_date || 'Date TBC');
            parts.push(f.start_time ? ('at ' + f.start_time) : 'Start time TBC');
            if (f.venue === 'Away') {
                const awayWhere = (f.venue_address && f.venue_address !== 'At Home') ? ('Away (@ ' + f.venue_address + ')') : ('Away (@ ' + opponent + ')');
                parts.push(awayWhere);
            } else {
                parts.push('Home (' + homeAddr + ')');
            }
            if (f.match_type) parts.push(f.match_type === 'NCL' ? 'NCL League' : f.match_type);
            parts.push(f.bowling_format || DEFAULT_BOWLING_FORMAT);
            lines.push('- ' + parts.join(' | '));
            const noteStr = (f.display_notes || '').trim();
            if (noteStr && uniqueNotes.indexOf(noteStr) === -1) {
                uniqueNotes.push(noteStr);
            }
        });

        if (uniqueNotes.length > 0) {
            lines.push('');
            lines.push('Notes: ' + uniqueNotes.join(' / '));
        }

        lines.push(
            '',
            'Please let me know by return of email, or call me on 07799 606079, if any of the above details need adjusting.',
            '',
            'I look forward to seeing you during the ' + yearStr + ' season.',
            '',
            'Regards',
            '',
            'Chris Blewitt',
            'Fixtures Secretary, Northwick (Blockley) BC'
        );

        return {
            to: (sec.contact_email || '').trim(),
            subject: subject,
            body: lines.join('\\n'),
            subtitle: opponent + (sec.contact_name ? (' · ' + sec.contact_name) : '')
        };
    }

    function openFixtureConfirmationEmail() {
        const el = document.getElementById('fixtureConfirmData');
        if (!el) return;
        let payload = null;
        try {
            payload = JSON.parse(el.textContent || '{}');
        } catch (e) {
            return;
        }
        const draft = buildFixtureConfirmationEmail(payload);
        const titleEl = document.getElementById('draftEmailModalTitle');
        const subEl = document.getElementById('draftEmailSubtitle');
        const toEl = document.getElementById('draftEmailTo');
        const subjEl = document.getElementById('draftEmailSubject');
        const bodyEl = document.getElementById('draftEmailBody');
        const fbEl = document.getElementById('draftEmailCopyFeedback');
        if (titleEl) titleEl.textContent = '✉️ Draft Fixture Confirmation Email';
        if (subEl) subEl.textContent = draft.subtitle;
        if (toEl) toEl.value = draft.to;
        if (subjEl) subjEl.value = draft.subject;
        if (bodyEl) bodyEl.value = draft.body;
        if (fbEl) fbEl.textContent = '';
        syncDraftEmailMailto();
        openModal('draftEmailModal');
    }

    function openDraftEmailModal(btn) {
        const d = btn ? btn.dataset : {};
        openDraftEmailWithData(d.club || '', d.name || '', d.email || '');
    }

    function openDraftEmailFromEditModal() {
        const club = (document.getElementById('modalSecClubName') || {}).value || '';
        const name = (document.getElementById('modalSecContactName') || {}).value || '';
        const email = (document.getElementById('modalSecContactEmail') || {}).value || '';
        closeModal('editSecretaryModal');
        openDraftEmailWithData(club, name, email);
    }

    function copyDraftEmailBody(btn) {
        const bodyEl = document.getElementById('draftEmailBody');
        const fbEl = document.getElementById('draftEmailCopyFeedback');
        if (!bodyEl) return;
        const done = function() {
            if (fbEl) {
                fbEl.textContent = '✅ Copied!';
                setTimeout(function() { fbEl.textContent = ''; }, 2500);
            }
        };
        if (navigator.clipboard && navigator.clipboard.writeText) {
            navigator.clipboard.writeText(bodyEl.value).then(done).catch(function() {
                bodyEl.select();
                document.execCommand('copy');
                done();
            });
        } else {
            bodyEl.select();
            document.execCommand('copy');
            done();
        }
    }

    document.addEventListener('DOMContentLoaded', function() {
        const dateInput = document.getElementById('match_date');
        if (dateInput && !dateInput.value) {
            dateInput.value = new Date().toISOString().split('T')[0];
        }
    });

    function openModal(id) {
        const el = document.getElementById(id);
        if (el) {
            el.classList.add('open');
            document.body.style.overflow = 'hidden';
        }
    }

    function closeModal(id) {
        const el = document.getElementById(id);
        if (el) el.classList.remove('open');
        if (!document.querySelector('.modal-backdrop.open')) {
            document.body.style.overflow = '';
        }
    }

    function backdropClose(evt, id) {
        if (evt && evt.target === evt.currentTarget && evt.target.id === id) closeModal(id);
    }

    document.addEventListener('keydown', function(e) {
        if (e.key === 'Escape') {
            const active = document.activeElement;
            const tag = active ? (active.tagName || '').toUpperCase() : '';
            if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT') return;
            // Only close read-only modals on Escape; keep data-entry modals open until user clicks Cancel / X
            ['summaryModal', 'visitorPolicyModal', 'photoLightboxModal', 'inviteShareModal', 'newsArticleModal'].forEach(function(mid) {
                const el = document.getElementById(mid);
                if (el && el.classList.contains('open')) closeModal(mid);
            });
        }
    });

    function normalizeClubKeyJs(name) {
        return (name || '')
            .trim()
            .toLowerCase()
            .replace(/\s+/g, ' ')
            .replace(/\s+(bowling\s+club|b\.?c\.?)$/, '')
            .trim();
    }

    function getClubAddressesMap() {
        const el = document.getElementById('clubAddressesData');
        if (!el) return null;
        try {
            return JSON.parse(el.textContent || '{}');
        } catch (e) {
            return null;
        }
    }

    function lookupSavedClubAddress(clubName) {
        const map = getClubAddressesMap();
        if (!map || !clubName) return '';
        const lower = clubName.trim().toLowerCase();
        const norm = normalizeClubKeyJs(clubName);
        return map[lower] || (norm ? map[norm] : '') || '';
    }

    function getClubSecretariesMap() {
        const el = document.getElementById('clubSecretariesData');
        if (!el) return null;
        try {
            return JSON.parse(el.textContent || '{}');
        } catch (e) {
            return null;
        }
    }

    function lookupSavedSecretary(clubName) {
        const map = getClubSecretariesMap();
        if (!map || !clubName) return null;
        const lower = clubName.trim().toLowerCase();
        const norm = normalizeClubKeyJs(clubName);
        return map[lower] || (norm ? map[norm] : null) || null;
    }

    function toggleAwayAddressField(selectId, wrapId) {
        const sel = document.getElementById(selectId);
        const wrap = document.getElementById(wrapId);
        if (!sel || !wrap) return;
        wrap.style.display = (sel.value === 'Away') ? 'block' : 'none';
    }

    function renderReqSavedAddressBox(clubName, savedAddr) {
        const box = document.getElementById('reqSavedAddressBox');
        if (!box) return;
        box.textContent = '';
        if (!savedAddr) {
            box.style.display = 'none';
            return;
        }
        const label = document.createElement('div');
        label.style.fontWeight = '700';
        label.textContent = '📍 Saved Ground Address (' + clubName.trim() + '):';
        const addrLine = document.createElement('div');
        addrLine.style.marginTop = '2px';
        addrLine.textContent = savedAddr;
        const link = document.createElement('a');
        link.href = 'https://www.google.com/maps/search/?api=1&query=' + encodeURIComponent(savedAddr);
        link.target = '_blank';
        link.rel = 'noopener noreferrer';
        link.className = 'maps-link';
        link.style.marginTop = '5px';
        link.textContent = '🗺️ Open in Google Maps';
        box.appendChild(label);
        box.appendChild(addrLine);
        box.appendChild(link);
        box.style.display = 'block';
    }

    function setReqFieldLock(inputId, lockTagId, savedValue) {
        const input = document.getElementById(inputId);
        const lockTag = document.getElementById(lockTagId);
        if (!input) return;
        const cleanVal = (savedValue || '').trim();
        if (cleanVal) {
            input.value = cleanVal;
            input.readOnly = true;
            input.classList.add('input-locked');
            input.dataset.autofilled = '1';
            if (lockTag) lockTag.style.display = 'inline-block';
        } else {
            input.readOnly = false;
            input.classList.remove('input-locked');
            if (lockTag) lockTag.style.display = 'none';
            if (input.dataset.autofilled === '1') {
                input.value = '';
                input.dataset.autofilled = '0';
            }
        }
    }

    function getReqClubValue() {
        const compSel = document.getElementById('reqFormat');
        const clubSel = document.getElementById('reqClubSelect');
        const customInp = document.getElementById('reqClubCustom');
        if (compSel && compSel.value === 'Club Event') {
            return customInp ? customInp.value.trim() : '';
        }
        if (clubSel && clubSel.value === '__other__') {
            return customInp ? customInp.value.trim() : '';
        }
        return clubSel ? clubSel.value.trim() : '';
    }

    function handleReqClubSelect() {
        const clubSel = document.getElementById('reqClubSelect');
        const customInp = document.getElementById('reqClubCustom');
        if (!clubSel) return;
        if (clubSel.value === '__other__') {
            if (customInp) {
                customInp.style.display = 'block';
                customInp.required = true;
                customInp.placeholder = 'Enter opposing club name';
                customInp.focus();
            }
            autoPopulateSecretary(customInp ? customInp.value : '');
        } else {
            if (customInp) {
                customInp.style.display = 'none';
                customInp.required = false;
                customInp.value = '';
            }
            autoPopulateSecretary(clubSel.value);
        }
    }

    function toggleReqClubEventMode() {
        const compSel = document.getElementById('reqFormat');
        const lbl = document.getElementById('reqClubLabel');
        const clubSel = document.getElementById('reqClubSelect');
        const customInp = document.getElementById('reqClubCustom');
        const hintEl = document.getElementById('reqAutoFillHint');
        const secPanel = document.getElementById('reqSecDetailsPanel');
        const bfWrap = document.getElementById('reqBowlingFormatWrap');
        if (!compSel || !lbl || !clubSel || !customInp) return;
        if (compSel.value === 'Club Event') {
            lbl.textContent = 'Club Event Name *';
            lbl.setAttribute('for', 'reqClubCustom');
            clubSel.style.display = 'none';
            clubSel.disabled = true;
            clubSel.required = false;
            customInp.style.display = 'block';
            customInp.required = true;
            customInp.placeholder = "e.g. President's Day, Club Triples";
            if (secPanel) secPanel.style.display = 'none';
            if (bfWrap) bfWrap.style.display = 'none';
            renderReqSavedAddressBox('', '');
            if (hintEl) { hintEl.textContent = ''; hintEl.classList.remove('visible'); }
        } else {
            lbl.textContent = 'Opposing Club Name *';
            lbl.setAttribute('for', 'reqClubSelect');
            clubSel.style.display = 'block';
            clubSel.disabled = false;
            clubSel.required = true;
            if (clubSel.value === '__other__') {
                customInp.style.display = 'block';
                customInp.required = true;
                customInp.placeholder = 'Enter opposing club name';
            } else {
                customInp.style.display = 'none';
                customInp.required = false;
            }
            if (secPanel) secPanel.style.display = 'block';
            if (bfWrap) bfWrap.style.display = 'block';
            autoPopulateSecretary(getReqClubValue());
        }
    }

    function autoPopulateSecretary(clubName) {
        const compSel = document.getElementById('reqFormat');
        const hintEl = document.getElementById('reqAutoFillHint');
        if (compSel && compSel.value === 'Club Event') {
            renderReqSavedAddressBox('', '');
            if (hintEl) { hintEl.textContent = ''; hintEl.classList.remove('visible'); }
            return;
        }
        const match = lookupSavedSecretary(clubName);
        const savedName = (match && match.contact_name) ? match.contact_name : '';
        const savedEmail = (match && match.contact_email) ? match.contact_email : '';
        const savedPhone = (match && match.contact_phone) ? match.contact_phone : '';
        const savedAddr = (match && match.address) ? match.address : lookupSavedClubAddress(clubName);

        setReqFieldLock('reqContactName', 'reqContactNameLock', savedName);
        setReqFieldLock('reqContactEmail', 'reqContactEmailLock', savedEmail);
        setReqFieldLock('reqContactPhone', 'reqContactPhoneLock', savedPhone);
        setReqFieldLock('reqAddress', 'reqAddressLock', savedAddr);

        const displayClub = (match && match.club_name) ? match.club_name : (clubName || '').trim();
        renderReqSavedAddressBox(displayClub, savedAddr);

        const foundFields = [];
        if (savedName) foundFields.push('name');
        if (savedEmail) foundFields.push('email');
        if (savedPhone) foundFields.push('phone');
        if (savedAddr) foundFields.push('ground address');

        if (hintEl) {
            if (foundFields.length > 0) {
                const missingCount = 4 - foundFields.length;
                hintEl.textContent = '✓ Loaded ' + foundFields.join(', ') + ' on file for ' + displayClub + (missingCount > 0 ? ' (you can fill in any blank fields).' : ' (all details on file).');
                hintEl.classList.add('visible');
            } else {
                hintEl.textContent = '';
                hintEl.classList.remove('visible');
            }
        }
    }

    function autoFillFixSingleAddress(clubName) {
        const typeSel = document.getElementById('fixSingleType');
        const addrEl = document.getElementById('fixSingleAddr');
        if (!addrEl || (typeSel && typeSel.value === 'Club Event')) return;
        const savedAddr = lookupSavedClubAddress(clubName);
        if (savedAddr && (!addrEl.value.trim() || addrEl.dataset.autofilled === '1')) {
            addrEl.value = savedAddr;
            addrEl.dataset.autofilled = '1';
        } else if (!savedAddr && addrEl.dataset.autofilled === '1') {
            addrEl.value = '';
            addrEl.dataset.autofilled = '0';
        }
    }

    function updateEditSecretaryHint(clubName) {
        const hintEl = document.getElementById('editSecRefHint');
        const addrEl = document.getElementById('editAddress');
        const match = lookupSavedSecretary(clubName);
        const savedAddr = (match && match.address) ? match.address : lookupSavedClubAddress(clubName);
        if (addrEl && savedAddr && (!addrEl.value.trim() || addrEl.dataset.autofilled === '1')) {
            addrEl.value = savedAddr;
            addrEl.dataset.autofilled = '1';
        }
        if (!hintEl) return;
        if (match) {
            const parts = [match.contact_name, match.contact_email, match.contact_phone, match.address].filter(Boolean);
            hintEl.textContent = '📇 Known Club Info (' + match.club_name + '): ' + parts.join(' · ');
            hintEl.classList.add('visible');
        } else {
            hintEl.textContent = '';
            hintEl.classList.remove('visible');
        }
    }

    function openSecretaryEditModalFromData(d, defaultNextUrl) {
        const modal = document.getElementById('editSecretaryModal');
        if (!modal) return false;
        const setVal = function(id, v) { const el = document.getElementById(id); if (el) el.value = v || ''; };
        setVal('modalSecEditId', d.id);
        setVal('modalSecEditNextUrl', d.next || defaultNextUrl || '/?view=secretaries');
        setVal('modalSecClubName', d.club);
        setVal('modalSecContactName', d.name);
        setVal('modalSecContactEmail', d.email);
        setVal('modalSecContactPhone', d.phone);
        setVal('modalSecAddress', d.address);
        setVal('modalSecNotes', d.notes);
        const sub = document.getElementById('modalSecSubtitle');
        if (sub) sub.textContent = d.club || '';
        openModal('editSecretaryModal');
        const nameInput = document.getElementById('modalSecContactName');
        if (nameInput) setTimeout(function() { nameInput.focus(); }, 60);
        return true;
    }

    function editClubSecretary(btn) {
        if (openSecretaryEditModalFromData(btn.dataset, '/?view=secretaries')) return;
        const d = btn.dataset;
        document.getElementById('secEditId').value = d.id || '';
        document.getElementById('secClubName').value = d.club || '';
        document.getElementById('secContactName').value = d.name || '';
        document.getElementById('secContactEmail').value = d.email || '';
        document.getElementById('secContactPhone').value = d.phone || '';
        document.getElementById('secAddress').value = d.address || '';
        document.getElementById('secNotes').value = d.notes || '';
        document.getElementById('secFormTitle').textContent = '✏️ Edit Fixture Secretary — ' + (d.club || '');
        document.getElementById('secSubmitBtn').textContent = '💾 Update Club Secretary';
        document.getElementById('secFormResetBtn').style.display = 'inline-flex';
        const card = document.getElementById('secFormCard');
        if (card) card.scrollIntoView({ behavior: 'smooth', block: 'start' });
    }

    function editClubSecretaryFromRow(event, rowEl) {
        if (event && event.target && event.target.closest('a, button, input, select, textarea, form, label')) {
            return;
        }
        const editBtn = rowEl ? rowEl.querySelector('.js-edit-sec-btn') : null;
        if (editBtn) editClubSecretary(editBtn);
    }

    function resetSecretaryForm() {
        document.getElementById('secEditId').value = '';
        document.getElementById('secClubName').value = '';
        document.getElementById('secContactName').value = '';
        document.getElementById('secContactEmail').value = '';
        document.getElementById('secContactPhone').value = '';
        document.getElementById('secAddress').value = '';
        document.getElementById('secNotes').value = '';
        document.getElementById('secFormTitle').textContent = '📇 Add / Update Club Fixture Secretary';
        document.getElementById('secSubmitBtn').textContent = '💾 Save Club Secretary';
        document.getElementById('secFormResetBtn').style.display = 'none';
    }

    function filterSecretariesTable(query) {
        const q = (query || '').trim().toLowerCase();
        document.querySelectorAll('#secretariesTable tbody tr.sec-row').forEach(function(row) {
            const hay = row.dataset.search || '';
            row.style.display = (!q || hay.indexOf(q) !== -1) ? '' : 'none';
        });
    }

    function filterUnbookedClubsTable(query) {
        const q = (query || '').trim().toLowerCase();
        document.querySelectorAll('#unbookedClubsTable tbody tr.unbooked-club-row').forEach(function(row) {
            const hay = row.dataset.search || '';
            row.style.display = (!q || hay.indexOf(q) !== -1) ? '' : 'none';
        });
    }

    function openRequestModalFromCard(event, cardEl) {
        if (event && event.target && event.target.closest('a, button, input, select, textarea, form, label')) {
            return;
        }
        openRequestModal(cardEl);
    }

    function openRequestModal(btn) {
        const slotDateStr = btn.dataset.slotDate || '';
        document.getElementById('reqSlotDate').value = slotDateStr;
        document.getElementById('reqModalPrettyDate').textContent = btn.dataset.prettyDate || slotDateStr;
        const pref = btn.dataset.venuePref || 'Either';

        const venueSel = document.getElementById('reqVenue');
        venueSel.value = (pref.indexOf('Away') !== -1) ? 'Away' : 'Home';
        toggleAwayAddressField('reqVenue', 'reqAddressWrap');

        const compSel = document.getElementById('reqFormat');
        if (compSel) compSel.value = 'NCL';
        const reqBfSel = document.getElementById('reqBowlingFormat');
        if (reqBfSel) reqBfSel.value = DEFAULT_BOWLING_FORMAT;
        toggleReqClubEventMode();

        const timeInput = document.getElementById('reqTime');
        if (timeInput) {
            if (/^\d{4}-\d{2}-\d{2}$/.test(slotDateStr)) {
                const parts = slotDateStr.split('-').map(Number);
                const dow = new Date(Date.UTC(parts[0], parts[1] - 1, parts[2])).getUTCDay();
                timeInput.value = (dow === 0 || dow === 6) ? '14:00' : '18:30';
            } else {
                timeInput.value = '18:30';
            }
        }

        const notesEl = document.getElementById('reqNotes');
        if (notesEl) {
            notesEl.value = DEFAULT_FIXTURE_NOTES;
        }

        const clubSel = document.getElementById('reqClubSelect');
        const customInp = document.getElementById('reqClubCustom');
        if (clubSel) clubSel.value = '';
        if (customInp) {
            customInp.value = '';
            customInp.style.display = 'none';
            customInp.required = false;
        }
        [
            ['reqContactName', 'reqContactNameLock'],
            ['reqContactEmail', 'reqContactEmailLock'],
            ['reqContactPhone', 'reqContactPhoneLock'],
            ['reqAddress', 'reqAddressLock']
        ].forEach(function(pair) {
            const el = document.getElementById(pair[0]);
            if (el) {
                el.value = '';
                el.dataset.autofilled = '1';
                el.readOnly = false;
                el.classList.remove('input-locked');
            }
            const tag = document.getElementById(pair[1]);
            if (tag) tag.style.display = 'none';
        });
        renderReqSavedAddressBox('', '');
        const hintEl = document.getElementById('reqAutoFillHint');
        if (hintEl) { hintEl.textContent = ''; hintEl.classList.remove('visible'); }
        openModal('requestModal');
    }

    function openAddDateModal() {
        const err = document.getElementById('addDateError');
        if (err) { err.style.display = 'none'; err.textContent = ''; }
        const inp = document.getElementById('addExtraDateInput');
        if (inp && (!inp.value || inp.value < SEASON_START_ISO || inp.value > SEASON_END_ISO)) {
            inp.value = String(ACTIVE_SEASON_YEAR) + '-05-01';
        }
        openModal('addDateModal');
    }

    function requestOnPickedDate() {
        const inp = document.getElementById('addExtraDateInput');
        const err = document.getElementById('addDateError');
        const val = inp ? (inp.value || '').trim() : '';
        if (!val || val < SEASON_START_ISO || val > SEASON_END_ISO) {
            if (err) {
                err.textContent = 'Please choose a date between ' + SEASON_RANGE_LONG + '.';
                err.style.display = 'block';
            }
            return;
        }
        const parts = val.split('-').map(Number);
        const dt = new Date(Date.UTC(parts[0], parts[1] - 1, parts[2]));
        const dayNames = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
        const monthNames = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
        const pretty = dayNames[dt.getUTCDay()] + ', ' + parts[2] + ' ' + monthNames[parts[1] - 1] + ' ' + parts[0];
        closeModal('addDateModal');
        openRequestModal({
            dataset: {
                slotDate: val,
                prettyDate: pretty,
                venuePref: 'Either'
            }
        });
    }

    function toggleDeleteBookingConfirm(show) {
        const bar = document.getElementById('deleteBookingConfirmBar');
        if (bar) bar.style.display = show ? 'flex' : 'none';
    }

    function setEditOpponentValue(val, isClubEventType) {
        const sel = document.getElementById('editOpponentSelect');
        const custom = document.getElementById('editOpponentCustom');
        const cleanVal = (val || '').trim();
        if (!sel || !custom) return;
        if (isClubEventType) {
            sel.value = '';
            custom.value = cleanVal;
            return;
        }
        if (!cleanVal) {
            sel.value = '';
            custom.value = '';
            custom.style.display = 'none';
            return;
        }
        let matchedVal = '';
        for (let i = 0; i < sel.options.length; i++) {
            const optVal = sel.options[i].value;
            if (optVal && optVal !== '__other__' && optVal.toLowerCase() === cleanVal.toLowerCase()) {
                matchedVal = optVal;
                break;
            }
        }
        if (matchedVal) {
            sel.value = matchedVal;
            custom.value = '';
            custom.style.display = 'none';
        } else {
            sel.value = '__other__';
            custom.value = cleanVal;
            custom.style.display = 'block';
        }
    }

    function handleEditOpponentSelect() {
        const sel = document.getElementById('editOpponentSelect');
        const custom = document.getElementById('editOpponentCustom');
        if (!sel) return;
        if (sel.value === '__other__') {
            if (custom) {
                custom.style.display = 'block';
                custom.focus();
            }
            updateEditSecretaryHint(custom ? custom.value : '');
        } else {
            if (custom) {
                custom.style.display = 'none';
                custom.value = '';
            }
            updateEditSecretaryHint(sel.value);
        }
    }

    function openEditSlotModal(btn) {
        const d = btn.dataset;
        const modal = document.getElementById('editSlotModal');
        document.getElementById('editSlotDate').value = d.slotDate || '';
        document.getElementById('editModalPrettyDate').textContent = d.prettyDate || d.slotDate;
        const hideBtn = document.getElementById('hideExtraDateBtn');
        if (hideBtn) {
            hideBtn.style.display = (d.isTarget === '0') ? 'inline-flex' : 'none';
        }
        const isClubEventState = (d.state === 'Club Event');
        if (modal) {
            modal.dataset.hasBooking = (d.state && d.state !== 'Available') ? '1' : '0';
        }
        document.getElementById('editState').value = isClubEventState ? 'Confirmed' : (d.state || 'Available');
        document.getElementById('editVenuePref').value = d.venuePref || 'Either';
        document.getElementById('editVenue').value = (d.venue === 'Away') ? 'Away' : 'Home';
        const editAddrEl = document.getElementById('editAddress');
        if (editAddrEl) {
            editAddrEl.value = d.address || '';
            editAddrEl.dataset.autofilled = editAddrEl.value.trim() ? '0' : '1';
        }
        const normType = (isClubEventState || d.matchType === 'Club' || d.matchType === 'Club Event') ? 'Club Event' : ((d.matchType === 'NCL') ? 'NCL' : 'Friendly');
        document.getElementById('editMatchType').value = normType;
        const editBfSel = document.getElementById('editBowlingFormat');
        if (editBfSel) {
            const initBf = (d.bowlingFormat || '').trim();
            editBfSel.value = (initBf === '3x Rinks' || initBf === '4x Triples') ? initBf : DEFAULT_BOWLING_FORMAT;
        }
        const initOpp = isClubEventState ? (d.eventTitle || d.opponent || '') : (d.opponent || '');
        setEditOpponentValue(initOpp, normType === 'Club Event');
        document.getElementById('editTime').value = d.time || '';
        document.getElementById('editEventTitle').value = isClubEventState ? '' : (d.eventTitle || '');
        document.getElementById('editPublicNotes').value = d.publicNotes || '';
        document.getElementById('editInternalNotes').value = d.internalNotes || '';
        document.getElementById('editSlotAction').value = 'save';
        toggleDeleteBookingConfirm(false);
        updateEditModalVisibility();
        toggleAwayAddressField('editVenue', 'editAddressWrap');
        updateEditSecretaryHint(isClubEventState ? '' : (d.opponent || ''));
        openModal('editSlotModal');
    }

    function updateEditModalVisibility() {
        const modal = document.getElementById('editSlotModal');
        const st = document.getElementById('editState').value;
        const mType = document.getElementById('editMatchType') ? document.getElementById('editMatchType').value : 'Friendly';
        const isClubEventType = (st === 'Confirmed' && mType === 'Club Event');

        document.getElementById('editConfirmedFields').style.display = (st === 'Confirmed' || st === 'Pending Request') ? 'block' : 'none';
        document.getElementById('editBlockedFields').style.display = (st === 'Blocked') ? 'block' : 'none';
        document.getElementById('editVenuePrefWrap').style.display = (st === 'Available') ? 'block' : 'none';

        const oppLbl = document.getElementById('editOpponentLabel');
        const oppSel = document.getElementById('editOpponentSelect');
        const oppCustom = document.getElementById('editOpponentCustom');
        const venueWrap = document.getElementById('editVenueWrap');
        const bfWrap = document.getElementById('editBowlingFormatWrap');
        if (oppLbl) oppLbl.textContent = isClubEventType ? 'Club Event Title' : 'Opposing Club Name';
        if (oppSel && oppCustom) {
            if (isClubEventType) {
                if (oppLbl) oppLbl.setAttribute('for', 'editOpponentCustom');
                oppSel.style.display = 'none';
                oppSel.disabled = true;
                oppCustom.style.display = 'block';
                oppCustom.placeholder = 'e.g. Club Triples, Finals Day';
            } else {
                if (oppLbl) oppLbl.setAttribute('for', 'editOpponentSelect');
                oppSel.style.display = 'block';
                oppSel.disabled = false;
                oppCustom.placeholder = 'Enter club name';
                oppCustom.style.display = (oppSel.value === '__other__') ? 'block' : 'none';
            }
        }
        if (venueWrap) venueWrap.style.display = isClubEventType ? 'none' : 'block';
        if (bfWrap) bfWrap.style.display = (mType === 'Club Event') ? 'none' : 'block';
        if (isClubEventType) {
            const addrWrap = document.getElementById('editAddressWrap');
            if (addrWrap) addrWrap.style.display = 'none';
        } else {
            toggleAwayAddressField('editVenue', 'editAddressWrap');
        }

        const delBtn = document.getElementById('deleteBookingBtn');
        const hasExistingBooking = modal && modal.dataset.hasBooking === '1';
        if (delBtn) delBtn.style.display = (hasExistingBooking || st !== 'Available') ? 'inline-flex' : 'none';
    }

    function toggleApproveMatchType() {
        const mSel = document.getElementById('appMatchType');
        const bfWrap = document.getElementById('appBowlingFormatWrap');
        if (!mSel || !bfWrap) return;
        bfWrap.style.display = (mSel.value === 'Club Event') ? 'none' : 'block';
    }

    function openApproveModal(btn) {
        const d = btn.dataset;
        document.getElementById('approveForm').action = '/calendar/request/' + encodeURIComponent(d.reqId) + '/approve';
        document.getElementById('appPrettyDate').textContent = d.prettyDate || d.slotDate;
        document.getElementById('appOpponent').value = d.club || '';
        document.getElementById('appVenue').value = (d.venue === 'Away') ? 'Away' : 'Home';
        const appAddrEl = document.getElementById('appAddress');
        if (appAddrEl) {
            let initAddr = d.address || '';
            if (!initAddr && d.club) {
                const secMatch = lookupSavedSecretary(d.club);
                initAddr = (secMatch && secMatch.address) ? secMatch.address : lookupSavedClubAddress(d.club);
            }
            appAddrEl.value = initAddr;
        }
        toggleAwayAddressField('appVenue', 'appAddressWrap');
        const comp = d.format || 'Friendly';
        const compLow = comp.toLowerCase();
        document.getElementById('appMatchType').value = (compLow.indexOf('club') !== -1) ? 'Club Event' : ((compLow.indexOf('ncl') !== -1 || compLow.indexOf('league') !== -1) ? 'NCL' : 'Friendly');
        const appBfSel = document.getElementById('appBowlingFormat');
        const reqBf = (d.bowlingFormat || '').trim();
        if (appBfSel) {
            appBfSel.value = (reqBf === '3x Rinks' || reqBf === '4x Triples') ? reqBf : DEFAULT_BOWLING_FORMAT;
        }
        toggleApproveMatchType();
        document.getElementById('appTime').value = d.time || '14:30';
        document.getElementById('appPublicNotes').value = '';
        document.getElementById('appInternalNotes').value = d.notes || '';

        const box = document.getElementById('appContactBox');
        box.textContent = '';
        const lines = [
            'Opposing Club: ' + (d.club || ''),
            'Requested Venue: ' + (d.venue || 'Home') + ' | Competition: ' + comp + (reqBf ? ' | Format: ' + reqBf : '') + (d.time ? ' | Time: ' + d.time : '')
        ];
        if (d.contact || d.email || d.phone) {
            const cParts = [];
            if (d.contact) cParts.push('Contact: ' + d.contact);
            if (d.email) cParts.push('Email: ' + d.email);
            if (d.phone) cParts.push('Tel: ' + d.phone);
            lines.splice(1, 0, cParts.join(' | '));
        }
        if (d.venue === 'Away' && d.address) lines.push('Away Ground Address: ' + d.address);
        if (d.notes) lines.push('Notes: ' + d.notes);
        lines.forEach(function(line, idx) {
            const div = document.createElement('div');
            div.textContent = line;
            if (idx === 0) div.style.fontWeight = '800';
            box.appendChild(div);
        });
        openModal('approveModal');
    }

    function openDeclineModal(btn) {
        const d = btn.dataset;
        document.getElementById('declineForm').action = '/calendar/request/' + encodeURIComponent(d.reqId) + '/decline';
        document.getElementById('decSummary').textContent = 'Decline fixture request from ' + (d.club || '') + ' for ' + (d.prettyDate || '') + '?';
        document.getElementById('decNextState').value = 'Available';
        document.getElementById('decEventWrap').style.display = 'none';
        openModal('declineModal');
    }

    let activeFixtureSummaryMode = 'date';

    function switchFixtureSummaryTab(mode) {
        activeFixtureSummaryMode = (mode === 'club') ? 'club' : 'date';
        const byDateTa = document.getElementById('fixtureSummaryText');
        const byClubTa = document.getElementById('fixtureSummaryByClubText');
        const tabDate = document.getElementById('tabSummaryByDate');
        const tabClub = document.getElementById('tabSummaryByClub');
        const txtLink = document.getElementById('summaryExportTxtLink');
        const csvLink = document.getElementById('summaryExportCsvLink');
        const fb = document.getElementById('copyFeedback');
        if (fb) fb.textContent = '';
        if (activeFixtureSummaryMode === 'club') {
            if (byDateTa) byDateTa.style.display = 'none';
            if (byClubTa) byClubTa.style.display = 'block';
            if (tabDate) tabDate.classList.remove('active');
            if (tabClub) tabClub.classList.add('active');
            if (txtLink) txtLink.href = '/calendar/export.txt?sort=club';
            if (csvLink) csvLink.href = '/calendar/export.csv?sort=club';
        } else {
            if (byDateTa) byDateTa.style.display = 'block';
            if (byClubTa) byClubTa.style.display = 'none';
            if (tabDate) tabDate.classList.add('active');
            if (tabClub) tabClub.classList.remove('active');
            if (txtLink) txtLink.href = '/calendar/export.txt';
            if (csvLink) csvLink.href = '/calendar/export.csv';
        }
    }

    function copyFixtureSummary() {
        const ta = document.getElementById(activeFixtureSummaryMode === 'club' ? 'fixtureSummaryByClubText' : 'fixtureSummaryText');
        const fb = document.getElementById('copyFeedback');
        if (!ta) return;
        if (navigator.clipboard && navigator.clipboard.writeText) {
            navigator.clipboard.writeText(ta.value).then(function() {
                fb.textContent = '✅ Copied!';
                setTimeout(function() { fb.textContent = ''; }, 2500);
            }).catch(function() {
                ta.select();
                document.execCommand('copy');
                fb.textContent = '✅ Copied!';
            });
        } else {
            ta.select();
            document.execCommand('copy');
            fb.textContent = '✅ Copied!';
        }
    }

    function toggleUploadBox() {
        const box = document.getElementById('uploadBox');
        const addrBox = document.getElementById('teamAddressesBox');
        if (addrBox) addrBox.classList.remove('active');
        if (box) {
            box.classList.toggle('active');
            if (box.classList.contains('active')) {
                box.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
            }
        }
    }

    function toggleTeamAddressesBox() {
        const box = document.getElementById('teamAddressesBox');
        const upBox = document.getElementById('uploadBox');
        if (upBox) upBox.classList.remove('active');
        if (box) {
            box.classList.toggle('active');
            if (box.classList.contains('active')) {
                box.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
            }
        }
    }

    function switchAddressTab(mode) {
        const singleForm = document.getElementById('addrSingleForm');
        const bulkForm = document.getElementById('addrBulkForm');
        const tabSingle = document.getElementById('tabAddrSingle');
        const tabBulk = document.getElementById('tabAddrBulk');
        if (!singleForm || !bulkForm) return;
        if (mode === 'single') {
            singleForm.style.display = 'block';
            bulkForm.style.display = 'none';
            if (tabSingle) tabSingle.classList.add('active');
            if (tabBulk) tabBulk.classList.remove('active');
        } else {
            singleForm.style.display = 'none';
            bulkForm.style.display = 'block';
            if (tabBulk) tabBulk.classList.add('active');
            if (tabSingle) tabSingle.classList.remove('active');
        }
    }

    function editTeamDetails(btn) {
        if (openSecretaryEditModalFromData(btn.dataset, '/?view=fixtures&team_details=1')) return;
        switchAddressTab('single');
        const d = btn.dataset;
        const setVal = function(id, v) { const el = document.getElementById(id); if (el) el.value = v || ''; };
        setVal('teamDetailsEditId', d.id);
        setVal('teamAddrClub', d.club);
        setVal('teamAddrValue', d.address);
        setVal('teamSecName', d.name);
        setVal('teamSecEmail', d.email);
        setVal('teamSecPhone', d.phone);
        setVal('teamSecNotes', d.notes);
        const title = document.getElementById('teamDetailsFormTitle');
        if (title) title.textContent = '✏️ Edit Team Details — ' + (d.club || '');
        const submitBtn = document.getElementById('teamDetailsSubmitBtn');
        if (submitBtn) submitBtn.textContent = '💾 Update Team Details';
        const resetBtn = document.getElementById('teamDetailsResetBtn');
        if (resetBtn) resetBtn.style.display = 'inline-flex';
        const clubInput = document.getElementById('teamAddrClub');
        if (clubInput) {
            clubInput.focus();
            clubInput.scrollIntoView({ behavior: 'smooth', block: 'center' });
        }
    }

    function editTeamDetailsFromRow(event, rowEl) {
        if (event && event.target && event.target.closest('a, button, input, select, textarea, form, label')) {
            return;
        }
        const editBtn = rowEl ? rowEl.querySelector('.js-edit-sec-btn') : null;
        if (editBtn) editTeamDetails(editBtn);
    }

    function resetTeamDetailsForm() {
        ['teamDetailsEditId', 'teamAddrClub', 'teamAddrValue', 'teamSecName', 'teamSecEmail', 'teamSecPhone', 'teamSecNotes'].forEach(function(id) {
            const el = document.getElementById(id);
            if (el) el.value = '';
        });
        const title = document.getElementById('teamDetailsFormTitle');
        if (title) title.textContent = '📋 Team Details (Secretary Only)';
        const submitBtn = document.getElementById('teamDetailsSubmitBtn');
        if (submitBtn) submitBtn.textContent = '💾 Save Team Details';
        const resetBtn = document.getElementById('teamDetailsResetBtn');
        if (resetBtn) resetBtn.style.display = 'none';
    }

    function filterTeamDetailsTable(query) {
        const q = (query || '').trim().toLowerCase();
        document.querySelectorAll('#teamDetailsTable tbody tr.team-details-row').forEach(function(row) {
            const hay = row.dataset.search || '';
            row.style.display = (!q || hay.indexOf(q) !== -1) ? '' : 'none';
        });
    }

    function switchUploadTab(mode) {
        const singleForm = document.getElementById('fixSingleForm');
        const bulkForm = document.getElementById('fixBulkForm');
        const tabSingle = document.getElementById('tabFixSingle');
        const tabBulk = document.getElementById('tabFixBulk');
        if (!singleForm || !bulkForm) return;
        if (mode === 'single') {
            singleForm.style.display = 'block';
            bulkForm.style.display = 'none';
            if (tabSingle) tabSingle.classList.add('active');
            if (tabBulk) tabBulk.classList.remove('active');
        } else {
            singleForm.style.display = 'none';
            bulkForm.style.display = 'block';
            if (tabBulk) tabBulk.classList.add('active');
            if (tabSingle) tabSingle.classList.remove('active');
        }
    }

    function handleFixSingleClubSelect() {
        const clubSel = document.getElementById('fixSingleOppSelect');
        const customInp = document.getElementById('fixSingleOppCustom');
        if (!clubSel) return;
        if (clubSel.value === '__other__') {
            if (customInp) {
                customInp.style.display = 'block';
                customInp.required = true;
                customInp.placeholder = 'Enter opposing club name';
                customInp.focus();
            }
            autoFillFixSingleAddress(customInp ? customInp.value : '');
        } else {
            if (customInp) {
                customInp.style.display = 'none';
                customInp.required = false;
                customInp.value = '';
            }
            autoFillFixSingleAddress(clubSel.value);
        }
    }

    function toggleFixtureSingleType() {
        const sel = document.getElementById('fixSingleType');
        const lbl = document.getElementById('fixSingleOppLabel');
        const clubSel = document.getElementById('fixSingleOppSelect');
        const customInp = document.getElementById('fixSingleOppCustom');
        const notesInp = document.getElementById('fixSingleNotes');
        const bfWrap = document.getElementById('fixSingleBowlingFormatWrap');
        if (!sel || !lbl || !clubSel || !customInp) return;
        if (sel.value === 'Club Event') {
            lbl.textContent = 'Club Event Name *';
            lbl.setAttribute('for', 'fixSingleOppCustom');
            clubSel.style.display = 'none';
            clubSel.disabled = true;
            clubSel.required = false;
            customInp.style.display = 'block';
            customInp.required = true;
            customInp.placeholder = "e.g. President's Day, Club Finals";
            if (bfWrap) bfWrap.style.display = 'none';
            if (notesInp && notesInp.value === DEFAULT_FIXTURE_NOTES) {
                notesInp.value = '';
            }
        } else {
            lbl.textContent = 'Opposing Club Name *';
            lbl.setAttribute('for', 'fixSingleOppSelect');
            clubSel.style.display = 'block';
            clubSel.disabled = false;
            clubSel.required = true;
            if (clubSel.value === '__other__') {
                customInp.style.display = 'block';
                customInp.required = true;
                customInp.placeholder = 'Enter opposing club name';
            } else {
                customInp.style.display = 'none';
                customInp.required = false;
            }
            if (bfWrap) bfWrap.style.display = 'block';
            if (notesInp && !notesInp.value.trim()) {
                notesInp.value = DEFAULT_FIXTURE_NOTES;
            }
            const curClub = (clubSel.value === '__other__') ? customInp.value : clubSel.value;
            autoFillFixSingleAddress(curClub);
        }
    }

    function toggleDetailAddressForm() {
        const form = document.getElementById('detailAddressForm');
        if (!form) return;
        const isHidden = form.style.display === 'none' || !form.style.display;
        form.style.display = isHidden ? 'block' : 'none';
        if (isHidden) {
            const inp = document.getElementById('detailAwayAddrInput');
            if (inp) inp.focus();
        }
    }

    function toggleDetailNotesForm() {
        const form = document.getElementById('detailNotesForm');
        if (!form) return;
        const isHidden = form.style.display === 'none' || !form.style.display;
        form.style.display = isHidden ? 'block' : 'none';
        if (isHidden) {
            const inp = document.getElementById('detailNotesInput');
            if (inp) inp.focus();
        }
    }

    function toggleDetailEditForm() {
        const wrap = document.getElementById('detailEditFixtureWrap');
        if (!wrap) return;
        const isHidden = wrap.style.display === 'none' || !wrap.style.display;
        wrap.style.display = isHidden ? 'block' : 'none';
        if (isHidden) {
            toggleDetailEditType();
            wrap.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
        }
    }

    function toggleDetailEditType() {
        const sel = document.getElementById('detailEditType');
        const lbl = document.getElementById('detailEditOppLabel');
        const opp = document.getElementById('detailEditOpp');
        const bfWrap = document.getElementById('detailEditBowlingFormatWrap');
        const stWrap = document.getElementById('detailEditStatusWrap');
        if (!sel || !lbl || !opp) return;
        const isClub = sel.value === 'Club Event';
        lbl.textContent = isClub ? 'Event Name *' : 'Opposing Team *';
        if (bfWrap) bfWrap.style.display = isClub ? 'none' : 'block';
        if (stWrap) stWrap.style.display = isClub ? 'none' : 'block';
        if (isClub) {
            opp.removeAttribute('list');
        } else {
            opp.setAttribute('list', 'knownClubsList');
        }
        toggleAwayAddressField('detailEditVenue', 'detailEditAddrWrap');
    }

    function toggleOldResultsBox() {
        const box = document.getElementById('oldResultsBox');
        if (box) {
            box.classList.toggle('active');
            if (box.classList.contains('active')) {
                box.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
            }
        }
    }

    function switchOldResultsTab(mode) {
        const singleForm = document.getElementById('oldSingleForm');
        const bulkForm = document.getElementById('oldBulkForm');
        const tabSingle = document.getElementById('tabOldSingle');
        const tabBulk = document.getElementById('tabOldBulk');
        if (!singleForm || !bulkForm) return;
        if (mode === 'single') {
            singleForm.style.display = 'block';
            bulkForm.style.display = 'none';
            if (tabSingle) tabSingle.classList.add('active');
            if (tabBulk) tabBulk.classList.remove('active');
        } else {
            singleForm.style.display = 'none';
            bulkForm.style.display = 'block';
            if (tabBulk) tabBulk.classList.add('active');
            if (tabSingle) tabSingle.classList.remove('active');
        }
    }

    function openFixtureDetailFromCard(event, url) {
        if (event && event.target && event.target.closest('a, button, input, select, textarea, form, label')) {
            return;
        }
        window.location.href = url;
    }

    function toggleDelete(id) {
        const form = document.getElementById('delete-form-' + id);
        if (form) form.classList.toggle('active');
    }

    function handleOpponentChange(el) {
        const customInput = document.getElementById('opponent_custom');
        if (el.value === '__other__') {
            customInput.style.display = 'block';
            customInput.required = true;
            customInput.focus();
        } else {
            customInput.style.display = 'none';
            customInput.required = false;
            customInput.value = '';
        }
    }

    function updateLiveCalc() {
        const r1h = document.getElementById('r1_h');
        if (!r1h) return;

        const rinks = [
            [parseInt(r1h.value) || 0, parseInt(document.getElementById('r1_a').value) || 0],
            [parseInt(document.getElementById('r2_h').value) || 0, parseInt(document.getElementById('r2_a').value) || 0],
            [parseInt(document.getElementById('r3_h').value) || 0, parseInt(document.getElementById('r3_a').value) || 0],
            [parseInt(document.getElementById('r4_h').value) || 0, parseInt(document.getElementById('r4_a').value) || 0]
        ];

        let homePts = 0;
        let awayPts = 0;
        let totalHomeShots = 0;
        let totalAwayShots = 0;

        rinks.forEach(([h, a]) => {
            totalHomeShots += h;
            totalAwayShots += a;
            if (h > a) homePts += 2;
            else if (a > h) awayPts += 2;
            else if (h > 0 || a > 0) { homePts += 1; awayPts += 1; }
        });

        if (totalHomeShots > totalAwayShots) homePts += 2;
        else if (totalAwayShots > totalHomeShots) awayPts += 2;
        else if (totalHomeShots > 0 || totalAwayShots > 0) { homePts += 1; awayPts += 1; }

        document.getElementById('previewShots').textContent = 'Northwick ' + totalHomeShots + ' – ' + totalAwayShots + ' Opponent';
        document.getElementById('previewPoints').textContent = 'Northwick ' + homePts + ' – ' + awayPts + ' Opponent (' + (homePts + awayPts) + '/10 pts)';
    }

    function toggleMobileNav(forceState) {
        const drawer = document.getElementById('mobileNavDrawer');
        const btn = document.getElementById('mobileMenuBtn');
        if (!drawer) return;
        const shouldOpen = typeof forceState === 'boolean' ? forceState : !drawer.classList.contains('open');
        drawer.classList.toggle('open', shouldOpen);
        if (btn) {
            btn.setAttribute('aria-expanded', shouldOpen ? 'true' : 'false');
            btn.textContent = shouldOpen ? '✕' : '☰';
        }
    }

    function copyTextValue(val, btn) {
        if (!val) return;
        const orig = btn ? btn.textContent : '';
        if (navigator.clipboard && navigator.clipboard.writeText) {
            navigator.clipboard.writeText(val).then(function() {
                if (btn) {
                    btn.textContent = 'Copied';
                    setTimeout(function() { btn.textContent = orig; }, 1800);
                }
            }).catch(function() {});
        }
    }

    function copyInviteLink(btn) {
        const inp = document.getElementById('calendarInviteUrlInput');
        if (!inp || !inp.value) return;
        inp.select();
        copyTextValue(inp.value, btn);
    }

    function getClubNewsList() {
        const el = document.getElementById('clubNewsData');
        if (!el) return [];
        try {
            const parsed = JSON.parse(el.textContent || '[]');
            return Array.isArray(parsed) ? parsed : [];
        } catch (e) {
            return [];
        }
    }

    function openNewsReader(newsId) {
        const list = getClubNewsList();
        const item = list.find(function(n) { return Number(n.id) === Number(newsId); });
        if (!item) return;

        const metaEl = document.getElementById('newsReaderMeta');
        const titleEl = document.getElementById('newsReaderTitle');
        const bodyEl = document.getElementById('newsReaderBody');
        const authorEl = document.getElementById('newsReaderAuthor');
        const editBtn = document.getElementById('newsReaderEditBtn');

        if (metaEl) {
            const parts = [];
            if (item.is_pinned) parts.push('Pinned');
            if (item.pretty_date) parts.push(item.pretty_date);
            if (item.category) parts.push(item.category);
            metaEl.textContent = parts.join(' · ');
        }
        if (titleEl) titleEl.textContent = item.title || '';
        if (bodyEl) {
            bodyEl.textContent = '';
            const paras = (Array.isArray(item.paragraphs) && item.paragraphs.length)
                ? item.paragraphs
                : [item.body || ''];
            paras.forEach(function(text) {
                if (!text) return;
                const p = document.createElement('p');
                p.textContent = text;
                bodyEl.appendChild(p);
            });
        }
        if (authorEl) {
            authorEl.textContent = item.author ? ('Posted by ' + item.author) : '';
        }
        if (editBtn) {
            editBtn.onclick = function() {
                closeModal('newsArticleModal');
                openNewsEditor(item.id);
            };
        }
        openModal('newsArticleModal');
    }

    function openNewsEditor(newsId) {
        const modal = document.getElementById('newsEditorModal');
        if (!modal) return;

        const headingEl = document.getElementById('newsEditorHeading');
        const submitEl = document.getElementById('newsEditorSubmitBtn');
        const idEl = document.getElementById('newsEditId');
        const titleEl = document.getElementById('newsEditTitle');
        const catEl = document.getElementById('newsEditCategory');
        const dateEl = document.getElementById('newsEditDate');
        const authorEl = document.getElementById('newsEditAuthor');
        const summaryEl = document.getElementById('newsEditSummary');
        const bodyEl = document.getElementById('newsEditBody');
        const pinEl = document.getElementById('newsEditPinned');

        let item = null;
        if (newsId !== undefined && newsId !== null) {
            const list = getClubNewsList();
            item = list.find(function(n) { return Number(n.id) === Number(newsId); }) || null;
        }

        if (item) {
            if (headingEl) headingEl.textContent = 'Edit Club News';
            if (submitEl) submitEl.textContent = 'Save Changes';
            if (idEl) idEl.value = String(item.id);
            if (titleEl) titleEl.value = item.title || '';
            if (catEl) catEl.value = item.category || 'Club News';
            if (dateEl) dateEl.value = item.published_date || dateEl.defaultValue;
            if (authorEl) authorEl.value = item.author || 'Club Secretary';
            if (summaryEl) summaryEl.value = item.summary || '';
            if (bodyEl) bodyEl.value = item.body || '';
            if (pinEl) pinEl.checked = !!item.is_pinned;
        } else {
            if (headingEl) headingEl.textContent = 'Publish Club News';
            if (submitEl) submitEl.textContent = 'Publish News';
            if (idEl) idEl.value = '';
            if (titleEl) titleEl.value = '';
            if (catEl) catEl.selectedIndex = 0;
            if (dateEl) dateEl.value = dateEl.defaultValue;
            if (authorEl) authorEl.value = 'Club Secretary';
            if (summaryEl) summaryEl.value = '';
            if (bodyEl) bodyEl.value = '';
            if (pinEl) pinEl.checked = false;
        }

        openModal('newsEditorModal');
        if (titleEl) {
            setTimeout(function() { titleEl.focus(); }, 60);
        }
    }

    function toggleNewsDeleteConfirm(newsId, forceState) {
        const box = document.getElementById('newsDeleteConfirm-' + newsId);
        if (!box) return;
        const show = typeof forceState === 'boolean' ? forceState : (box.style.display === 'none' || !box.style.display);
        box.style.display = show ? 'flex' : 'none';
    }

    function toggleAllClubNews(btn) {
        const grid = document.getElementById('clubNewsGrid');
        if (!grid) return;
        const expanded = grid.classList.toggle('show-all');
        if (btn) {
            const total = grid.querySelectorAll('.nbc-news-card').length;
            btn.textContent = expanded ? 'Show fewer news items' : ('Show all ' + total + ' news items');
        }
    }

    (function initPinLockoutCountdown() {
        let remaining = {{ pin_lockout_remaining|int }};
        const shouldOpenSecModal = {{ 'true' if open_sec_login else 'false' }};
        if (shouldOpenSecModal) {
            openModal('secretaryAuthModal');
        }
        if (remaining <= 0) return;

        const banners = document.querySelectorAll('.js-pin-lockout-banner');
        const counters = document.querySelectorAll('.js-pin-countdown');
        const inputs = document.querySelectorAll('.js-pin-input');
        const submits = document.querySelectorAll('.js-pin-submit');

        function syncState() {
            if (remaining > 0) {
                banners.forEach(function(b) { b.style.display = 'block'; });
                counters.forEach(function(c) { c.textContent = String(remaining); });
                inputs.forEach(function(i) { i.disabled = true; });
                submits.forEach(function(s) { s.disabled = true; });
            } else {
                banners.forEach(function(b) { b.style.display = 'none'; });
                inputs.forEach(function(i) { i.disabled = false; });
                submits.forEach(function(s) { s.disabled = false; });
                if (shouldOpenSecModal) {
                    const secInp = document.getElementById('secPassInput');
                    if (secInp) secInp.focus();
                }
            }
        }

        syncState();
        const timerId = setInterval(function() {
            remaining -= 1;
            if (remaining <= 0) {
                remaining = 0;
                clearInterval(timerId);
            }
            syncState();
        }, 1000);
    })();
</script>
</body>
</html>
"""

# Ensure database schema and 2027 calendar slots exist when started via Gunicorn or python3 app.py
def start_preview_server(preview_port=3000):
    """
    Runs a native threaded Werkzeug HTTP server on port 3000 in AI Studio preview
    so nginx proxies directly to Flask without raw TCP socket forwarding issues.
    """
    import threading
    import time
    from werkzeug.serving import make_server

    last_err = None
    for _ in range(10):
        try:
            server = make_server('0.0.0.0', preview_port, app, threaded=True)
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            print(f" * Preview server running on http://0.0.0.0:{preview_port}", flush=True)
            return server
        except OSError as exc:
            last_err = exc
            time.sleep(0.3)
    raise last_err


if __name__ == '__main__':
    init_db()
    _INITIALIZED_DB_PATHS.add(DB_PATH)
    port = int(os.environ.get('APP_PORT', 5000))

    # Serve directly on port 3000 in AI Studio preview (skip when running standalone in unRAID Docker)
    if os.environ.get('DISABLE_PREVIEW_BRIDGE', '').lower() != 'true' and port != 3000:
        start_preview_server(preview_port=3000)

    debug_mode = os.environ.get('FLASK_DEBUG', 'false').lower() == 'true'
    app.run(host='0.0.0.0', port=port, debug=debug_mode, threaded=True, use_reloader=False)
