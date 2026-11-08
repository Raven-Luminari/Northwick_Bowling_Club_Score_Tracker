"""
Northwick Bowling Club - Match Score Tracker & Fixture Manager
Single-file Flask application for recording, managing fixtures, and tracking lawn bowls match scores.
Architecture: Python 3.11 + Flask + SQLite (compatible with unRAID Docker).
Website: https://northwickbowlingclub.uk/
"""

import os
import re
import sqlite3
from flask import Flask, render_template_string, request, redirect, url_for, flash, send_from_directory

app = Flask(__name__, static_folder='static')
app.secret_key = os.environ.get("SECRET_KEY", "northwick-bowling-club-secret-key-1904")

# unRAID Docker persistent database path
DB_PATH = os.environ.get("DB_PATH", "/data/ncl_bowls.db")
CLUB_PIN = os.environ.get("CLUB_PIN", "1234")  # Club PIN for adding and managing scores

# Opposing teams in alphabetical order
OPPONENT_TEAMS = [
    "Aston Somerville",
    "Broadway",
    "Chipping Campden",
    "Little Compton",
    "Moreton-in-Marsh",
    "Overbury",
    "Stratford-upon-Avon"
]


def get_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    conn = get_db()
    cursor = conn.cursor()
    
    # Matches table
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
    
    # Fixtures table
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS fixtures (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            fixture_date TEXT NOT NULL,
            opponent TEXT NOT NULL,
            venue TEXT NOT NULL DEFAULT 'Home',
            match_type TEXT NOT NULL DEFAULT 'NCL',
            match_id INTEGER
        )
    ''')

    # Safe migration for existing SQLite databases
    existing_cols = [row[1] for row in cursor.execute('PRAGMA table_info(matches)').fetchall()]
    if 'venue' not in existing_cols:
        cursor.execute("ALTER TABLE matches ADD COLUMN venue TEXT NOT NULL DEFAULT 'Home'")
    if 'match_type' not in existing_cols:
        cursor.execute("ALTER TABLE matches ADD COLUMN match_type TEXT NOT NULL DEFAULT 'NCL'")

    conn.commit()
    conn.close()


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
        # Skip header rows
        if parts[0].lower() in ('date', 'fixture date', 'match date') or 'opponent' in parts[0].lower():
            continue
        if len(parts) >= 2:
            raw_date = parts[0]
            opponent = parts[1]
            venue = parts[2] if len(parts) > 2 else 'Home'
            match_type = parts[3] if len(parts) > 3 else 'NCL'

            # Normalize venue
            if venue.lower() in ('a', 'away', 'opp', 'at'):
                venue = 'Away'
            else:
                venue = 'Home'

            # Normalize match_type
            if match_type.lower() in ('f', 'friendly', 'friendlies', 'fr'):
                match_type = 'Friendly'
            else:
                match_type = 'NCL'

            # Normalize date if in DD/MM/YYYY or DD-MM-YYYY format
            dm_match = re.match(r'^(\d{1,2})[/.-](\d{1,2})[/.-](\d{2,4})$', raw_date)
            if dm_match:
                d, m, y = dm_match.groups()
                if len(y) == 2:
                    y = '20' + y
                formatted_date = f"{int(y):04d}-{int(m):02d}-{int(d):02d}"
            else:
                formatted_date = raw_date

            fixtures.append({
                'fixture_date': formatted_date,
                'opponent': opponent,
                'venue': venue,
                'match_type': match_type
            })
    return fixtures


def get_season_stats(conn):
    all_matches = conn.execute('SELECT * FROM matches').fetchall()
    total_played = len(all_matches)
    ncl_played = 0
    friendly_played = 0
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
        if m_type == 'NCL':
            ncl_played += 1
            ncl_home_pts += h_pts
            ncl_away_pts += a_pts
            ncl_shots_for += m_shots_home
            ncl_shots_against += m_shots_away
        else:
            friendly_played += 1

        if h_pts > a_pts:
            wins += 1
        elif h_pts < a_pts:
            losses += 1
        else:
            draws += 1

    return {
        'played': total_played,
        'ncl_played': ncl_played,
        'friendly_played': friendly_played,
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
        'losses': losses
    }


def get_fixtures_with_results(conn):
    """
    Returns fixtures ordered by date, joined with any corresponding match record.
    Matches are matched either by f.match_id = m.id OR (f.fixture_date = m.match_date AND f.opponent = m.opponent).
    """
    query = '''
        SELECT 
            f.id as fixture_id,
            f.fixture_date,
            f.opponent,
            f.venue,
            f.match_type,
            m.id as match_id,
            m.home_points,
            m.away_points,
            (m.rink1_home + m.rink2_home + m.rink3_home + m.rink4_home) as agg_home,
            (m.rink1_away + m.rink2_away + m.rink3_away + m.rink4_away) as agg_away
        FROM fixtures f
        LEFT JOIN matches m ON (f.match_id = m.id OR (f.fixture_date = m.match_date AND f.opponent = m.opponent))
        ORDER BY f.fixture_date ASC, f.id ASC
    '''
    rows = conn.execute(query).fetchall()
    
    fixtures_list = []
    for r in rows:
        d = dict(r)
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


@app.route('/assets/aistudio/<path:filename>')
def serve_aistudio_asset(filename):
    return send_from_directory('public/assets/aistudio', filename)


@app.route('/')
def index():
    # Supports ?view=fixtures, ?view=results, or ?view=record (defaults to fixtures if fixtures exist, else results)
    view = request.args.get('view', '').strip()
    filter_type = request.args.get('filter', 'all').strip()

    conn = get_db()
    stats = get_season_stats(conn)
    fixtures = get_fixtures_with_results(conn)

    # If no view explicitly requested: default to fixtures if fixtures are present, otherwise results
    if not view:
        view = 'fixtures' if len(fixtures) > 0 else 'results'

    # Filtered matches for results view
    cursor = conn.cursor()
    if filter_type in ('NCL', 'Friendly'):
        matches = cursor.execute(
            'SELECT * FROM matches WHERE match_type = ? ORDER BY match_date DESC, id DESC',
            (filter_type,)
        ).fetchall()
    else:
        filter_type = 'all'
        matches = cursor.execute('SELECT * FROM matches ORDER BY match_date DESC, id DESC').fetchall()

    fixture_counts = {
        'total': len(fixtures),
        'upcoming': sum(1 for f in fixtures if not f['is_played']),
        'played': sum(1 for f in fixtures if f['is_played'])
    }

    # NCL-specific Matches played/remaining calculations
    ncl_fixtures = [f for f in fixtures if f.get('match_type') == 'NCL']
    ncl_played = stats['ncl_played']
    if ncl_fixtures:
        ncl_total = max(len(ncl_fixtures), ncl_played)
        ncl_remaining = sum(1 for f in ncl_fixtures if not f['is_played'])
    else:
        ncl_total = ncl_played
        ncl_remaining = 0

    total_fixtures = len(fixtures)
    played_matches = stats['played']
    total_season_matches = max(total_fixtures, played_matches) if total_fixtures > 0 else played_matches

    season_counts = {
        'total': total_season_matches,
        'played': played_matches,
        'ncl_total': ncl_total,
        'ncl_played': ncl_played,
        'ncl_remaining': ncl_remaining
    }
    conn.close()

    # Pre-fill support for record form from URL query parameters (e.g. from a fixture action)
    prefill = {
        'date': request.args.get('date', ''),
        'opponent': request.args.get('opponent', ''),
        'venue': request.args.get('venue', 'Home'),
        'match_type': request.args.get('type', 'NCL'),
        'fixture_id': request.args.get('fixture_id', '')
    }

    return render_template_string(
        HTML_TEMPLATE,
        active_view=view,
        current_filter=filter_type,
        matches=matches,
        fixtures=fixtures,
        fixture_counts=fixture_counts,
        season_counts=season_counts,
        stats=stats,
        opponent_teams=OPPONENT_TEAMS,
        prefill=prefill
    )


@app.route('/fixtures')
def fixtures_view():
    return redirect(url_for('index', view='fixtures'))


@app.route('/results')
def results_view():
    return redirect(url_for('index', view='results'))


@app.route('/record')
def record_view():
    # Pass through any pre-fill query parameters
    args = dict(request.args)
    args['view'] = 'record'
    return redirect(url_for('index', **args))


@app.route('/add', methods=['POST'])
def add_match():
    pin = request.form.get('pin', '').strip()
    if pin != CLUB_PIN:
        flash('Incorrect Club PIN. Score entry rejected.', 'error')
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
        flash('Please enter valid numeric scores for all rinks.', 'error')
        return redirect(url_for('index', view='record'))

    scores = [(r1_h, r1_a), (r2_h, r2_a), (r3_h, r3_a), (r4_h, r4_a)]
    home_pts, away_pts = calculate_points(scores)

    conn = get_db()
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

    # If linked to a specific fixture_id or matching fixture date/opponent, link fixture
    fixture_id = request.form.get('fixture_id', '').strip()
    if fixture_id and fixture_id.isdigit():
        cursor.execute('UPDATE fixtures SET match_id = ? WHERE id = ?', (new_match_id, int(fixture_id)))
    else:
        cursor.execute('''
            UPDATE fixtures 
            SET match_id = ? 
            WHERE fixture_date = ? AND opponent = ? AND (match_id IS NULL OR match_id = 0)
        ''', (new_match_id, match_date, opponent))

    conn.commit()
    conn.close()

    h_disp = int(home_pts) if home_pts.is_integer() else home_pts
    a_disp = int(away_pts) if away_pts.is_integer() else away_pts
    flash(f'Match vs {opponent} recorded! Result: Northwick {h_disp} - {a_disp} {opponent}.', 'success')
    return redirect(url_for('index', view='results'))


@app.route('/upload_fixtures', methods=['POST'])
def upload_fixtures():
    pin = request.form.get('pin', '').strip()
    if pin != CLUB_PIN:
        flash('Incorrect Club PIN. Fixtures upload rejected.', 'error')
        return redirect(url_for('index', view='fixtures'))

    fixtures_text = request.form.get('fixtures_text', '').strip()

    # Check if a file was uploaded
    if 'fixtures_file' in request.files:
        uploaded_file = request.files['fixtures_file']
        if uploaded_file and uploaded_file.filename != '':
            try:
                content = uploaded_file.read().decode('utf-8', errors='ignore')
                if content.strip():
                    fixtures_text = content + "\n" + fixtures_text
            except Exception as e:
                flash(f'Error reading uploaded file: {str(e)}', 'error')
                return redirect(url_for('index', view='fixtures'))

    if not fixtures_text.strip():
        flash('No fixture data provided. Please upload a file or paste fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    parsed_fixtures = parse_fixtures_text(fixtures_text)
    if not parsed_fixtures:
        flash('Could not parse any fixtures. Please check the format (Date, Opponent, Venue, Type).', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()
    cursor = conn.cursor()
    inserted_count = 0
    for f in parsed_fixtures:
        cursor.execute('''
            INSERT INTO fixtures (fixture_date, opponent, venue, match_type)
            VALUES (?, ?, ?, ?)
        ''', (f['fixture_date'], f['opponent'], f['venue'], f['match_type']))
        inserted_count += 1
    conn.commit()
    conn.close()

    flash(f'Successfully imported {inserted_count} fixture(s)!', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/delete_fixture/<int:fixture_id>', methods=['POST'])
def delete_fixture(fixture_id):
    pin = request.form.get('pin', '').strip()
    if pin != CLUB_PIN:
        flash('Incorrect Club PIN. Cannot delete fixture.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()
    cursor = conn.cursor()
    cursor.execute('DELETE FROM fixtures WHERE id = ?', (fixture_id,))
    conn.commit()
    conn.close()

    flash('Fixture successfully deleted.', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/clear_fixtures', methods=['POST'])
def clear_fixtures():
    pin = request.form.get('pin', '').strip()
    if pin != CLUB_PIN:
        flash('Incorrect Club PIN. Cannot reset fixtures.', 'error')
        return redirect(url_for('index', view='fixtures'))

    conn = get_db()
    cursor = conn.cursor()
    cursor.execute('DELETE FROM fixtures')
    try:
        cursor.execute("DELETE FROM sqlite_sequence WHERE name='fixtures'")
    except Exception:
        pass
    conn.commit()
    conn.close()

    flash('All fixtures cleared.', 'success')
    return redirect(url_for('index', view='fixtures'))


@app.route('/delete/<int:match_id>', methods=['POST'])
def delete_match(match_id):
    pin = request.form.get('pin', '').strip()
    if pin != CLUB_PIN:
        flash('Incorrect Club PIN. Cannot delete match.', 'error')
        return redirect(url_for('index', view='results'))

    conn = get_db()
    cursor = conn.cursor()
    cursor.execute('DELETE FROM matches WHERE id = ?', (match_id,))
    cursor.execute('UPDATE fixtures SET match_id = NULL WHERE match_id = ?', (match_id,))
    conn.commit()
    conn.close()

    flash('Match record successfully deleted.', 'success')
    return redirect(url_for('index', view='results'))


HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Northwick Bowling Club - Match Tracker & Fixtures</title>
    <link rel="icon" type="image/png" href="/static/club_crest.png">
    <style>
        :root {
            --primary: #0b4628;
            --primary-hover: #08361f;
            --primary-light: #e8f5ed;
            --accent: #ca8a04;
            --accent-bg: #fef9c3;
            --bg: #f3f6f4;
            --card-bg: #ffffff;
            --border: #dbe4de;
            --text: #1b2820;
            --muted: #5d6e64;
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
        }
        * { box-sizing: border-box; }
        body {
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
            background: var(--bg);
            color: var(--text);
            margin: 0;
            padding: 16px 12px 48px;
            line-height: 1.5;
        }
        .container {
            max-width: 820px;
            margin: 0 auto;
        }
        
        /* Club Brand Header */
        .club-header {
            background: linear-gradient(135deg, #093c22 0%, #15803d 100%);
            color: white;
            border-radius: 16px;
            padding: 22px 20px 20px;
            text-align: center;
            margin-bottom: 14px;
            box-shadow: 0 4px 14px rgba(11, 70, 40, 0.22);
            position: relative;
            overflow: hidden;
        }
        .club-crest-container {
            display: inline-block;
            background: #ffffff;
            padding: 6px;
            border-radius: 16px;
            box-shadow: 0 4px 12px rgba(0,0,0,0.2), 0 0 0 2px rgba(254, 240, 138, 0.6);
            margin-bottom: 12px;
            transition: transform 0.2s;
        }
        .club-crest-container:hover {
            transform: scale(1.03);
        }
        .club-crest-img {
            display: block;
            height: 85px;
            width: auto;
            max-width: 100%;
            object-fit: contain;
        }
        .club-header h1 {
            font-size: 1.7rem;
            margin: 0 0 4px 0;
            font-weight: 800;
            letter-spacing: -0.02em;
        }
        .club-tagline {
            font-size: 0.92rem;
            color: #d1fae5;
            margin: 0 0 10px 0;
        }
        .club-link {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            background: rgba(255, 255, 255, 0.18);
            color: #fef08a;
            padding: 4px 14px;
            border-radius: 20px;
            font-size: 0.8rem;
            font-weight: 600;
            text-decoration: none;
            transition: background 0.2s;
        }
        .club-link:hover {
            background: rgba(255, 255, 255, 0.28);
        }

        /* Main Menu Navigation */
        .main-menu {
            display: flex;
            background: #ffffff;
            border: 1px solid var(--border);
            border-radius: 14px;
            padding: 6px;
            margin-bottom: 20px;
            box-shadow: 0 2px 8px rgba(0,0,0,0.04);
            gap: 6px;
        }
        @media (max-width: 580px) {
            .main-menu {
                flex-direction: column;
                gap: 4px;
            }
        }
        .menu-tab {
            flex: 1;
            display: flex;
            align-items: center;
            justify-content: center;
            gap: 8px;
            padding: 12px 14px;
            border-radius: 10px;
            text-decoration: none;
            color: var(--muted);
            font-weight: 700;
            font-size: 0.92rem;
            transition: all 0.15s ease;
            position: relative;
        }
        .menu-tab:hover {
            background: #f1f5f9;
            color: var(--text);
        }
        .menu-tab.active {
            background: var(--primary);
            color: #ffffff;
            box-shadow: 0 2px 6px rgba(11, 70, 40, 0.25);
        }
        .menu-badge {
            background: rgba(0,0,0,0.08);
            font-size: 0.72rem;
            padding: 2px 7px;
            border-radius: 12px;
            font-weight: 800;
        }
        .menu-tab.active .menu-badge {
            background: rgba(255,255,255,0.25);
            color: #ffffff;
        }

        /* Stats Summary Grid (3 Boxes: NCL Summary, Total Matches, Matches played/remaining) */
        .stats-grid {
            display: grid;
            grid-template-columns: 1.8fr 1fr 1fr;
            gap: 12px;
            margin-bottom: 20px;
        }
        @media (max-width: 720px) {
            .stats-grid {
                grid-template-columns: 1fr;
            }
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
        .ncl-val {
            font-size: 1.25rem;
            font-weight: 800;
            line-height: 1.1;
        }
        .ncl-lbl {
            font-size: 0.65rem;
            font-weight: 700;
            text-transform: uppercase;
            color: var(--muted);
            margin-top: 3px;
            letter-spacing: 0.02em;
        }
        .stat-value {
            font-size: 1.55rem;
            font-weight: 800;
            color: var(--primary);
            line-height: 1.1;
        }
        .stat-label {
            font-size: 0.74rem;
            text-transform: uppercase;
            font-weight: 800;
            color: var(--text);
            margin-top: 4px;
            letter-spacing: 0.04em;
        }
        .stat-sub {
            font-size: 0.74rem;
            color: var(--muted);
            margin-top: 4px;
            font-weight: 600;
        }

        /* Filter Pills */
        .filter-tabs {
            display: flex;
            align-items: center;
            gap: 8px;
            margin-bottom: 14px;
            overflow-x: auto;
            padding-bottom: 2px;
        }
        .filter-tab {
            text-decoration: none;
            padding: 6px 14px;
            border-radius: 20px;
            font-size: 0.82rem;
            font-weight: 700;
            border: 1px solid var(--border);
            background: var(--card-bg);
            color: var(--muted);
            transition: all 0.15s;
            white-space: nowrap;
        }
        .filter-tab:hover {
            background: #f1f5f9;
            color: var(--text);
        }
        .filter-tab.active {
            background: var(--primary);
            color: white;
            border-color: var(--primary);
        }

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
            gap: 8px;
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
        }
        .badge-ncl {
            background: var(--ncl-bg);
            color: var(--ncl-color);
            border: 1px solid #bfdbfe;
        }
        .badge-friendly {
            background: var(--friendly-bg);
            color: var(--friendly-color);
            border: 1px solid #fed7aa;
        }
        .badge-home {
            background: #ecfdf5;
            color: #065f46;
            border: 1px solid #a7f3d0;
        }
        .badge-away {
            background: #f5f3ff;
            color: #5b21b6;
            border: 1px solid #ddd6fe;
        }

        /* Outcome Badges */
        .outcome-badge {
            display: inline-flex;
            align-items: center;
            gap: 4px;
            padding: 4px 12px;
            border-radius: 20px;
            font-size: 0.86rem;
            font-weight: 800;
            letter-spacing: 0.02em;
        }
        .outcome-win { background: var(--win-bg); color: var(--win-text); border: 1px solid #86efac; }
        .outcome-loss { background: var(--loss-bg); color: var(--loss-text); border: 1px solid #fca5a5; }
        .outcome-draw { background: var(--draw-bg); color: var(--draw-text); border: 1px solid #cbd5e1; }
        .outcome-scheduled { background: var(--scheduled-bg); color: var(--scheduled-text); border: 1px solid #bfdbfe; }

        /* Fixture Cards */
        .fixture-item {
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 14px 16px;
            margin-bottom: 12px;
            background: #ffffff;
            transition: all 0.15s ease;
        }
        .fixture-item:hover {
            box-shadow: 0 3px 8px rgba(0,0,0,0.06);
            border-color: #cbd5e1;
        }
        .fixture-item.fixture-played {
            border-left: 5px solid #10b981;
        }
        .fixture-item.fixture-upcoming {
            border-left: 5px solid #3b82f6;
        }
        .fixture-row {
            display: flex;
            justify-content: space-between;
            align-items: center;
            gap: 12px;
            flex-wrap: wrap;
        }
        .fixture-left {
            display: flex;
            flex-direction: column;
            gap: 4px;
        }
        .fixture-date {
            font-size: 0.82rem;
            font-weight: 700;
            color: var(--muted);
            display: flex;
            align-items: center;
            gap: 6px;
        }
        .fixture-opp {
            font-size: 1.15rem;
            font-weight: 800;
            color: var(--text);
            display: flex;
            align-items: center;
            gap: 8px;
            flex-wrap: wrap;
        }
        .fixture-right {
            display: flex;
            align-items: center;
            gap: 10px;
            flex-wrap: wrap;
        }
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

        .btn-action {
            display: inline-flex;
            align-items: center;
            gap: 6px;
            padding: 7px 14px;
            border-radius: 8px;
            font-size: 0.82rem;
            font-weight: 700;
            text-decoration: none;
            cursor: pointer;
            border: none;
            transition: background 0.15s;
        }
        .btn-record-score {
            background: var(--primary);
            color: white;
        }
        .btn-record-score:hover {
            background: var(--primary-hover);
        }
        .btn-view-scorecard {
            background: #f1f5f9;
            color: var(--text);
            border: 1px solid var(--border);
        }
        .btn-view-scorecard:hover {
            background: #e2e8f0;
        }

        /* Match Items (Results History) */
        .match-item {
            border: 1px solid var(--border);
            border-radius: 12px;
            padding: 16px;
            margin-bottom: 14px;
            background: #ffffff;
            transition: box-shadow 0.2s;
        }
        .match-item:hover {
            box-shadow: 0 3px 8px rgba(0,0,0,0.06);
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
        }
        .agg-label {
            font-weight: 600;
            color: var(--muted);
        }
        .agg-score {
            font-weight: 700;
            color: var(--text);
        }

        /* Rinks Grid */
        .rinks-grid {
            display: grid;
            grid-template-columns: repeat(4, 1fr);
            gap: 8px;
            margin-top: 10px;
        }
        @media (max-width: 500px) {
            .rinks-grid { grid-template-columns: repeat(2, 1fr); }
        }
        .rink-card {
            background: #fafcfb;
            border: 1px solid var(--border);
            padding: 8px 6px;
            border-radius: 8px;
            text-align: center;
        }
        .rink-card.rink-win {
            border-color: #86efac;
            background: #f0fdf4;
        }
        .rink-card.rink-loss {
            border-color: #fecaca;
            background: #fef2f2;
        }
        .rink-num {
            font-size: 0.72rem;
            text-transform: uppercase;
            font-weight: 700;
            color: var(--muted);
            margin-bottom: 2px;
        }
        .rink-score {
            font-size: 0.95rem;
            font-weight: 800;
            color: var(--text);
        }

        /* Delete action */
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
            padding: 2px 6px;
            border-radius: 4px;
            display: inline-flex;
            align-items: center;
            gap: 4px;
        }
        .btn-delete-toggle:hover {
            color: #dc2626;
            background: #fee2e2;
        }
        .delete-form {
            display: none;
            align-items: center;
            gap: 6px;
            margin-top: 8px;
            background: #fef2f2;
            padding: 8px;
            border-radius: 6px;
            border: 1px solid #fecaca;
        }
        .delete-form.active {
            display: flex;
        }
        .delete-pin-input {
            width: 130px !important;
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

        /* Form Styles */
        label {
            display: block;
            font-size: 0.75rem;
            font-weight: 700;
            color: var(--muted);
            margin-bottom: 4px;
            text-transform: uppercase;
            letter-spacing: 0.04em;
        }
        input, select, textarea {
            width: 100%;
            padding: 10px 12px;
            border: 1px solid var(--border);
            border-radius: 8px;
            font-size: 0.95rem;
            background: #ffffff;
            color: var(--text);
            margin-bottom: 14px;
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
        @media (max-width: 540px) {
            .form-row-2 { grid-template-columns: 1fr; }
        }

        /* Option Group (Home/Away & Match Type) */
        .option-group {
            display: grid;
            grid-template-columns: 1fr 1fr;
            gap: 8px;
            margin-bottom: 14px;
        }
        .option-pill {
            position: relative;
        }
        .option-pill input[type="radio"] {
            position: absolute;
            opacity: 0;
            width: 0;
            height: 0;
            margin: 0;
        }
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
            box-shadow: 0 2px 4px rgba(11, 70, 40, 0.1);
        }

        /* Rink Input Table */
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
        .rink-entry-label {
            font-weight: 700;
            font-size: 0.85rem;
            color: var(--primary);
            text-align: left;
            padding-left: 4px;
        }
        .rink-entry-row input {
            margin-bottom: 0;
            text-align: center;
            font-weight: 700;
            font-size: 1.05rem;
            padding: 8px;
        }
        .rink-vs {
            text-align: center;
            font-weight: 700;
            color: var(--muted);
        }

        /* Live Scoring Preview Banner */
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
        .live-preview strong {
            color: var(--primary);
        }

        .btn-submit {
            background: var(--primary);
            color: white;
            border: none;
            padding: 14px 20px;
            border-radius: 8px;
            font-weight: 700;
            width: 100%;
            cursor: pointer;
            font-size: 1rem;
            box-shadow: 0 2px 6px rgba(11, 70, 40, 0.25);
            transition: background 0.15s, transform 0.1s;
        }
        .btn-submit:hover {
            background: var(--primary-hover);
        }
        .btn-submit:active {
            transform: scale(0.99);
        }

        .pin-wrapper {
            margin-top: 10px;
            padding: 12px;
            background: #fffbeb;
            border: 1px solid #fef08a;
            border-radius: 8px;
            margin-bottom: 16px;
        }
        .pin-wrapper label {
            color: #854d0e;
        }

        /* Upload Collapsible Box */
        .upload-section {
            background: #f8faf9;
            border: 2px dashed #94a3b8;
            border-radius: 12px;
            padding: 18px;
            margin-bottom: 20px;
            display: none;
        }
        .upload-section.active {
            display: block;
        }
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
            transition: background 0.15s;
        }
        .upload-toggle-btn:hover {
            background: #0369a1;
        }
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

        .empty-state {
            text-align: center;
            padding: 36px 16px;
            color: var(--muted);
        }
        .empty-icon {
            font-size: 2.2rem;
            margin-bottom: 8px;
        }

        footer {
            text-align: center;
            margin-top: 32px;
            font-size: 0.8rem;
            color: var(--muted);
        }
        footer a {
            color: var(--primary);
            text-decoration: none;
            font-weight: 600;
        }
    </style>
</head>
<body>
<div class="container">

    <!-- Northwick Bowling Club Official Crest & Branding Header -->
    <header class="club-header">
        <div class="club-crest-container">
            <img src="/static/club_crest.png" alt="Northwick Bowling Club Crest" class="club-crest-img">
        </div>
        <h1>Northwick Bowling Club</h1>
        <p class="club-tagline">Official Match Score Tracker, Fixtures & League Standings</p>
        <a href="https://northwickbowlingclub.uk/" target="_blank" rel="noopener noreferrer" class="club-link">
            🌐 northwickbowlingclub.uk
        </a>
    </header>

    <!-- Main Navigation Menu -->
    <nav class="main-menu">
        <a href="/?view=fixtures" class="menu-tab {% if active_view == 'fixtures' %}active{% endif %}">
            <span>📅</span>
            <span>Fixtures</span>
            {% if fixture_counts and fixture_counts.total > 0 %}
                <span class="menu-badge">{{ fixture_counts.upcoming }} up</span>
            {% endif %}
        </a>
        <a href="/?view=results" class="menu-tab {% if active_view == 'results' %}active{% endif %}">
            <span>🏆</span>
            <span>Results History</span>
            {% if stats and stats.played > 0 %}
                <span class="menu-badge">{{ stats.played }}</span>
            {% endif %}
        </a>
        <a href="/?view=record" class="menu-tab {% if active_view == 'record' %}active{% endif %}">
            <span>📝</span>
            <span>Record New Match Score</span>
        </a>
    </nav>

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

    <!-- Season Overview Statistics (3 Summary Boxes) -->
    <div class="stats-grid">
        <!-- 1. NCL Summary: #matches, Points, Shots for, shots against -->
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

        <!-- 2. Total Matches -->
        <div class="stat-card">
            <div class="stat-value">{{ season_counts.total }}</div>
            <div class="stat-label">Total Matches</div>
            <div class="stat-sub">
                {{ stats.ncl_played }} NCL &bull; {{ stats.friendly_played }} Friendly
            </div>
        </div>

        <!-- 3. NCL Matches played/remaining -->
        <div class="stat-card">
            <div class="stat-value">
                <span style="color: var(--primary);">{{ season_counts.ncl_played }}</span>
                <span style="color: var(--muted); font-size: 1.15rem; font-weight: 400; margin: 0 2px;">/</span>
                <span style="color: #2563eb;">{{ season_counts.ncl_remaining }}</span>
            </div>
            <div class="stat-label">NCL Played / Remaining</div>
            <div class="stat-sub">
                {{ season_counts.ncl_played }} played &bull; {{ season_counts.ncl_remaining }} remaining
            </div>
        </div>
    </div>

    <!-- ========================================== -->
    <!-- VIEW 1: FIXTURES (+ WON/LOST FOR PLAYED) -->
    <!-- ========================================== -->
    {% if active_view == 'fixtures' %}
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">📅 Season Fixtures</h2>
            <div style="display: flex; gap: 8px;">
                <button type="button" class="upload-toggle-btn" onclick="toggleUploadBox()">
                    📤 Upload Fixtures...
                </button>
            </div>
        </div>

        <!-- Upload Fixtures Collapsible Form -->
        <div id="uploadBox" class="upload-section">
            <h3 style="margin-top: 0; font-size: 1rem; color: #0369a1; display: flex; align-items: center; gap: 6px;">
                <span>📤</span> Upload / Import Season Fixtures
            </h3>
            <p style="font-size: 0.82rem; color: var(--muted); margin-bottom: 6px;">
                Upload a <strong>.CSV</strong> or <strong>.TXT</strong> file, or paste fixture lines below.
            </p>
            <div class="sample-format-box">
                <strong>Format:</strong> Date, Opponent, Venue (Home/Away), Match Type (NCL/Friendly)<br>
                <em>Example:</em><br>
                2026-05-14, Overbury, Home, NCL<br>
                2026-05-21, Broadway, Away, NCL<br>
                2026-05-28, Littleton BC, Home, Friendly<br>
                2026-06-04, Chipping Campden, Away, NCL
            </div>

            <form method="POST" action="/upload_fixtures" enctype="multipart/form-data">
                <label for="fixtures_file">Select Fixture File (.csv, .txt)</label>
                <input type="file" id="fixtures_file" name="fixtures_file" accept=".csv,.txt" style="margin-bottom: 10px;">

                <label for="fixtures_text">Or Paste Fixture Lines</label>
                <textarea id="fixtures_text" name="fixtures_text" rows="5" placeholder="2026-05-14, Overbury, Home, NCL&#10;2026-05-21, Broadway, Away, NCL"></textarea>

                <div class="pin-wrapper" style="margin-top: 0; margin-bottom: 12px;">
                    <label for="upload_pin">Club Security PIN (Default: 1234)</label>
                    <input type="password" id="upload_pin" name="pin" placeholder="Enter PIN to import" inputmode="numeric" required style="margin-bottom: 0;">
                </div>

                <div style="display: flex; gap: 10px; align-items: center;">
                    <button type="submit" class="btn-submit" style="padding: 10px 16px; font-size: 0.9rem;">
                        📥 Import Fixtures
                    </button>
                    <button type="button" class="btn-delete-toggle" onclick="toggleUploadBox()">
                        Cancel
                    </button>
                </div>
            </form>

            {% if fixtures %}
            <div style="margin-top: 14px; padding-top: 10px; border-top: 1px dashed var(--border); display: flex; justify-content: flex-end;">
                <form method="POST" action="/clear_fixtures" onsubmit="return confirm('Are you sure you want to clear all fixtures?');" style="display: flex; align-items: center; gap: 6px;">
                    <input type="password" name="pin" class="delete-pin-input" placeholder="PIN to clear all" required>
                    <button type="submit" class="btn-delete-confirm">Clear All Fixtures</button>
                </form>
            </div>
            {% endif %}
        </div>

        {% if not fixtures %}
            <div class="empty-state">
                <div class="empty-icon">📅</div>
                <div style="font-weight: 600; font-size: 1rem; color: var(--text);">No fixtures uploaded yet</div>
                <div style="font-size: 0.84rem; margin-top: 4px; margin-bottom: 16px;">
                    Click the button below to upload a CSV file or paste Northwick's upcoming schedule.
                </div>
                <button type="button" class="upload-toggle-btn" onclick="toggleUploadBox()">
                    📤 Upload Fixtures Now
                </button>
            </div>
        {% else %}
            {% for f in fixtures %}
            <div class="fixture-item {% if f.is_played %}fixture-played{% else %}fixture-upcoming{% endif %}">
                <div class="fixture-row">
                    <div class="fixture-left">
                        <div class="fixture-date">
                            <span>📅 {{ f.fixture_date }}</span>
                            <span>&bull;</span>
                            <span>{% if f.venue == 'Home' %}🏠 Home (Northwick){% else %}🚌 Away (@ {{ f.opponent }}){% endif %}</span>
                        </div>
                        <div class="fixture-opp">
                            <span>vs {{ f.opponent }}</span>
                            {% if f.match_type == 'NCL' %}
                                <span class="badge badge-ncl">🏆 NCL League</span>
                            {% else %}
                                <span class="badge badge-friendly">🤝 Friendly</span>
                            {% endif %}
                            {% if f.venue == 'Home' %}
                                <span class="badge badge-home">Home</span>
                            {% else %}
                                <span class="badge badge-away">Away</span>
                            {% endif %}
                        </div>
                    </div>

                    <div class="fixture-right">
                        {% if f.is_played %}
                            <span class="outcome-badge {{ f.result_class }}">
                                {{ f.result }} &bull; {{ f.hp_disp }} - {{ f.ap_disp }}
                            </span>
                            <a href="/?view=results" class="btn-action btn-view-scorecard">
                                👁️ Scorecard
                            </a>
                        {% else %}
                            <span class="outcome-badge outcome-scheduled">
                                ⏳ Scheduled
                            </span>
                            <a href="/?view=record&date={{ f.fixture_date }}&opponent={{ f.opponent }}&venue={{ f.venue }}&type={{ f.match_type }}&fixture_id={{ f.fixture_id }}" class="btn-action btn-record-score">
                                📝 Record Score
                            </a>
                        {% endif %}
                    </div>
                </div>

                {% if f.is_played %}
                <div class="fixture-details-bar">
                    <span>
                        Aggregate Shots: <strong>Northwick {{ f.agg_home }} &ndash; {{ f.agg_away }} {{ f.opponent }}</strong>
                        {% set diff = f.agg_home - f.agg_away %}
                        <span style="font-weight: 700; color: {% if diff > 0 %}#166534{% elif diff < 0 %}#991b1b{% else %}#475569{% endif %};">
                            ({% if diff > 0 %}+{% endif %}{{ diff }})
                        </span>
                    </span>
                    <form method="POST" action="/delete_fixture/{{ f.fixture_id }}" style="margin: 0;" onsubmit="return confirm('Remove this fixture?');">
                        <input type="hidden" name="pin" value="1234">
                        <button type="submit" class="btn-delete-toggle">Remove Fixture</button>
                    </form>
                </div>
                {% else %}
                <div class="fixture-details-bar" style="justify-content: flex-end;">
                    <form method="POST" action="/delete_fixture/{{ f.fixture_id }}" style="margin: 0;">
                        <input type="hidden" name="pin" value="1234">
                        <button type="submit" class="btn-delete-toggle">Remove Fixture</button>
                    </form>
                </div>
                {% endif %}
            </div>
            {% endfor %}
        {% endif %}
    </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 2: RESULTS HISTORY                   -->
    <!-- ========================================== -->
    {% if active_view == 'results' %}
    <div class="card">
        <div class="card-header">
            <h2 class="card-title">🏆 Match Results & Scorecards</h2>
            
            <!-- Filter Tabs -->
            <div class="filter-tabs" style="margin-bottom: 0;">
                <a href="/?view=results&filter=all" class="filter-tab {% if current_filter == 'all' %}active{% endif %}">
                    All Matches ({{ stats.played }})
                </a>
                <a href="/?view=results&filter=NCL" class="filter-tab {% if current_filter == 'NCL' %}active{% endif %}">
                    🏆 NCL League ({{ stats.ncl_played }})
                </a>
                <a href="/?view=results&filter=Friendly" class="filter-tab {% if current_filter == 'Friendly' %}active{% endif %}">
                    🤝 Friendly ({{ stats.friendly_played }})
                </a>
            </div>
        </div>

        {% if not matches %}
            <div class="empty-state">
                <div class="empty-icon">📋</div>
                <div style="font-weight: 600; font-size: 1rem; color: var(--text);">No matches recorded {% if current_filter != 'all' %}for this filter{% endif %}</div>
                <div style="font-size: 0.82rem; margin-top: 4px; margin-bottom: 14px;">
                    Use the 'Record New Match Score' tab to enter scorecards for played matches.
                </div>
                <a href="/?view=record" class="btn-action btn-record-score" style="display: inline-flex;">
                    📝 Record Match Score Now
                </a>
            </div>
        {% endif %}

        {% for m in matches %}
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
                        <span>Venue: <strong>{% if m_venue == 'Home' %}Home (Northwick Green){% else %}Away (@ {{ m.opponent }}){% endif %}</strong></span>
                    </div>
                </div>
                <div>
                    {% if h_pts > a_pts %}
                        <span class="outcome-badge outcome-win">WIN &bull; {{ h_pts|int if h_pts % 1 == 0 else h_pts }} - {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</span>
                    {% elif a_pts > h_pts %}
                        <span class="outcome-badge outcome-loss">LOSS &bull; {{ h_pts|int if h_pts % 1 == 0 else h_pts }} - {{ a_pts|int if a_pts % 1 == 0 else a_pts }}</span>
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

            <!-- Individual Rink Scores -->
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

            <!-- PIN-protected delete trigger -->
            <div class="match-actions">
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete({{ m.id }})">
                    🗑️ Delete Match...
                </button>
            </div>
            <form id="delete-form-{{ m.id }}" class="delete-form" method="POST" action="/delete/{{ m.id }}">
                <input type="password" name="pin" class="delete-pin-input" placeholder="Club PIN" inputmode="numeric" required>
                <button type="submit" class="btn-delete-confirm">Confirm Delete</button>
                <button type="button" class="btn-delete-toggle" onclick="toggleDelete({{ m.id }})" style="color: #64748b;">Cancel</button>
            </form>
        </div>
        {% endfor %}
    </div>
    {% endif %}

    <!-- ========================================== -->
    <!-- VIEW 3: RECORD NEW MATCH SCORE            -->
    <!-- ========================================== -->
    {% if active_view == 'record' %}
    <div class="card" style="border-top: 4px solid var(--primary);">
        <div class="card-header">
            <h2 class="card-title">📝 Record New Match Score</h2>
            <span style="font-size: 0.75rem; background: var(--accent-bg); color: #854d0e; padding: 2px 8px; border-radius: 12px; font-weight: 700;">PIN Protected</span>
        </div>

        <form method="POST" action="/add" id="scoreForm">
            {% if prefill.fixture_id %}
                <input type="hidden" name="fixture_id" value="{{ prefill.fixture_id }}">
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

            <!-- Venue & Match Type Selection -->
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

            <!-- Real-time calculation preview for scorekeeper verification -->
            <div class="live-preview" id="livePreview">
                <div>
                    <strong>Total Shots:</strong> <span id="previewShots">Northwick 0 &ndash; 0 Opponent</span>
                </div>
                <div>
                    <strong>Projected Points:</strong> <span id="previewPoints">Northwick 0 &ndash; 0 Opponent (0/10 pts)</span>
                </div>
            </div>

            <div class="pin-wrapper">
                <label for="pin">Club Security PIN (Default: 1234)</label>
                <input type="password" id="pin" name="pin" placeholder="Enter PIN to save score" inputmode="numeric" required style="margin-bottom: 0;">
            </div>

            <button type="submit" class="btn-submit">💾 Save Match Score</button>
        </form>
    </div>
    {% endif %}

    <footer>
        <p>&copy; Northwick Bowling Club &bull; <a href="https://northwickbowlingclub.uk/" target="_blank" rel="noopener noreferrer">northwickbowlingclub.uk</a></p>
        <p style="font-size: 0.72rem; color: #94a3b8; margin-top: 4px;">Single-File Python 3.11 Flask &bull; SQLite Storage at <code>/data/ncl_bowls.db</code></p>
    </footer>

</div>

<script>
    document.addEventListener('DOMContentLoaded', function() {
        const dateInput = document.getElementById('match_date');
        if (dateInput && !dateInput.value) {
            dateInput.value = new Date().toISOString().split('T')[0];
        }
    });

    function toggleUploadBox() {
        const box = document.getElementById('uploadBox');
        if (box) {
            box.classList.toggle('active');
            if (box.classList.contains('active')) {
                box.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
            }
        }
    }

    function toggleDelete(id) {
        const form = document.getElementById('delete-form-' + id);
        if (form) {
            form.classList.toggle('active');
        }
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

        if (totalHomeShots > totalAwayShots) {
            homePts += 2;
        } else if (totalAwayShots > totalHomeShots) {
            awayPts += 2;
        } else if (totalHomeShots > 0 || totalAwayShots > 0) {
            homePts += 1;
            awayPts += 1;
        }

        document.getElementById('previewShots').textContent = 'Northwick ' + totalHomeShots + ' – ' + totalAwayShots + ' Opponent';
        document.getElementById('previewPoints').textContent = 'Northwick ' + homePts + ' – ' + awayPts + ' Opponent (' + (homePts + awayPts) + '/10 pts)';
    }
</script>
</body>
</html>
"""

def start_preview_bridge(from_port=3000, to_port=5000):
    """
    Lightweight background proxy so AI Studio's port 3000 iframe preview
    bridges seamlessly to Flask running natively on port 5000.
    """
    import socket
    import threading

    def handle_client(client_socket):
        try:
            target_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            target_socket.connect(('127.0.0.1', to_port))
        except Exception:
            client_socket.close()
            return

        def forward(source, destination):
            try:
                while True:
                    data = source.recv(4096)
                    if not data:
                        break
                    destination.sendall(data)
            except Exception:
                pass
            finally:
                try:
                    source.close()
                except Exception:
                    pass
                try:
                    destination.close()
                except Exception:
                    pass

        threading.Thread(target=forward, args=(client_socket, target_socket), daemon=True).start()
        threading.Thread(target=forward, args=(target_socket, client_socket), daemon=True).start()

    def bridge_server():
        try:
            server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            server.bind(('0.0.0.0', from_port))
            server.listen(10)
            while True:
                client_sock, _ = server.accept()
                threading.Thread(target=handle_client, args=(client_sock,), daemon=True).start()
        except Exception:
            pass

    threading.Thread(target=bridge_server, daemon=True).start()


if __name__ == '__main__':
    init_db()
    # Run the application on port 5000 as configured
    port = int(os.environ.get('APP_PORT', 5000))

    # Start preview bridge so AI Studio's internal Nginx proxy on port 3000 connects to Flask on port 5000
    start_preview_bridge(from_port=3000, to_port=port)

    app.run(host='0.0.0.0', port=port, debug=True)
