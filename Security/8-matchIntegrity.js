let L = null;
try {
    L = require('./11-logging');
} catch (err) {
    L = null;
}

const REQUIRE_EQUAL_TEAMS = true;
const MIN_LIVE_MS = 20000;
const MIN_SELF_ACTIVE_MS = 5000;
const MIN_OPPONENT_ACTIVE_MS = 8000;
const SAMPLE_MS = 250;
const MOVE_EPSILON = 0.5;
const AIM_EPSILON = 0.02;
const PAIR_WINDOW_MS = 30 * 60 * 1000;
const PAIR_FREE_MATCHES = 3;
const PAIR_STEP = 0.25;
const MAX_HISTORY_KEYS = 5000;
const NORMAL_GRACE_MS = 20000;
const MAX_ZOMBIE_MS = 3 * 60 * 60 * 1000;
const AUDIT_EVERY_MS = 1000;
const VALID_REASONS = new Set(['score', 'time', 'forfeit', 'abandoned', 'victory', 'defeat', 'error']);
const PHASES = { countdown: ['live', 'ended'], live: ['ended'], ended: [] };

const history = new Map();

function log(level, event, data) {
    try {
        if (L && typeof L[level] === 'function') {
            L[level](event, data || {});
            return;
        }
    } catch (err) {
    }
    console.log(`[MATCH ${level}] ${event}`, data || '');
}

function hasOwn(target, key) {
    return typeof key === 'string' && Object.prototype.hasOwnProperty.call(target, key);
}

function teamOf(p) {
    return p.team === 1 ? 1 : 0;
}

function finiteOr(value, fallback) {
    return typeof value === 'number' && Number.isFinite(value) ? value : fallback;
}

function angleGap(a, b) {
    const d = finiteOr(a, 0) - finiteOr(b, 0);
    return Math.abs(Math.atan2(Math.sin(d), Math.cos(d)));
}

function checkRoster(mode, mapId, members, ctx) {
    if (!mode || (mode.category !== 'normal' && mode.category !== 'zombie')) return 'Invalid mode';
    if (!ctx || !ctx.maps || !hasOwn(ctx.maps, mapId) || ctx.maps[mapId].category !== mode.category) {
        return 'Invalid map for this mode';
    }
    if (!Array.isArray(members) || members.length === 0) return 'No players in the match';
    const seen = new Set();
    const counts = [0, 0];
    for (const m of members) {
        if (!m || typeof m.username !== 'string' || !m.username) return 'A player is unavailable';
        const key = m.username.toLowerCase();
        if (seen.has(key)) return 'A player is unavailable';
        seen.add(key);
        if (!m.socketId || !ctx.hasUser(m.username) || ctx.isBanned(m.username) || ctx.inRoom(m.username)) {
            return 'A player is unavailable';
        }
        if (mode.category === 'normal') {
            if (m.team !== 0 && m.team !== 1) return 'A player has an invalid team';
            counts[m.team]++;
        }
    }
    if (mode.category === 'zombie') {
        if (members.length > mode.teamSize) return 'Too many players for that mode';
        return null;
    }
    if (counts[0] === 0 || counts[1] === 0) return 'Both teams need players';
    if (counts[0] > mode.teamSize || counts[1] > mode.teamSize) return 'A team has too many players';
    if (REQUIRE_EQUAL_TEAMS && counts[0] !== counts[1]) return 'Teams must be the same size';
    return null;
}

function setPhase(room, next) {
    if (next === 'ended') {
        if (room.phase === 'ended') return false;
        room.phase = 'ended';
        return true;
    }
    const allowed = PHASES[room.phase];
    if (!allowed || !allowed.includes(next)) {
        log('warn', 'illegal_phase_change', { room: room.code, from: room.phase, to: next });
        return false;
    }
    room.phase = next;
    return true;
}

function sample(room, now) {
    if (room.phase !== 'live') return;
    for (const p of room.players.values()) {
        if (p.left) continue;
        let mi = p.integrity;
        if (!mi) {
            p.integrity = { x: p.x, y: p.y, a: p.a, st: p.st, at: now, active: 0 };
            continue;
        }
        const dt = now - mi.at;
        if (dt < SAMPLE_MS) continue;
        if (mi.st === 'alive' && p.st === 'alive') {
            const moved = Math.hypot(finiteOr(p.x, 0) - finiteOr(mi.x, 0), finiteOr(p.y, 0) - finiteOr(mi.y, 0)) > MOVE_EPSILON;
            const aimed = angleGap(p.a, mi.a) > AIM_EPSILON;
            if (moved || aimed) mi.active += Math.min(dt, 1000);
        }
        mi.x = p.x;
        mi.y = p.y;
        mi.a = p.a;
        mi.st = p.st;
        mi.at = now;
    }
}

function activeMs(p) {
    return p.integrity ? p.integrity.active : 0;
}

function teamActiveMs(room, team) {
    let total = 0;
    for (const p of room.players.values()) {
        if (teamOf(p) === team) total += activeMs(p);
    }
    return total;
}

function pairKey(room) {
    return [...room.players.keys()].map(n => String(n).toLowerCase()).sort().join('|');
}

function recentRepeats(room, now) {
    const list = history.get(pairKey(room));
    if (!list) return 0;
    return list.filter(t => now - t <= PAIR_WINDOW_MS).length;
}

function recordMatch(room, now) {
    if (room.category !== 'normal' || !room.startedAt) return;
    const key = pairKey(room);
    const list = (history.get(key) || []).filter(t => now - t <= PAIR_WINDOW_MS);
    list.push(now);
    history.delete(key);
    history.set(key, list);
    while (history.size > MAX_HISTORY_KEYS) history.delete(history.keys().next().value);
}

function deny(room, p, reason) {
    log('warn', 'rewards_denied', { user: p.username, room: room.code, reason });
    return { factor: 0, counted: false, reason };
}

function judge(room, p, outcome, now) {
    const full = { factor: 1, counted: true, reason: null };
    if (room.category !== 'normal' || outcome === 'none' || outcome === 'left') return full;
    if (room.endReason === 'error') return deny(room, p, 'match_error');
    const live = room.startedAt > 0 ? now - room.startedAt : 0;
    if (live < MIN_LIVE_MS) return deny(room, p, 'too_short');
    if (activeMs(p) < MIN_SELF_ACTIVE_MS) return deny(room, p, 'inactive_player');
    const opponents = teamOf(p) === 1 ? 0 : 1;
    if (teamActiveMs(room, opponents) < MIN_OPPONENT_ACTIVE_MS) return deny(room, p, 'inactive_opponents');
    const repeats = recentRepeats(room, now);
    if (repeats >= PAIR_FREE_MATCHES) {
        const factor = Math.max(0, 1 - PAIR_STEP * (repeats - PAIR_FREE_MATCHES + 1));
        if (factor === 0) return deny(room, p, 'repeated_opponents');
        return { factor, counted: true, reason: 'repeated_opponents' };
    }
    return full;
}

function sanitizeResult(room, winnerTeam, reason, mode) {
    let why = VALID_REASONS.has(reason) ? reason : 'error';
    let winner = winnerTeam === 0 || winnerTeam === 1 ? winnerTeam : null;
    if (room.category === 'zombie') {
        if (why !== 'victory' && why !== 'defeat' && why !== 'abandoned' && why !== 'error') why = 'error';
        return { winnerTeam: why === 'victory' ? 0 : null, reason: why };
    }
    if (why === 'victory' || why === 'defeat') why = 'error';
    const s0 = finiteOr(room.scores[0], 0);
    const s1 = finiteOr(room.scores[1], 0);
    const leader = s0 > s1 ? 0 : (s1 > s0 ? 1 : null);
    if (why === 'score' || why === 'time') {
        winner = leader;
        if (why === 'score' && mode && winner !== null && room.scores[winner] < mode.scoreLimit) why = 'time';
    }
    if (why === 'abandoned' || why === 'error') winner = null;
    return { winnerTeam: winner, reason: why };
}

function audit(room, now) {
    const state = room.integrity || (room.integrity = { at: 0 });
    if (now - state.at < AUDIT_EVERY_MS) return null;
    state.at = now;
    if (!PHASES[room.phase]) {
        log('warn', 'invalid_phase', { room: room.code, phase: room.phase });
        return { winnerTeam: null, reason: 'error' };
    }
    for (let t = 0; t < 2; t++) {
        const value = room.scores[t];
        if (typeof value !== 'number' || !Number.isFinite(value) || value < 0) {
            log('warn', 'score_repaired', { room: room.code, team: t });
            room.scores[t] = 0;
        }
    }
    for (const p of room.players.values()) {
        if (!Number.isFinite(p.kills) || p.kills < 0) p.kills = 0;
        if (!Number.isFinite(p.deaths) || p.deaths < 0) p.deaths = 0;
        if (!Number.isFinite(p.score) || p.score < 0) p.score = 0;
        if (!Number.isFinite(p.hp)) p.hp = p.st === 'alive' && Number.isFinite(p.mh) ? p.mh : 0;
        const expected = room.category === 'zombie' ? 0 : teamOf(p);
        if (p.team !== expected) {
            log('warn', 'team_repaired', { room: room.code, user: p.username });
            p.team = expected;
        }
    }
    if (room.phase === 'live') {
        if (room.category === 'normal' && room.endsAt && now > room.endsAt + NORMAL_GRACE_MS) {
            const winner = room.scores[0] > room.scores[1] ? 0 : (room.scores[1] > room.scores[0] ? 1 : null);
            log('warn', 'match_overtime', { room: room.code });
            return { winnerTeam: winner, reason: 'time' };
        }
        if (room.category === 'zombie' && room.startedAt && now - room.startedAt > MAX_ZOMBIE_MS) {
            log('warn', 'match_too_long', { room: room.code });
            return { winnerTeam: null, reason: 'error' };
        }
    }
    return null;
}

module.exports = {
    checkRoster,
    setPhase,
    sample,
    judge,
    recordMatch,
    sanitizeResult,
    audit
};