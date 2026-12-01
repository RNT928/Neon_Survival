'use strict';

const L = require('./11-logging');
const MODE = ['log', 'kick', 'ban'].includes(process.env.AC_MODE) ? process.env.AC_MODE : 'log';

const REPORT_AT = 6;                 
const KICK_AT = 12;                  
const BAN_AT = 20;                 
const DECAY_PER_MIN = 1;
const KICK_COOLDOWN_MS = 30000;
const INPUT_HZ = 60;
const INPUT_TOLERANCE = 1.08;      
const INPUT_SLACK = 180;            
const INPUT_POINTS = 6;
const INPUT_REFLAG_MS = 30000;
const SNAP_MIN = 0.9;                
const SNAP_ERR = 0.03;               
const SNAP_MIN_DIST = 150;          
const SNAP_FIRE_WINDOW = 6;         
const SNAP_COUNT = 8;               
const SNAP_WINDOW_MS = 45000;       
const SNAP_POINTS = 3;

const LOCK_SAMPLES = 40;           
const LOCK_ERR = 0.025;          
const LOCK_RATIO = 0.85;             
const LOCK_MIN_DIST = 200;
const LOCK_POINTS = 4;

const LAG_TICKS = [0, 6, 12];

const TAU = Math.PI * 2;
const MAX_TRACKED = 5000;

const hooks = {
    report: () => {},                
    kick: () => {},                
    ban: () => {},                  
    exempt: () => false              
};

const records = new Map();           
const states = new WeakMap();        
function attach(fns) {
    Object.assign(hooks, fns);
}

function angDiff(a, b) {
    let d = (a - b) % TAU;
    if (d > Math.PI) d -= TAU;
    else if (d < -Math.PI) d += TAU;
    return Math.abs(d);
}

function stateOf(p, now) {
    let st = states.get(p);
    if (!st) {
        st = { t0: now, count: 0, rateFlagAt: 0, lastA: null, pend: 0, snaps: [], lock: [] };
        states.set(p, st);
    }
    return st;
}

function addPoints(username, points, kind, detail) {
    const now = Date.now();
    const key = String(username).toLowerCase();
    let r = records.get(key);
    if (!r) {
        r = { score: 0, at: now, level: 0, lastKick: 0 };
        records.set(key, r);
    }
    r.score = Math.max(0, r.score - (now - r.at) / 60000 * DECAY_PER_MIN) + points;
    r.at = now;
    const score = Math.round(r.score * 10) / 10;
    L.warn('cheat_flag', Object.assign({ user: username, kind, points, score, mode: MODE }, detail));

    if (r.score < REPORT_AT) {
        r.level = 0;
        return;
    }
    const text = kind + ' (score ' + score + ')';
    if (r.level < 1) {
        r.level = 1;
        later(() => hooks.report(username, text));
    }
    if (r.score >= BAN_AT && MODE === 'ban') {
        if (r.level < 3) {
            r.level = 3;
            later(() => hooks.ban(username, 'Cheating (detected automatically)'));
        }
    } else if (r.score >= KICK_AT) {
        if (r.level < 2) {
            r.level = 2;
            later(() => hooks.report(username, 'HIGH SUSPICION: ' + text));
        }
        if (MODE !== 'log' && Date.now() - r.lastKick > KICK_COOLDOWN_MS) {
            r.lastKick = Date.now();
            later(() => hooks.kick(username, 'You were removed for suspicious activity'));
        }
    }
}

function later(fn) {
    setImmediate(() => {
        try {
            fn();
        } catch (err) {
            L.warn('cheat_action_error', { error: String(err && err.message) });
        }
    });
}

function bestError(room, p, angle, minDist) {
    let best = null;
    for (const e of room.players.values()) {
        if (e === p || e.left || e.st !== 'alive' || e.team === p.team) continue;
        const dist = Math.hypot(e.x - p.x, e.y - p.y);
        if (dist < minDist) continue;
        for (const lag of LAG_TICKS) {
            const ex = e.x - (e.vx || 0) * lag;
            const ey = e.y - (e.vy || 0) * lag;
            const err = angDiff(angle, Math.atan2(ey - p.y, ex - p.x));
            if (best === null || err < best) best = err;
        }
    }
    return best;
}

function checkInputRate(p, st, now) {
    const allowed = (now - st.t0) / 1000 * INPUT_HZ * INPUT_TOLERANCE + INPUT_SLACK;
    if (st.count > allowed && now - st.rateFlagAt > INPUT_REFLAG_MS) {
        st.rateFlagAt = now;
        const perSec = Math.round(st.count / Math.max(1, (now - st.t0) / 1000));
        addPoints(p.username, INPUT_POINTS, 'input_rate', { perSecond: perSec });
    }
}

function recordSnapShot(p, st, now) {
    st.pend = 0;
    st.snaps.push(now);
    while (st.snaps.length && now - st.snaps[0] > SNAP_WINDOW_MS) st.snaps.shift();
    if (st.snaps.length >= SNAP_COUNT) {
        st.snaps.length = 0;
        addPoints(p.username, SNAP_POINTS, 'snap_aim', {});
    }
}

function onInput(room, p, inp, shot, now) {
    if (hooks.exempt(p.username)) return;
    const st = stateOf(p, now);
    st.count++;
    checkInputRate(p, st, now);
    const live = room.category === 'normal' && room.phase === 'live' && (!room.rd || room.rd.ph === 'live') && p.st === 'alive';
    const prev = st.lastA;
    st.lastA = inp.a;
    if (!live) {
        st.pend = 0;
        return;
    }

    const firing = !!(inp.f || inp.j || inp.s || inp.b);

    if (st.pend > 0) {
        st.pend--;
        if (firing) recordSnapShot(p, st, now);
    }
    if (prev !== null && angDiff(inp.a, prev) >= SNAP_MIN) {
        const err = bestError(room, p, inp.a, SNAP_MIN_DIST);
        if (err !== null && err <= SNAP_ERR) {
            if (firing) recordSnapShot(p, st, now);
            else st.pend = SNAP_FIRE_WINDOW;
        }
    }

    if (shot) {
        const err = bestError(room, p, inp.a, LOCK_MIN_DIST);
        if (err !== null) {
            st.lock.push(err <= LOCK_ERR ? 1 : 0);
            if (st.lock.length > LOCK_SAMPLES) st.lock.shift();
            if (st.lock.length === LOCK_SAMPLES) {
                const exact = st.lock.reduce((a, b) => a + b, 0);
                if (exact / LOCK_SAMPLES >= LOCK_RATIO) {
                    st.lock.length = 0;
                    addPoints(p.username, LOCK_POINTS, 'aim_lock', { exact, of: LOCK_SAMPLES });
                }
            }
        }
    }
}

function scoreOf(username) {
    const r = records.get(String(username).toLowerCase());
    if (!r) return 0;
    return Math.max(0, r.score - (Date.now() - r.at) / 60000 * DECAY_PER_MIN);
}

function forgive(username) {
    records.delete(String(username).toLowerCase());
}

function stats() {
    const top = [];
    for (const [name] of records) {
        const s = scoreOf(name);
        if (s >= 1) top.push({ user: name, score: Math.round(s * 10) / 10 });
    }
    top.sort((a, b) => b.score - a.score);
    return { mode: MODE, tracked: records.size, suspects: top.slice(0, 10) };
}

setInterval(() => {
    for (const [k] of records) if (scoreOf(k) < 0.5) records.delete(k);
    if (records.size > MAX_TRACKED) records.clear();
}, 600000).unref();

module.exports = { attach, onInput, scoreOf, forgive, stats };