'use strict';

const L = require('./11-logging');

const ENFORCE = process.env.VALIDATE_MODE !== 'log';
const BAD_LIMIT = 15;                 
const BAD_WINDOW_MS = 60000;         
const MAX_TRACKED = 20000;
const INPUT_BATCH_KEEP = 64;         
const INPUT_BATCH_MAX = 256;         
const INPUT_ENTRY_MAX = 8;         

const BAD_CHARS_RE = /[\u0000-\u001f\u007f-\u009f\u00ad\u034f\u061c\u115f\u1160\u17b4\u17b5\u180e\u200b-\u200f\u202a-\u202e\u2060-\u206f\u3164\ufeff\uffa0]/;
const BAD_CHARS_KEEP_NEWLINE_RE = /[\u0000-\u0009\u000b-\u001f\u007f-\u009f\u00ad\u034f\u061c\u115f\u1160\u17b4\u17b5\u180e\u200b-\u200f\u202a-\u202e\u2060-\u206f\u3164\ufeff\uffa0]/g;
const BAD_CHARS_G_RE = new RegExp(BAD_CHARS_RE.source, 'g');
const ID_RE = /^[A-Za-z0-9_-]*$/;
const BAD = Symbol('bad');

function cleanText(s, multiline) {
    if (multiline) {
        return s.replace(/\r\n?/g, '\n').replace(/\t/g, ' ').replace(BAD_CHARS_KEEP_NEWLINE_RE, '').replace(/\n{3,}/g, '\n\n').trim();
    }
    return s.replace(/\s+/g, ' ').replace(BAD_CHARS_G_RE, '').trim();
}

const KINDS = {
    id: (r, s) => (typeof r === 'string' && r.length <= s.max && ID_RE.test(r)) ? r : BAD,
    str: (r, s) => (typeof r === 'string' && r.length <= s.max && !BAD_CHARS_RE.test(r)) ? r : BAD,
    text: (r, s) => (typeof r === 'string' && r.length <= s.max * 4) ? cleanText(r, s.multi).slice(0, s.max) : BAD,
    raw: (r, s) => (typeof r === 'string' && r.length <= s.max) ? r : BAD,
    bool: (r) => (typeof r === 'boolean' ? r : BAD),
    int: (r, s) => (Number.isInteger(r) && r >= s.min && r <= s.max) ? r : BAD,
    flag: (r) => (typeof r === 'boolean' || r === 0 || r === 1 || r === 'true' || r === 'false') ? r : BAD,

    list: (r, s) => {
        if (!Array.isArray(r) || r.length > s.max) return BAD;
        const out = [];
        for (const item of r) {
            if (item === null || item === undefined) {
                out.push('');
                continue;
            }
            const v = KINDS[s.of.t](item, s.of);
            if (v === BAD) return BAD;
            out.push(v);
        }
        return out;
    }
};

const id = (max) => ({ t: 'id', max });
const str = (max) => ({ t: 'str', max });
const text = (max, multi) => ({ t: 'text', max, multi: !!multi });
const raw = (max) => ({ t: 'raw', max });
const bool = { t: 'bool' };
const flag = { t: 'flag' };
const int = (min, max) => ({ t: 'int', min, max });
const list = (of, max) => ({ t: 'list', of, max });

const NONE = 'none';     
const INPUTS = 'inputs';   

const SCHEMAS = new Map(Object.entries({
    'hello': NONE,
    'ping:c': NONE,
    'auth:logout': NONE,
    'friends:list': NONE,
    'queue:leave': NONE,
    'lobby:leave': NONE,
    'lobby:start': NONE,
    'match:leave': NONE,
    'dev:stats': NONE,
    'dev:servers': NONE,
    'news:list': NONE,
    'tournament:list': NONE,
    'history:get': NONE,
    'chat:history': NONE,

    'in': INPUTS,

    'auth:login': { username: raw(64), password: raw(128) },
    'auth:register': { username: raw(64), password: raw(128) },
    'auth:resume': { token: raw(256) },

    'profile:avatar': { avatar: int(0, 999) },
    'profile:customize': { slot: id(16), id: str(48) },
    'shop:buy': { id: id(32) },
    'shop:equip': { id: id(32) },

    'friends:search': { q: str(64) },
    'friends:request': { username: str(32) },
    'friends:accept': { username: str(32) },
    'friends:decline': { username: str(32) },
    'friends:cancel': { username: str(32) },
    'friends:remove': { username: str(32) },

    'queue:join': { mode: id(32), ranked: flag, queueType: id(16), type: id(16), queue: id(16) },

    'lobby:create': { category: id(16), public: bool, isPublic: bool },
    'lobby:join': { code: str(16) },
    'lobby:set': { mode: id(32), mapId: id(32), public: bool },
    'lobby:settings': { mode: id(32), mapId: id(32), public: bool },
    'lobby:ready': { ready: bool },
    'lobby:team': { team: int(0, 1) },
    'lobby:kick': { username: str(32) },
    'lobby:invite': { username: str(32) },
    'browser:list': { category: id(16) },

    'match:buy': { kind: id(16), id: id(32) },
    'match:ready': { ready: bool },
    'match:loadout': { lo: list(id(32), 8) },

    'dev:join': { code: id(16) },
    'admin:cmd': { cmd: id(24), target: text(32), arg: text(120) },
    'leaderboard:get': { board: id(16), sort: id(16) },

    'tournament:register': { id: id(32), team: list(str(32), 3) },
    'tournament:leave': { id: id(32) },
    'tournament:bracket': { id: id(32) },
    'tournament:dbgnew': { mode: id(16) },

    'news:post': { title: text(60), body: text(500, true) },
    'chat:send': { text: raw(2000) }
}));

const has = (obj, key) => Object.prototype.hasOwnProperty.call(obj, key);

const counters = { invalid: 0, byEvent: Object.create(null) };
const bad = new Map();     // socket id -> { start, n }

function noteBad(socketId) {
    const now = Date.now();
    let e = bad.get(socketId);
    if (!e || now - e.start > BAD_WINDOW_MS) {
        e = { start: now, n: 0 };
        bad.set(socketId, e);
    }
    e.n++;
    if (e.n >= BAD_LIMIT) {
        bad.delete(socketId);
        return true;
    }
    return false;
}

function check(event, data) {
    const schema = SCHEMAS.get(event);
    if (schema === undefined) {
        L.warn('validation_no_schema', { event }, 'noschema:' + event);
        return { ok: true, data };
    }
    if (schema === NONE) return { ok: true, data: {} };

    if (schema === INPUTS) {
        if (!Array.isArray(data) || data.length > INPUT_BATCH_MAX) return { ok: false, why: 'batch' };
        const keep = data.length > INPUT_BATCH_KEEP ? data.slice(0, INPUT_BATCH_KEEP) : data;
        for (let i = 0; i < keep.length; i++) {
            const e = keep[i];
            if (!Array.isArray(e) || e.length > INPUT_ENTRY_MAX) return { ok: false, why: 'entry' };
        }
        return { ok: true, data: keep };
    }

    const src = data !== null && typeof data === 'object' && !Array.isArray(data) ? data : {};
    const out = {};
    for (const key of Object.keys(schema)) {
        if (!has(src, key)) continue;
        const value = src[key];
        if (value === undefined || value === null) continue;
        const spec = schema[key];
        const clean = KINDS[spec.t](value, spec);
        if (clean === BAD) return { ok: false, why: key };
        out[key] = clean;
    }
    return { ok: true, data: out };
}

function validate(socket, event, data) {
    const result = check(event, data);
    if (result.ok) return result;

    counters.invalid++;
    counters.byEvent[event] = (counters.byEvent[event] || 0) + 1;
    L.warn('invalid_payload', { event, field: result.why, ip: L.getIp(socket), enforced: ENFORCE }, socket.id + ':' + event);

    if (!ENFORCE) return { ok: true, data };    // log-only mode: nothing is blocked
    return { ok: false, kick: noteBad(socket.id) };
}

function stats() {
    return { enforced: ENFORCE, invalid: counters.invalid, byEvent: { ...counters.byEvent } };
}

setInterval(() => {
    const now = Date.now();
    for (const [k, e] of bad) if (now - e.start > BAD_WINDOW_MS) bad.delete(k);
    if (bad.size > MAX_TRACKED) bad.clear();
}, 60000).unref();

module.exports = { validate, check, cleanText, stats, SCHEMAS };