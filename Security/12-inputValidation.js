'use strict';

const USERNAME_RE = /^[A-Za-z0-9_-]{3,16}$/;
const LOBBY_CODE_RE = /^[A-Z0-9]{6}$/;
const WEAPON_ID_RE = /^[a-z0-9_]{1,24}$/;

function isPlainObject(v) {
    return v !== null && typeof v === 'object' && !Array.isArray(v);
}

function asObject(v) {
    return isPlainObject(v) ? v : {};
}

function isUsername(v) {
    return typeof v === 'string' && USERNAME_RE.test(v);
}

function isInt(v, min, max) {
    return Number.isInteger(v) && v >= min && v <= max;
}

function isNumber(v, min, max) {
    return typeof v === 'number' && Number.isFinite(v) && v >= min && v <= max;
}

function lobbyCode(v) {
    if (typeof v !== 'string') return '';
    const code = v.trim().toUpperCase();
    return LOBBY_CODE_RE.test(code) ? code : '';
}

function sign(v) {
    return typeof v === 'number' ? (v > 0 ? 1 : (v < 0 ? -1 : 0)) : 0;
}

function parseInputEntry(e, fallbackAngle) {
    if (!Array.isArray(e) || e.length > 8) return null;

    const seq = e[0];
    if (!isInt(seq, 0, 2147483647)) return null;

    const flags = Number.isInteger(e[4]) ? (e[4] & 7) : 0;
    const a = isNumber(e[3], -10000, 10000) ? e[3] : fallbackAngle;
    const sw = (typeof e[5] === 'string' && WEAPON_ID_RE.test(e[5])) ? e[5] : '';

    return {
        seq,
        mx: sign(e[1]),
        my: sign(e[2]),
        a,
        f: flags & 1,
        r: (flags >> 1) & 1,
        u: (flags >> 2) & 1,
        sw
    };
}

module.exports = {
    isPlainObject, asObject, isUsername, isInt, isNumber,
    lobbyCode, sign, parseInputEntry
};