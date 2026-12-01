const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

let L = null;
try {
    L = require('./11-logging');
} catch (err) {
    L = null;
}

const REQUIRE_PASSWORD_LOGIN = true;
const ELEVATION_MS = 12 * 60 * 60 * 1000;
const STRIKE_WINDOW_MS = 10 * 60 * 1000;
const STRIKE_LIMIT = 5;
const AUDIT_DIR = path.join(__dirname, '..', 'logs');
const AUDIT_FILE = path.join(AUDIT_DIR, 'admin-audit.log');
const AUDIT_MAX_BYTES = 5 * 1024 * 1024;
const LOOPBACK = new Set(['127.0.0.1', '::1', '::ffff:127.0.0.1', 'localhost']);
const LIMITS = {
    ban: [5, 60000],
    unban: [10, 60000],
    kick: [15, 60000],
    announce: [3, 60000],
    givecredits: [10, 60000],
    nuke: [10, 60000],
    boss: [10, 60000]
};
const DEFAULT_LIMIT = [60, 60000];
const REJECTED_NAME = 'Username already taken';

const elevated = new Map();
const strikes = new Map();
const usage = new Map();

function log(level, event, data) {
    try {
        if (L && typeof L[level] === 'function') {
            L[level](event, data || {});
            return;
        }
    } catch (err) {
    }
    console.log(`[ADMIN ${level}] ${event}`, data || '');
}

function sameSecret(a, b) {
    const x = crypto.createHash('sha256').update(String(a)).digest();
    const y = crypto.createHash('sha256').update(String(b)).digest();
    return crypto.timingSafeEqual(x, y);
}

function isStaffName(name, staffMap) {
    const lower = String(name).toLowerCase();
    return Object.keys(staffMap).some(key => key.toLowerCase() === lower);
}

function checkRegister(name, ip, setupKey, staffMap) {
    if (typeof name !== 'string' || !isStaffName(name, staffMap)) return null;
    const key = process.env.STAFF_SETUP_KEY;
    if (key) {
        if (typeof setupKey === 'string' && sameSecret(setupKey, key)) return null;
        log('warn', 'staff_name_register_blocked', { name, ip });
        return REJECTED_NAME;
    }
    if (LOOPBACK.has(String(ip))) return null;
    log('warn', 'staff_name_register_blocked', { name, ip });
    return REJECTED_NAME;
}

function auditStaff(staffMap, findUser) {
    for (const name of Object.keys(staffMap)) {
        if (!findUser(name)) {
            console.log(`STAFF WARNING: "${name}" (${staffMap[name]}) has no account yet. The name is reserved and can only be registered from this computer.`);
            log('warn', 'staff_unregistered', { name, role: staffMap[name] });
        }
    }
}

function markElevated(socketId) {
    elevated.set(socketId, Date.now());
}

function releaseElevation(socketId) {
    elevated.delete(socketId);
}

function isElevated(socketId) {
    if (!REQUIRE_PASSWORD_LOGIN) return true;
    const at = elevated.get(socketId);
    if (at === undefined) return false;
    if (Date.now() - at > ELEVATION_MS) {
        elevated.delete(socketId);
        return false;
    }
    return true;
}

function addStrike(user, now) {
    const key = String(user).toLowerCase();
    const list = (strikes.get(key) || []).filter(t => now - t <= STRIKE_WINDOW_MS);
    list.push(now);
    strikes.set(key, list);
    if (strikes.size > 2000) strikes.delete(strikes.keys().next().value);
    return list.length;
}

function withinLimit(user, cmd, now) {
    const rule = hasOwn(LIMITS, cmd) ? LIMITS[cmd] : DEFAULT_LIMIT;
    const key = `${String(user).toLowerCase()}:${cmd}`;
    const list = (usage.get(key) || []).filter(t => now - t <= rule[1]);
    if (list.length >= rule[0]) {
        usage.set(key, list);
        return false;
    }
    list.push(now);
    usage.set(key, list);
    if (usage.size > 4000) usage.delete(usage.keys().next().value);
    return true;
}

function hasOwn(target, key) {
    return typeof key === 'string' && Object.prototype.hasOwnProperty.call(target, key);
}

function gate(input) {
    const now = Date.now();
    const { user, cmd, role, minRole, levels, elevated: isUp } = input;
    if (!role || !hasOwn(levels, role)) {
        const count = addStrike(user, now);
        log('warn', 'admin_probe', { user, cmd, strikes: count });
        if (count >= STRIKE_LIMIT) {
            log('warn', 'admin_probe_blocked', { user });
            return { ok: false, error: 'No permission', drop: true };
        }
        return { ok: false, error: 'No permission' };
    }
    if (!hasOwn(levels, minRole) || levels[role] < levels[minRole]) {
        return { ok: false, error: 'No permission' };
    }
    if (!isUp) {
        return { ok: false, error: 'Log out and sign in with your password to use staff tools' };
    }
    if (!withinLimit(user, cmd, now)) {
        log('warn', 'admin_rate_limited', { user, cmd });
        return { ok: false, error: 'Slow down' };
    }
    return { ok: true };
}

function record(entry) {
    try {
        fs.mkdirSync(AUDIT_DIR, { recursive: true, mode: 0o700 });
        try {
            if (fs.statSync(AUDIT_FILE).size > AUDIT_MAX_BYTES) {
                fs.renameSync(AUDIT_FILE, AUDIT_FILE.replace(/\.log$/, '.1.log'));
            }
        } catch (err) {
        }
        const line = JSON.stringify({ time: new Date().toISOString(), ...entry }) + '\n';
        fs.appendFile(AUDIT_FILE, line, { mode: 0o600 }, (err) => {
            if (err) log('warn', 'audit_write_failed', { message: err.message });
        });
    } catch (err) {
        log('warn', 'audit_write_failed', { message: err.message });
    }
}

function cleanText(value, max, keepLines) {
    if (typeof value !== 'string') return '';
    let text = value
        .replace(/[\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]/g, '')
        .replace(/[<>]/g, '');
    if (keepLines) {
        text = text
            .replace(/\r\n?/g, '\n')
            .replace(/[\u0000-\u0009\u000b-\u001f\u007f]/g, ' ')
            .replace(/[ \t]+/g, ' ')
            .replace(/\n{3,}/g, '\n\n');
    } else {
        text = text.replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ');
    }
    return text.trim().slice(0, max);
}

function loginPolicy(isStaff) {
    return isStaff ? { maxFails: 4, lockMs: 10 * 60 * 1000 } : { maxFails: 6, lockMs: 60 * 1000 };
}

module.exports = {
    checkRegister,
    auditStaff,
    markElevated,
    releaseElevation,
    isElevated,
    gate,
    record,
    cleanText,
    loginPolicy
};