'use strict';

const crypto = require('crypto');
const { promisify } = require('util');
const L = require('./11-logging');
const D = require('./10-ddosResilience');

const scryptAsync = promisify(crypto.scrypt);
const MIN_PASSWORD = 8;                     
const MAX_PASSWORD = 128;
const PAIR_FAILS = 5;                         
const PAIR_LOCK_MS = [60000, 300000, 900000]; 
const IP_FAILS = 15;                        
const IP_WINDOW_MS = 600000;                  
const USER_FAILS = 30;                        
const USER_WINDOW_MS = 3600000;              
const USER_LOCK_MS = 600000;                 
const REG_PER_IP = Number(process.env.REG_PER_IP) || 3;  
const REG_WINDOW_MS = 3600000;
const MAX_HASHING = 3;                        
const MAX_WAITING = 20;                      
const MAX_TRACKED = 20000;

const LOOPBACK = new Set(['127.0.0.1', '::1', 'unknown']);
const COMMON = new Set([
    'password', 'password1', 'password123', '12345678', '123456789', '1234567890',
    'qwerty123', 'qwertyuiop', '11111111', 'iloveyou', 'letmein1', 'admin123',
    'welcome1', 'abc12345', '1q2w3e4r', 'neonsurvival'
]);
const RESERVED = [
    'admin', 'administrator', 'owner', 'moderator', 'mod', 'staff', 'server', 'system',
    'support', 'developer', 'dev', 'neon', 'neonsurvival', 'null', 'undefined',
    'anonymous', 'guest', 'root', 'official', 'bot'
];
const LEET = { '0': 'o', '1': 'i', '3': 'e', '4': 'a', '5': 's', '7': 't', '@': 'a', '$': 's', '!': 'i', '|': 'i' };

const pairs = new Map();     
const ipFails = new Map();    
const userFails = new Map(); 
const regs = new Map();       
const tokenIndex = new Map(); 

const keyOf = (name) => String(name).toLowerCase().slice(0, 64);
const isLoopback = (ip) => LOOPBACK.has(ip);

function overLimit(map, key, limit, windowMs) {
    const now = Date.now();
    let e = map.get(key);
    if (!e || now - e.start > windowMs) {
        e = { start: now, n: 0, until: 0 };
        map.set(key, e);
    }
    e.n++;
    return e.n > limit;
}

const waitText = (ms) => 'Too many attempts. Try again in ' + Math.ceil(ms / 1000) + ' seconds';

function loginAllowed(username, ip) {
    const now = Date.now();
    const user = keyOf(username);
    const u = userFails.get(user);
    if (u && u.until > now) return { ok: false, error: waitText(u.until - now) };
    const p = pairs.get(user + '|' + ip);
    if (p && p.until > now) return { ok: false, error: waitText(p.until - now) };
    return { ok: true };
}

function loginFailed(username, ip) {
    const now = Date.now();
    const user = keyOf(username);
    const pk = user + '|' + ip;
    let p = pairs.get(pk) || { fails: 0, until: 0, level: 0, at: 0 };
    p.fails++;
    p.at = now;
    if (p.fails >= PAIR_FAILS) {
        const ms = PAIR_LOCK_MS[Math.min(p.level, PAIR_LOCK_MS.length - 1)];
        p.level++;
        p.fails = 0;
        p.until = now + ms;
        L.warn('login_pair_locked', { user, ip, seconds: ms / 1000 });
    }
    pairs.set(pk, p);

    if (!isLoopback(ip) && overLimit(ipFails, ip, IP_FAILS, IP_WINDOW_MS)) {
        ipFails.delete(ip);
        D.blockIp(ip, 'login_bruteforce');
    }

    if (overLimit(userFails, user, USER_FAILS, USER_WINDOW_MS)) {
        const u = userFails.get(user);
        u.until = now + USER_LOCK_MS;
        u.n = 0;
        L.warn('login_account_locked', { user, minutes: USER_LOCK_MS / 60000 });
    }
}

function loginSucceeded(username, ip) {
    pairs.delete(keyOf(username) + '|' + ip);
}

function registerAllowed(ip) {
    if (isLoopback(ip)) return { ok: true };   
    const e = regs.get(ip);
    if (e && Date.now() - e.start <= REG_WINDOW_MS && e.n >= REG_PER_IP) {
        return { ok: false, error: 'Too many accounts created from your network. Try again later' };
    }
    return { ok: true };
}

function registerDone(ip) {
    if (isLoopback(ip)) return;
    overLimit(regs, ip, REG_PER_IP, REG_WINDOW_MS);
}

function checkPassword(password, username) {
    if (typeof password !== 'string') return 'Invalid password';
    if (password.length < MIN_PASSWORD) return 'Password must be at least ' + MIN_PASSWORD + ' characters';
    if (password.length > MAX_PASSWORD) return 'Password must be at most ' + MAX_PASSWORD + ' characters';
    const lower = password.toLowerCase();
    if (COMMON.has(lower)) return 'That password is too common';
    if (/^(.)\1+$/.test(password)) return 'Password cannot be one repeated character';
    const name = String(username || '').toLowerCase();
    if (name.length >= 3 && lower.includes(name)) return 'Password cannot contain your username';
    return null;
}

function skeleton(name) {
    return String(name).toLowerCase()
        .replace(/[013457@$!|]/g, c => LEET[c])
        .replace(/l/g, 'i')            
        .replace(/[^a-z]/g, '')
        .replace(/(.)\1+/g, '$1');
}

const RESERVED_SK = new Set(RESERVED.map(skeleton));

function reservedReason(username, staffNames) {
    const sk = skeleton(username);
    if (RESERVED_SK.has(sk)) return 'That username is reserved';
    for (const staff of staffNames || []) {
        if (sk === skeleton(staff) && String(username).toLowerCase() !== String(staff).toLowerCase()) {
            return 'That username is too similar to a staff member';
        }
    }
    return null;
}

let active = 0;
const waiting = [];

function acquire() {
    if (active < MAX_HASHING) {
        active++;
        return Promise.resolve(true);
    }
    if (waiting.length >= MAX_WAITING) return Promise.resolve(false);
    return new Promise(resolve => waiting.push(resolve));
}

function release() {
    const next = waiting.shift();
    if (next) next(true);  
    else active--;
}

async function gate(fn) {
    if (!(await acquire())) return { busy: true };
    try {
        return { value: await fn() };
    } finally {
        release();
    }
}

const FAKE_SALT = crypto.randomBytes(16);
async function dummyVerify(password) {
    await scryptAsync(String(password).slice(0, MAX_PASSWORD), FAKE_SALT, 64);
    return false;
}

function indexToken(user) {
    if (user && user.tokenHash) tokenIndex.set(user.tokenHash, user.username);
}

function unindexToken(hash) {
    if (hash) tokenIndex.delete(hash);
}

function buildTokenIndex(users) {
    tokenIndex.clear();
    for (const name of Object.keys(users)) indexToken(users[name]);
}

function findByToken(users, hash) {
    const name = tokenIndex.get(hash);
    const user = name ? users[name] : null;
    return user && user.tokenHash === hash ? user : null;   // double-check, so stale entries are harmless
}

function countLegacy(users) {
    let n = 0;
    for (const name of Object.keys(users)) {
        if (typeof users[name].password !== 'string' || !users[name].password.startsWith('scrypt$')) n++;
    }
    if (n > 0) L.warn('legacy_passwords', { count: n });
    return n;
}

setInterval(() => {
    const now = Date.now();
    for (const [k, p] of pairs) if (p.until < now && now - p.at > 3600000) pairs.delete(k);
    for (const [k, e] of ipFails) if (now - e.start > IP_WINDOW_MS) ipFails.delete(k);
    for (const [k, e] of userFails) if (e.until < now && now - e.start > USER_WINDOW_MS) userFails.delete(k);
    for (const [k, e] of regs) if (now - e.start > REG_WINDOW_MS) regs.delete(k);
    for (const m of [pairs, ipFails, userFails, regs]) if (m.size > MAX_TRACKED) m.clear();
}, 60000).unref();

module.exports = {
    loginAllowed, loginFailed, loginSucceeded,
    registerAllowed, registerDone,
    checkPassword, reservedReason,
    gate, dummyVerify,
    indexToken, unindexToken, buildTokenIndex, findByToken,
    countLegacy
};