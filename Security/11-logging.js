'use strict';

const fs = require('fs');
const path = require('path');


const LOG_DIR = path.join(__dirname, '..', 'logs');
fs.mkdirSync(LOG_DIR, { recursive: true });
const TRUST_PROXY = process.env.TRUST_PROXY === '1';

const MAX_FIELD = 300;         
const MAX_RECENT = 100;        
const MAX_QUEUE = 5000;        
const THROTTLE_MS = 10000;     
const SECRET_KEYS = new Set(['password', 'pass', 'token', 'tokenhash', 'secret']);

const recent = [];
const queue = [];
const throttles = new Map();
const strikes = new Map();
let flushing = false;

function logFile() {
    const day = new Date().toISOString().slice(0, 10);  
    return path.join(LOG_DIR, `security-${day}.log`);
}

function clean(value, depth = 0) {
    if (typeof value === 'string') {
        return value.replace(/[\u0000-\u001f\u007f]/g, ' ').slice(0, MAX_FIELD);
    }
    if (value === null || value === undefined) return value;
    if (typeof value === 'number' || typeof value === 'boolean') return value;
    if (depth >= 2) return '[nested]';
    if (Array.isArray(value)) return value.slice(0, 10).map(v => clean(v, depth + 1));
    if (typeof value === 'object') {
        const out = {};
        for (const key of Object.keys(value).slice(0, 20)) {
            out[key] = SECRET_KEYS.has(key.toLowerCase()) ? '[hidden]' : clean(value[key], depth + 1);
        }
        return out;
    }
    return String(value).slice(0, MAX_FIELD);
}

function write(level, event, details, throttleKey) {
    if (throttleKey) {
        const now = Date.now();
        const last = throttles.get(throttleKey) || 0;
        if (now - last < THROTTLE_MS) return;
        throttles.set(throttleKey, now);
    }
    const entry = { time: new Date().toISOString(), level, event, data: clean(details || {}) };
    recent.push(entry);
    if (recent.length > MAX_RECENT) recent.shift();
    if (queue.length >= MAX_QUEUE) queue.shift();
    queue.push(JSON.stringify(entry));
    if (level !== 'info') console.log(`[${level.toUpperCase()}] ${event}`, JSON.stringify(entry.data));
}

function flush() {
    if (flushing || queue.length === 0) return;
    const text = queue.join('\n') + '\n';
    queue.length = 0;
    flushing = true;
    fs.appendFile(logFile(), text, (err) => {
        flushing = false;
        if (err) console.log('LOG WRITE FAILED:', err.message);
    });
}

function flushSync() {
    if (queue.length === 0) return;
    try {
        fs.appendFileSync(logFile(), queue.join('\n') + '\n');
        queue.length = 0;
    } catch (err) {
        console.log('LOG WRITE FAILED:', err.message);
    }
}

const info = (event, details, throttleKey) => write('info', event, details, throttleKey);
const warn = (event, details, throttleKey) => write('warn', event, details, throttleKey);

function error(where, err) {
    write('error', 'server_error', {
        where,
        message: err && err.message ? err.message : String(err),
        stack: err && err.stack ? err.stack.split('\n').slice(0, 4).join(' | ') : ''
    });
}

function strike(key, reason, limit = 5, windowMs = 60000) {
    const now = Date.now();
    let s = strikes.get(key);
    if (!s || now - s.first > windowMs) {
        s = { count: 0, first: now };
        strikes.set(key, s);
    }
    s.count++;
    if (s.count === limit) warn('ALERT_strikes', { key, reason, count: s.count });
    return s.count;
}

function getIp(socket) {
    let ip = socket.handshake.address || 'unknown';
    if (TRUST_PROXY) {
        const fwd = socket.handshake.headers['x-forwarded-for'];
        if (typeof fwd === 'string' && fwd) ip = fwd.split(',')[0].trim();
    }
    return String(ip).replace(/^::ffff:/, '').slice(0, 64);
}

function getRecent(n = 30) {
    return recent.slice(-n).reverse();
}

setInterval(flush, 1000).unref();
setInterval(() => {
    const now = Date.now();
    for (const [k, t] of throttles) if (now - t > THROTTLE_MS) throttles.delete(k);
    for (const [k, s] of strikes) if (now - s.first > 600000) strikes.delete(k);
}, 60000).unref();

module.exports = { info, warn, error, strike, getIp, getRecent, flushSync };