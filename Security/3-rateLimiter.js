'use strict';

const L = require('./11-logging');
const D = require('./10-ddosResilience');

const IP_TOTAL_PER_SEC = Number(process.env.IP_TOTAL_PER_SEC) || 400; 
const ABUSE_DENIALS = 150;        
const ABUSE_WINDOW_MS = 10000;    
const ABUSE_STRIKES = 3;          
const ABUSE_STRIKE_WINDOW_MS = 600000;
const MAX_TRACKED = 50000;

const BUDGETS = {
    'auth:login':      { max: 20, windowMs: 60000,   by: 'ip' },
    'auth:register':   { max: 10, windowMs: 600000,  by: 'ip' },
    'auth:resume':     { max: 30, windowMs: 60000,   by: 'ip' },
    'dev:join':        { max: 10, windowMs: 60000,   by: 'ip' },
    'friends:search':  { max: 40, windowMs: 60000,   by: 'user' },
    'friends:request': { max: 15, windowMs: 60000,   by: 'user' },
    'friends:accept':  { max: 30, windowMs: 60000,   by: 'user' },
    'friends:remove':  { max: 30, windowMs: 60000,   by: 'user' },
    'shop:buy':        { max: 30, windowMs: 60000,   by: 'user' },
    'shop:equip':      { max: 60, windowMs: 60000,   by: 'user' },
    'profile:avatar':  { max: 20, windowMs: 60000,   by: 'user' },
    'lobby:create':    { max: 10, windowMs: 60000,   by: 'user' },
    'lobby:join':      { max: 20, windowMs: 60000,   by: 'user' },   
    'lobby:invite':    { max: 30, windowMs: 60000,   by: 'user' },
    'lobby:kick':      { max: 30, windowMs: 60000,   by: 'user' },
    'queue:join':      { max: 20, windowMs: 60000,   by: 'user' },
    'browser:list':    { max: 30, windowMs: 60000,   by: 'user' },
    'news:post':       { max: 5,  windowMs: 60000,   by: 'user' },
    'admin:cmd':       { max: 60, windowMs: 60000,   by: 'user' }
};

const LOOPBACK = new Set(['127.0.0.1', '::1', 'unknown']);
const isLoopback = (ip) => LOOPBACK.has(ip);

const ipBuckets = new Map();     
const budgetCounts = new Map();  
const deniedByEvent = Object.create(null);
let deniedTotal = 0;

function createLimiter({ id, ip, getUser, onAbuse }) {
    const buckets = new Map();          
    const ctx = { denied: 0, start: 0 };
    const local = isLoopback(ip);

    function deny(event, severe) {
        const now = Date.now();
        deniedTotal++;
        deniedByEvent[event] = (deniedByEvent[event] || 0) + 1;
        if (now - ctx.start > ABUSE_WINDOW_MS) {
            ctx.start = now;
            ctx.denied = 0;
        }
        ctx.denied++;
        if (severe || ctx.denied === ABUSE_DENIALS) {
            const user = getUser();
            L.warn('rate_abuse', { ip, user, event }, 'abuse:' + id);
            const strikes = L.strike('rl:' + ip, 'rate_abuse', ABUSE_STRIKES, ABUSE_STRIKE_WINDOW_MS);
            if (!local && strikes === ABUSE_STRIKES) D.blockIp(ip, 'rate_abuse');
            onAbuse();
        }
        return false;
    }

    return function allow(event, perSecond) {
        const now = Date.now();
        const capacity = Math.max(1, perSecond * 2);
        let b = buckets.get(event);
        if (!b) {
            b = { tokens: capacity, at: now };
            buckets.set(event, b);
        }
        b.tokens = Math.min(capacity, b.tokens + (now - b.at) / 1000 * perSecond);
        b.at = now;
        if (b.tokens < 1) return deny(event, event === '*');
        b.tokens -= 1;

        if (event === '*') {
            if (local) return true;
            let ib = ipBuckets.get(ip);
            if (!ib) {
                ib = { tokens: IP_TOTAL_PER_SEC * 2, at: now };
                ipBuckets.set(ip, ib);
            }
            ib.tokens = Math.min(IP_TOTAL_PER_SEC * 2, ib.tokens + (now - ib.at) / 1000 * IP_TOTAL_PER_SEC);
            ib.at = now;
            if (ib.tokens < 1) return deny('*ip', true);
            ib.tokens -= 1;
            return true;
        }

        const rule = BUDGETS[event];
        if (rule) {
            const user = rule.by === 'user' ? getUser() : null;
            const who = user ? 'u:' + String(user).toLowerCase() : (local ? 's:' + id : 'i:' + ip);
            const key = event + '|' + who;
            let e = budgetCounts.get(key);
            if (!e || now - e.start > rule.windowMs) {
                e = { start: now, n: 0, ms: rule.windowMs };
                budgetCounts.set(key, e);
            }
            e.n++;
            if (e.n > rule.max) return deny(event, false);
        }
        return true;
    };
}


function stats() {
    return { denied: deniedTotal, byEvent: { ...deniedByEvent }, trackedIps: ipBuckets.size, budgets: budgetCounts.size };
}

setInterval(() => {
    const now = Date.now();
    for (const [k, b] of ipBuckets) if (now - b.at > 60000) ipBuckets.delete(k);
    for (const [k, e] of budgetCounts) if (now - e.start > e.ms) budgetCounts.delete(k);
    for (const m of [ipBuckets, budgetCounts]) if (m.size > MAX_TRACKED) m.clear();
}, 30000).unref();

module.exports = { createLimiter, stats, BUDGETS };