'use strict';

const L = require('./11-logging');


const MAX_BALANCE = 1000000;   
const MAX_PER_MATCH = 2500;    
const MAX_PER_HOUR = 6000;      
const MIN_MATCH_MS = 30000;     
const BIG_PAYOUT = 2000;    
const HOUR_MS = 3600000;

const earned = new Map();    


function isMoney(n) {
    return Number.isSafeInteger(n) && n >= 0 && n <= MAX_BALANCE;
}

function ledger(user, type, amount, before, reason) {
    L.info('economy', { user: user.username, type, amount, before, after: user.credits, reason });
}

function priceOf(weapon) {
    const p = weapon && weapon.price;
    return Number.isSafeInteger(p) && p > 0 ? p : -1;
}

function spend(user, price, reason) {
    if (!Number.isSafeInteger(price) || price <= 0) {
        L.warn('economy_bad_price', { user: user.username, price, reason });
        return false;
    }
    if (!isMoney(user.credits) || user.credits < price) return false;
    const before = user.credits;
    user.credits -= price;
    ledger(user, 'spend', price, before, reason);
    return true;
}

function matchPayout(user, requested, matchMs, isZombie, reason) {
    if (!Number.isSafeInteger(requested) || requested <= 0) return 0;

    if (!isZombie && matchMs < MIN_MATCH_MS) {
        L.warn('economy_short_match', { user: user.username, matchMs, requested }, 'short:' + user.username);
        return 0;
    }

    const now = Date.now();
    let e = earned.get(user.username);
    if (!e || now - e.start > HOUR_MS) {
        e = { start: now, total: 0 };
        earned.set(user.username, e);
    }

    const granted = Math.max(0, Math.min(
        requested,
        MAX_PER_MATCH,
        MAX_PER_HOUR - e.total,
        MAX_BALANCE - user.credits
    ));

    if (granted < requested) {
        L.warn('economy_capped', { user: user.username, requested, granted }, 'cap:' + user.username);
        L.strike('econ:' + user.username, 'payout_capped', 5, HOUR_MS);
    }
    if (granted === 0) return 0;

    const before = user.credits;
    user.credits += granted;
    e.total += granted;
    if (granted >= BIG_PAYOUT) L.warn('economy_big_payout', { user: user.username, granted, reason });
    ledger(user, 'earn', granted, before, reason);
    return granted;
}

function adminGrant(user, amount, by) {
    if (!Number.isSafeInteger(amount) || amount <= 0) return 0;
    const granted = Math.min(amount, MAX_BALANCE - user.credits);
    if (granted <= 0) return 0;
    const before = user.credits;
    user.credits += granted;
    ledger(user, 'admin_grant', granted, before, 'by:' + by);
    return granted;
}

function auditUser(user) {
    let fixes = 0;
    if (!isMoney(user.credits)) {
        const fixed = Number.isFinite(user.credits) ? Math.max(0, Math.min(MAX_BALANCE, Math.floor(user.credits))) : 0;
        L.warn('economy_repaired', { user: user.username, was: user.credits, now: fixed });
        user.credits = fixed;
        fixes++;
    }
    if (Array.isArray(user.owned)) {
        const unique = [...new Set(user.owned)];
        if (unique.length !== user.owned.length) {
            L.warn('economy_duplicate_items', { user: user.username });
            user.owned = unique;
            fixes++;
        }
    }
    return fixes;
}

function auditAll(users) {
    let fixes = 0;
    for (const name of Object.keys(users)) fixes += auditUser(users[name]);
    return fixes;
}

setInterval(() => {
    const now = Date.now();
    for (const [k, e] of earned) if (now - e.start > HOUR_MS) earned.delete(k);
}, 60000).unref();

module.exports = { MAX_BALANCE, priceOf, spend, matchPayout, adminGrant, auditUser, auditAll };