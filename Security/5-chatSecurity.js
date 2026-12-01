'use strict';

const L = require('./11-logging');

const MAX_LEN = 200;                    
const BURST_COUNT = 5;                     
const BURST_MS = 10000;                   
const DUPLICATE_MS = 30000;               
const STRIKE_LIMIT = 4;                 
const STRIKE_WINDOW_MS = 60000;          
const MUTE_STEPS_MS = [2 * 60000, 10 * 60000, 30 * 60000];  
const FORGET_MS = 3600000;                

const INVISIBLE_RE = /[\u0000-\u001f\u007f-\u009f\u00ad\u034f\u061c\u115f\u1160\u17b4\u17b5\u180e\u200b-\u200f\u202a-\u202e\u2060-\u206f\u3164\ufeff\uffa0]/g;
const ZALGO_RE = /[\u0300-\u036f\u1ab0-\u1aff\u1dc0-\u1dff\u20d0-\u20ff]{3,}/g;
const REPEAT_RE = /(.)\1{4,}/gu;
const LINK_RE = /(https?:\/\/|www\.|discord\.gg|\b[a-z0-9-]{2,}\.(com|net|org|io|gg|ly|xyz|ru|tk|ml|ga|cf|gq|info|biz|me|co|cc|tv|link|click|top)\b)/i;
const IP_RE = /\b\d{1,3}(\.\d{1,3}){3}\b/;

const STRONG = ['fuck', 'shit', 'bitch', 'cunt', 'whore', 'slut', 'bastard', 'asshole', 'dickhead'];
const WHOLE = new Set(['ass', 'dick', 'cock', 'tit', 'tits']);

const LEET = { '0': 'o', '1': 'i', '3': 'e', '4': 'a', '5': 's', '7': 't', '@': 'a', '$': 's', '!': 'i' };
const collapse = (s) => s.replace(/(.)\1+/g, '$1');
const STRONG_COLLAPSED = STRONG.map(collapse);

const states = new Map();  

function stateOf(username) {
    const key = String(username).toLowerCase();
    let st = states.get(key);
    if (!st) {
        st = { times: [], recent: [], strikes: [], level: 0, mutedUntil: 0, last: 0 };
        states.set(key, st);
    }
    return st;
}

function clean(raw) {
    return raw
        .normalize('NFKC')         
        .replace(/\s+/g, ' ')           
        .replace(INVISIBLE_RE, '')
        .replace(ZALGO_RE, '')
        .replace(REPEAT_RE, '$1$1$1$1')
        .replace(/</g, '\u2039')      
        .replace(/>/g, '\u203a')
        .trim()
        .slice(0, MAX_LEN);
}

function hasBadWord(text) {
    const n = text.toLowerCase().replace(/[013457@$!]/g, c => LEET[c]);
    for (const word of n.split(/[^a-z]+/)) {
        if (word && WHOLE.has(word.replace(/(.)\1{2,}/g, '$1$1'))) return true;
    }
    const squashed = collapse(n.replace(/[^a-z]/g, ''));
    return STRONG_COLLAPSED.some(bad => squashed.includes(bad));
}

function toneDownCaps(text) {
    const letters = text.replace(/[^A-Za-z]/g, '');
    if (letters.length < 8) return text;
    const upper = letters.replace(/[^A-Z]/g, '').length;
    return upper / letters.length > 0.7 ? text.toLowerCase() : text;
}

function strike(username, st, reason) {
    const now = Date.now();
    st.strikes = st.strikes.filter(t => now - t < STRIKE_WINDOW_MS);
    st.strikes.push(now);
    if (st.strikes.length >= STRIKE_LIMIT) {
        const ms = MUTE_STEPS_MS[Math.min(st.level, MUTE_STEPS_MS.length - 1)];
        st.level++;
        st.strikes = [];
        st.mutedUntil = now + ms;
        L.warn('chat_auto_mute', { user: username, reason, minutes: Math.round(ms / 60000) });
    }
}

function reject(username, st, reason, message) {
    L.warn('chat_blocked', { user: username, reason }, 'chat:' + username + ':' + reason);
    strike(username, st, reason);
    return { ok: false, error: message };
}

function check(username, raw) {
    const now = Date.now();
    const st = stateOf(username);
    st.last = now;

    if (st.mutedUntil > now) {
        return { ok: false, error: 'You are muted for ' + Math.ceil((st.mutedUntil - now) / 1000) + 's' };
    }
    if (typeof raw !== 'string') return { ok: false, error: 'Invalid message' };

    const text = clean(raw.slice(0, MAX_LEN * 4));
    if (!text) return { ok: false, error: 'Message is empty' };

    st.times = st.times.filter(t => now - t < BURST_MS);
    if (st.times.length >= BURST_COUNT) return reject(username, st, 'burst', 'Slow down!');

    const key = text.toLowerCase();
    st.recent = st.recent.filter(r => now - r.t < DUPLICATE_MS);
    if (st.recent.some(r => r.key === key)) return reject(username, st, 'duplicate', "You already said that");

    if (LINK_RE.test(text) || IP_RE.test(text)) return reject(username, st, 'link', 'Links are not allowed in chat');
    if (hasBadWord(text)) return reject(username, st, 'language', 'Watch your language');

    st.times.push(now);
    st.recent.push({ key, t: now });
    if (st.recent.length > 5) st.recent.shift();
    return { ok: true, text: toneDownCaps(text) };
}

function mute(username, ms, by) {
    const st = stateOf(username);
    st.mutedUntil = Date.now() + ms;
    L.warn('chat_mute', { user: username, by, seconds: Math.round(ms / 1000) });
}

function unmute(username, by) {
    const st = stateOf(username);
    st.mutedUntil = 0;
    st.level = 0;
    st.strikes = [];
    L.warn('chat_unmute', { user: username, by });
}

function isMuted(username) {
    return stateOf(username).mutedUntil > Date.now();
}

setInterval(() => {
    const now = Date.now();
    for (const [k, st] of states) {
        if (now - st.last > FORGET_MS && st.mutedUntil < now) states.delete(k);
    }
}, 60000).unref();

module.exports = { check, mute, unmute, isMuted };