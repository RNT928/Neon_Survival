'use strict';

const L = require('./11-logging');

const TRUST_PROXY = process.env.TRUST_PROXY === '1';
const LOCAL_EXEMPT = process.env.DDOS_NO_EXEMPT !== '1';     

const MAX_TOTAL = Number(process.env.MAX_CONNECTIONS) || 500; 
const MAX_PER_IP = 8;                                         
const CONNECT_LIMIT = 20;                                     
const CONNECT_WINDOW_MS = 10000;                              
const HTTP_LIMIT = 100;                                       
const HTTP_WINDOW_MS = 10000;                                
const BLOCK_STEPS_MS = [5 * 60000, 30 * 60000, 6 * 3600000];  
const MAX_TRACKED = 20000;                                    
const allowedOrigins = new Set(
    (process.env.ALLOWED_ORIGINS || '').split(',').map(s => s.trim().toLowerCase()).filter(Boolean)
);

const connectHits = new Map();  
const httpHits = new Map();
const blocked = new Map();       
const offenses = new Map();      
const perIp = new Map();        
let totalConns = 0;

const LOOPBACK = new Set(['127.0.0.1', '::1']);

function rawAddr(req) {
    return String((req.socket && req.socket.remoteAddress) || '').replace(/^::ffff:/, '');
}

function ipOfReq(req) {
    let ip = rawAddr(req);
    if (TRUST_PROXY) {
        const fwd = req.headers['x-forwarded-for'];
        if (typeof fwd === 'string' && fwd) ip = fwd.split(',')[0].trim().replace(/^::ffff:/, '');
    }
    return ip.slice(0, 64) || 'unknown';
}

function isLocal(req) {
    return LOCAL_EXEMPT && LOOPBACK.has(rawAddr(req)) && LOOPBACK.has(ipOfReq(req));
}

function overLimit(map, key, limit, windowMs) {
    const now = Date.now();
    let e = map.get(key);
    if (!e || now - e.start > windowMs) {
        e = { start: now, n: 0 };
        map.set(key, e);
    }
    e.n++;
    return e.n > limit;
}

function blockIp(ip, reason) {
    const prev = offenses.get(ip) || { n: 0, at: 0 };
    const ms = BLOCK_STEPS_MS[Math.min(prev.n, BLOCK_STEPS_MS.length - 1)];
    offenses.set(ip, { n: prev.n + 1, at: Date.now() });
    blocked.set(ip, { until: Date.now() + ms });
    L.warn('ip_blocked', { ip, reason, minutes: Math.round(ms / 60000) });
}

function unblockIp(ip) {
    blocked.delete(ip);
    offenses.delete(ip);
}

function isBlocked(ip) {
    const b = blocked.get(ip);
    if (!b) return false;
    if (b.until < Date.now()) {
        blocked.delete(ip);
        return false;
    }
    return true;
}

function originOk(req) {
    const origin = req.headers.origin;
    if (!origin) return true;                                   
    let host;
    try {
        host = new URL(origin).host.toLowerCase();
    } catch (err) {
        return false;                                           
    }
    if (host === String(req.headers.host || '').toLowerCase()) return true;  
    if (allowedOrigins.has(origin.toLowerCase())) return true;
    return /^(localhost|127\.0\.0\.1)(:\d+)?$/.test(host);     
}

function allowRequest(req, cb) {
    const ip = ipOfReq(req);
    if (!isLocal(req)) {
        if (isBlocked(ip)) return cb('blocked', false);
        if (overLimit(connectHits, ip, CONNECT_LIMIT, CONNECT_WINDOW_MS)) {
            blockIp(ip, 'connection_flood');
            return cb('blocked', false);
        }
    }
    if (!originOk(req)) {
        L.warn('bad_origin', { ip, origin: req.headers.origin }, 'origin:' + ip);
        return cb('forbidden', false);
    }
    if (totalConns >= MAX_TOTAL) {
        L.warn('server_full', { ip, total: totalConns }, 'full');
        return cb('server full', false);
    }
    cb(null, true);
}

function connectionGuard(socket, next) {
    const ip = ipOfReq(socket.request);
    const n = perIp.get(ip) || 0;
    if (!isLocal(socket.request) && n >= MAX_PER_IP) {
        L.warn('too_many_connections', { ip, open: n }, 'tmc:' + ip);
        return next(new Error('Too many connections'));
    }
    perIp.set(ip, n + 1);
    totalConns++;
    let released = false;
    socket.conn.once('close', () => {
        if (released) return;
        released = true;
        totalConns = Math.max(0, totalConns - 1);
        const left = (perIp.get(ip) || 1) - 1;
        if (left <= 0) perIp.delete(ip);
        else perIp.set(ip, left);
    });
    next();
}

function httpGuard(req, res, next) {
    if (isLocal(req)) return next();
    const ip = ipOfReq(req);
    if (isBlocked(ip)) return res.status(429).end();
    if (overLimit(httpHits, ip, HTTP_LIMIT, HTTP_WINDOW_MS)) {
        L.warn('http_flood', { ip }, 'http:' + ip);
        if (L.strike('http:' + ip, 'http_flood', 10, 60000) >= 10) blockIp(ip, 'http_flood');
        return res.status(429).end();
    }
    next();
}

function securityHeaders(req, res, next) {
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('Referrer-Policy', 'no-referrer');
    res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=()');
    if (!FRAMING_ALLOWED) res.setHeader('X-Frame-Options', 'SAMEORIGIN');
    next();
}

const socketOptions = {
    cors: {
        origin: (origin, cb) => {
            let ok = !origin || allowedOrigins.has(origin.toLowerCase());
            if (!ok) {
                try { ok = /^(localhost|127\.0\.0\.1)(:\d+)?$/.test(new URL(origin).host); } catch (err) { ok = false; }
            }
            cb(null, ok);
        },
        methods: ['GET', 'POST']
    },
    allowRequest,
    maxHttpBufferSize: 20000,     
    perMessageDeflate: false,     
    connectTimeout: 10000
};

function protect(app, httpServer, io) {
    httpServer.headersTimeout = 10000;   
    httpServer.requestTimeout = 15000;    
    httpServer.maxHeadersCount = 50;
    app.use(securityHeaders);
    app.use(httpGuard);
    io.use(connectionGuard);
    L.info('ddos_ready', { trustProxy: TRUST_PROXY, localExempt: LOCAL_EXEMPT, maxPerIp: MAX_PER_IP, maxTotal: MAX_TOTAL });
}

function status() {
    return { connections: totalConns, blockedIps: blocked.size, trackedIps: perIp.size };
}

setInterval(() => {
    const now = Date.now();
    for (const [k, e] of connectHits) if (now - e.start > CONNECT_WINDOW_MS) connectHits.delete(k);
    for (const [k, e] of httpHits) if (now - e.start > HTTP_WINDOW_MS) httpHits.delete(k);
    for (const [k, b] of blocked) if (b.until < now) blocked.delete(k);
    for (const [k, o] of offenses) if (now - o.at > 86400000) offenses.delete(k);
    for (const map of [connectHits, httpHits]) if (map.size > MAX_TRACKED) map.clear();
}, 30000).unref();

module.exports = { socketOptions, protect, blockIp, unblockIp, isBlocked, status };