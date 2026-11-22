const express = require('express');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const { promisify } = require('util');
const scryptAsync = promisify(crypto.scrypt);
if (typeof global.FRAMING_ALLOWED === 'undefined') global.FRAMING_ALLOWED = false;
const V = require('../security/12-inputValidation');
const L = require('../security/11-logging');
const D = require('../security/10-ddosResilience');
const DB = require('../security/9-databaseSecurity');
const MI = require('../security/8-matchIntegrity');

const app = express();
const http = require('http').createServer(app);
const io = require('socket.io')(http, D.socketOptions);

function hasOwn(target, key) {
    return typeof key === 'string' && Object.prototype.hasOwnProperty.call(target, key);
}

function plain(value) {
    return value && typeof value === 'object' && !Array.isArray(value) ? value : {};
}

function clamp(value, low, high) {
    return value < low ? low : (value > high ? high : value);
}

function round1(value) {
    return Math.round(value * 10) / 10;
}

function round2(value) {
    return Math.round(value * 100) / 100;
}

function sign(value) {
    return typeof value === 'number' ? (value > 0 ? 1 : (value < 0 ? -1 : 0)) : 0;
}

const PORT = Number(process.env.PORT) || 3000;
let players = {};
let rooms = Object.create(null);
let matchQueues = Object.create(null);
let lobbies = Object.create(null);
const socketByUser = new Map();
const userRoom = new Map();
const userLobby = new Map();
const failedLogins = new Map();
const reachableCache = new Map();

const TICK_MS = 40;
const COUNTDOWN_MS = 3000;
const RECONNECT_GRACE_MS = 30000;
const RESPAWN_MS = 3000;
const SPAWN_PROTECTION_MS = 2000;
const PREP_MS = 20000;
const BLEED_SECONDS = 25;
const REVIVE_SECONDS = 3;
const REVIVE_RANGE = 80;
const WAVE_CLEAR_HEAL = 0.5;
const PLAYER_MAX_HP = 100;
const MAX_BULLETS = 600;
const MAX_ZOMBIES = 40;
const MAX_INPUT_QUEUE = 240;
const MAX_INPUT_BUDGET = 30;
const AVATAR_COUNT = 12;
const TOKEN_TTL_MS = 30 * 24 * 60 * 60 * 1000;
const NOT_AUTH = { ok: false, error: 'Not authenticated' };

const STEP = 1 / 60;
const PHYS = { friction: 0.85, accel: 1.5, radius: 15 };

const CHAT_MAX_LEN = 200;
const CHAT_HISTORY = 200;

const SCORE_HIT = 1;
const SCORE_KILL = 10;
const SCORE_ASSIST = 5;
const ASSIST_WINDOW_MS = 10000;

const catalog = {
    modes: {
        'z1': { id: 'z1', label: 'Zombies 1s', category: 'zombie', teamSize: 1, maxWave: 100 },
        'z2': { id: 'z2', label: 'Zombies 2s', category: 'zombie', teamSize: 2, maxWave: 100 },
        'z3': { id: 'z3', label: 'Zombies 3s', category: 'zombie', teamSize: 3, maxWave: 100 },
        '1v1': { id: '1v1', label: '1v1 Deathmatch', category: 'normal', teamSize: 1, scoreLimit: 15, duration: 300 },
        '2v2': { id: '2v2', label: '2v2 Team Battle', category: 'normal', teamSize: 2, scoreLimit: 25, duration: 360 },
        '3v3': { id: '3v3', label: '3v3 Team Battle', category: 'normal', teamSize: 3, scoreLimit: 35, duration: 420 }
    },
    maps: {
        'mapz1': { id: 'mapz1', name: 'Neon Lab', category: 'zombie', blurb: 'Tight corridors and horde bottlenecks.', w: 2000, h: 2000, walls: [[400, 400, 1200, 60], [400, 1500, 1200, 60], [400, 400, 60, 1160], [1540, 400, 60, 1160]], spawns: [[[1000, 1000]]], pads: [[600, 600, 'small'], [1400, 600, 'small'], [600, 1400, 'small'], [1400, 1400, 'small'], [1000, 600, 'mid'], [1000, 1400, 'mid'], [1000, 800, 'big']] },
        'mapz2': { id: 'mapz2', name: 'Cyber City', category: 'zombie', blurb: 'Open streets with high zombie velocity.', w: 2400, h: 2400, walls: [[600, 600, 300, 300], [1500, 600, 300, 300], [600, 1500, 300, 300], [1500, 1500, 300, 300]], spawns: [[[1200, 1200]]], pads: [[250, 250, 'small'], [2150, 250, 'small'], [250, 2150, 'small'], [2150, 2150, 'small'], [1200, 700, 'mid'], [1200, 1700, 'mid'], [700, 1200, 'mid'], [1700, 1200, 'mid'], [1200, 1000, 'big']] },
        'map1v1': { id: 'map1v1', name: 'Grid Arena', category: 'normal', blurb: 'Symmetrical arena for duel matches.', w: 1600, h: 1600, walls: [[700, 700, 200, 200]], spawns: [[[300, 800]], [[1300, 800]]], pads: [[400, 400, 'small'], [1200, 400, 'small'], [400, 1200, 'small'], [1200, 1200, 'small'], [800, 560, 'mid'], [800, 1040, 'mid'], [800, 200, 'big'], [800, 1400, 'big']] },
        'map2v2': { id: 'map2v2', name: 'Neon Courtyard', category: 'normal', blurb: 'Mid-sized tactical map.', w: 2000, h: 2000, walls: [[500, 500, 200, 1000], [1300, 500, 200, 1000]], spawns: [[[300, 1000]], [[1700, 1000]]], pads: [[300, 500, 'small'], [300, 1500, 'small'], [1700, 500, 'small'], [1700, 1500, 'small'], [1000, 700, 'mid'], [1000, 1300, 'mid'], [1000, 1000, 'big']] },
    },
    weapons: {
        'pistol': { id: 'pistol', name: 'MK-1 Pistol', damage: 18, count: 1, fireRate: 0.25, speed: 20, maxAmmo: -1, price: 0, color: '#00ffcc', reload: 1.0, kick: 1, spread: 0.05 },
        'revolver': { id: 'revolver', name: 'Heavy Revolver', damage: 55, count: 1, fireRate: 0.6, speed: 24, maxAmmo: 6, price: 300, color: '#ffcc00', reload: 1.8, kick: 4, spread: 0.02 },
        'shotgun': { id: 'shotgun', name: 'Tactical Shotgun', damage: 14, count: 8, fireRate: 0.85, speed: 18, maxAmmo: 8, price: 500, color: '#ff0055', reload: 2.2, kick: 6, spread: 0.18 },
        'smg': { id: 'smg', name: 'Vector SMG', damage: 12, count: 1, fireRate: 0.09, speed: 22, maxAmmo: 32, price: 650, color: '#000dff', reload: 1.4, kick: 1.2, spread: 0.12 },
        'rifle': { id: 'rifle', name: 'Plasma Rifle', damage: 28, count: 1, fireRate: 0.14, speed: 25, maxAmmo: 30, price: 1000, color: '#00ff55', reload: 1.6, kick: 2, spread: 0.04 },
        'sniper': { id: 'sniper', name: 'Rail Sniper', damage: 140, count: 1, fireRate: 1.4, speed: 38, maxAmmo: 5, price: 1500, color: '#ff04ff', reload: 2.5, kick: 8, spread: 0.001, pierce: 3 },
        'pulsar': { id: 'pulsar', name: 'Pulsar', damage: 30, count: 1, fireRate: 0.11, speed: 28, maxAmmo: 35, price: 2500, color: '#b700ff', reload: 1.9, kick: 2, spread: 0.04 },
        'annihilator': { id: 'annihilator', name: 'Annihilator', damage: 160, count: 1, fireRate: 1.5, speed: 38, maxAmmo: 5, price: 2500, color: '#00ff5e', reload: 3, kick: 2, spread: 0.001, pierce: 4 },
        'minigun': { id: 'minigun', name: 'Minigun', damage: 9, count: 1, fireRate: 0.09, speed: 28, maxAmmo: 100, price: 3000, color: '#9e7e00', reload: 3, kick: 2, spread: 0.04 },
        'flame': { id: 'flame', name: 'Flamethrower', damage: 10, count: 3, fireRate: 0.11, speed: 29, maxAmmo: 25, price: 2500, color: '#f6ff00', reload: 3, kick: 1, spread: 0.25, pierce: 5 },
        'banhammer': { id: 'banhammer', name: 'Banhammer', adminOnly: true, damage: 999999, count: 1, fireRate: 0.15, speed: 45, maxAmmo: -1, price: 0, color: '#ff3b3b', reload: 0.1, kick: 2, spread: 0.001, pierce: 99 },
        'ion': { id: 'ion', name: 'Piercer', damage: 25, count: 1, fireRate: 1.2, speed: 32, maxAmmo: 40, price: 3000, color: '#00ccff', reload: 1.8, kick: 1, spread: 0.03, pierce: 3 },
        'autoshot': { id: 'autoshot', name: 'Ravager', damage: 10, count: 1, fireRate: 0.11, speed: 25, maxAmmo: 25, price: 3500, color: '#ff0055', reload: 2.2, kick: 2, spread: 0.03 },
        'carbine': { id: 'carbine', name: 'BMG', damage: 24, count: 1, fireRate: 0.08, speed: 28, maxAmmo: 50, price: 4000, color: '#00ff99', reload: 1, kick: 1.2, spread: 0.12 }

    },

    zombieTypes: {
        'normal': { color: '#ccff00', radius: 16 },
        'fast': { color: '#ff0055', radius: 12 },
        'tank': { color: '#00ff55', radius: 25 },
        'boss': { color: '#ff00ff', radius: 35 }
    },
    upgrades: {
        'health': { name: 'Max Health', desc: '+25 Maximum HP', cost: 200, growth: 1.5, max: 5 },
        'speed': { name: 'Movement Speed', desc: '+10% Speed', cost: 150, growth: 1.4, max: 5 }
    },

    padRadius: 25,
    padTypes: {
        small: { heal: 10, cooldown: 5, color: '#00ff55' },
        mid: { heal: 25, cooldown: 12, color: '#00ccff' },
        big: { heal: 50, cooldown: 25, color: '#ffff00' }
    },
};

const metricsFile = path.join(__dirname, 'stats.json');
const metrics = {
    peak: 0,
    visits: 0,
    matches: 0,
    kills: 0,
    errors: 0,
    lastError: null,
    modes: {}
};

try {
    if (fs.existsSync(metricsFile)) {
        const parsed = JSON.parse(fs.readFileSync(metricsFile, 'utf8'));
        for (const key of ['peak', 'visits', 'matches', 'kills', 'errors']) {
            if (Number.isFinite(parsed[key])) metrics[key] = parsed[key];
        }
        if (parsed.modes && typeof parsed.modes === 'object') metrics.modes = parsed.modes;
        if (parsed.lastError && typeof parsed.lastError === 'object') metrics.lastError = parsed.lastError;
    }
} catch (err) {
    console.log('METRICS ERROR:', err);
}

let metricsTimer = null;

function saveMetrics() {
    if (metricsTimer) return;
    metricsTimer = setTimeout(() => {
        metricsTimer = null;
        try {
            fs.writeFileSync(metricsFile, JSON.stringify(metrics, null, 2));
        } catch (err) {
            console.log('Error saving metrics:', err);
        }
    }, 2000);
}

function recordError(where, err) {
    metrics.errors++;
    metrics.lastError = {
        where,
        message: String(err && err.message ? err.message : err).slice(0, 200),
        time: Date.now()
    };
    saveMetrics();
    L.error(where, err);
}

function cleanChatText(v) {
    if (typeof v !== 'string') return '';
    return v.replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, CHAT_MAX_LEN);
}

function addChatMessage(room, p, text) {
    if (!room.chat) room.chat = [];
    room.chatSeq = (room.chatSeq || 0) + 1;
    const msg = { id: room.chatSeq, from: p.username, team: p.team, text, t: Date.now() };
    room.chat.push(msg);
    if (room.chat.length > CHAT_HISTORY) room.chat.shift();
    return msg;
}

const zombieStats = {
    normal: { hp: 45, speed: 95, damage: 10, cooldown: 0.8 },
    fast: { hp: 28, speed: 165, damage: 7, cooldown: 0.6 },
    tank: { hp: 180, speed: 62, damage: 22, cooldown: 1.0 },
    boss: { hp: 1100, speed: 78, damage: 38, cooldown: 1.0 }
};

const zombieCash = { normal: 10, fast: 14, tank: 30, boss: 200 };

const usersFile = path.join(__dirname, 'users.json');
const usersTempFile = usersFile + '.tmp';
let users = Object.create(null);

function defaultStats() {
    return { kills: 0, deaths: 0, wins: 0, losses: 0, zombieKills: 0, bestWave: 0 };
}

function nameList(list, self) {
    if (!Array.isArray(list)) return [];
    return [...new Set(list.filter(n => typeof n === 'string' && n && n !== self))];
}

function normalizeUser(name, raw) {
    const u = plain(raw);
    u.username = name;
    u.password = typeof u.password === 'string' ? u.password : '';
    u.avatar = Number.isFinite(u.avatar) ? u.avatar : 0;
    u.credits = Number.isFinite(u.credits) && u.credits > 0 ? Math.floor(u.credits) : 0;
    const owned = Array.isArray(u.owned) ? u.owned.filter(id => hasOwn(catalog.weapons, id)) : [];
    u.owned = [...new Set(['pistol', ...owned])];
    u.equipped = u.owned.includes(u.equipped) ? u.equipped : 'pistol';
    const rawStats = plain(u.stats);
    const stats = defaultStats();
    for (const key of Object.keys(stats)) stats[key] = Number.isFinite(rawStats[key]) ? rawStats[key] : 0;
    u.stats = stats;
    u.friends = nameList(u.friends, name);
    u.friendIn = nameList(u.friendIn, name);
    u.friendOut = nameList(u.friendOut, name);
    delete u.token;
    u.tokenHash = typeof u.tokenHash === 'string' ? u.tokenHash : '';
    u.tokenExpires = Number.isFinite(u.tokenExpires) ? u.tokenExpires : 0;
    DB.clampUser(u);
    return u;
}

if (fs.existsSync(usersFile)) {
    try {
        const fileData = fs.readFileSync(usersFile, 'utf8');
        if (fileData) {
            const parsed = plain(JSON.parse(fileData));
            for (const name of Object.keys(parsed)) users[name] = normalizeUser(name, parsed[name]);
            console.log(`DATABASE CONNECTED: ${Object.keys(users).length} users found`);
        }
    } catch (err) {
        console.log("DATABASE ERROR:", err);
        try {
            fs.copyFileSync(usersFile, path.join(__dirname, `users.corrupt-${Date.now()}.bak`));
        } catch (copyErr) {
            console.log("DATABASE BACKUP ERROR:", copyErr);
        }
        users = Object.create(null);
    }
}

let saveTimer = null;
let saving = false;
let dirty = false;

function saveUsers() {
    dirty = true;
    if (!saveTimer && !saving) saveTimer = setTimeout(flushUsers, 250);
}

function flushUsers() {
    saveTimer = null;
    if (!dirty || saving) return;
    dirty = false;
    saving = true;
    DB.writeAtomic(usersFile, JSON.stringify(users, null, 2)).then(() => {
        saving = false;
        if (dirty && !saveTimer) saveTimer = setTimeout(flushUsers, 250);
    }).catch((err) => {
        console.log('Error saving users:', err);
        saving = false;
        dirty = true;
        if (!saveTimer) saveTimer = setTimeout(flushUsers, 2000);
    });
}

function saveUsersSync() {
    try {
        DB.writeAtomicSync(usersFile, JSON.stringify(users, null, 2));
        dirty = false;
    } catch (err) {
        console.log("Error saving users:", err);
    }
}

const STAFF = {
    'RNT': 'owner',
    'Firelighter': 'admin',
    'beanson': 'mod',
};

const ROLE_LEVEL = { mod: 1, admin: 2, owner: 3 };

function getRole(name) {
    if (typeof name !== 'string') return null;
    const lower = name.toLowerCase();
    for (const key of Object.keys(STAFF)) {
        if (key.toLowerCase() === lower) return STAFF[key];
    }
    return null;
}

function hasRole(name, minRole) {
    const role = getRole(name);
    return !!role && ROLE_LEVEL[role] >= ROLE_LEVEL[minRole];
}

function canUseWeapon(username, weaponId) {
    const w = catalog.weapons[weaponId];
    if (!w) return false;
    if (!w.adminOnly) return true;
    return !!getRole(username);
}

const bansFile = path.join(__dirname, 'bans.json');
let bans = [];

try {
    if (fs.existsSync(bansFile)) {
        const parsed = JSON.parse(fs.readFileSync(bansFile, 'utf8'));
        if (Array.isArray(parsed)) bans = parsed;
    }
} catch (err) {
    console.log('BANS ERROR:', err);
}

function saveBans() {
    try {
        fs.writeFileSync(bansFile, JSON.stringify(bans, null, 2));
    } catch (err) {
        console.log('Error saving bans:', err);
    }
}

function findBan(name) {
    if (typeof name !== 'string') return null;
    const lower = name.toLowerCase();
    return bans.find(b => b.active && b.username.toLowerCase() === lower) || null;
}

function banMessage(ban) {
    return 'You are Banned. Reason: ' + ban.reason;
}

const adminLog = [];

function logAdmin(by, cmd, target, arg) {
    adminLog.push({ by, cmd, target, arg, time: Date.now() });
    if (adminLog.length > 200) adminLog.shift();
    L.warn('admin_cmd', { by, cmd, target, arg });
}

function canTarget(by, targetName) {
    const targetRole = getRole(targetName);
    if (!targetRole) return true;
    return ROLE_LEVEL[getRole(by)] > ROLE_LEVEL[targetRole];
}

function kickOnline(name, message) {
    const socketId = socketByUser.get(name);
    if (!socketId) return false;
    const sock = io.sockets.sockets.get(socketId);
    if (!sock) return false;
    sock.emit('auth:kicked', { ok: false, error: message });
    sock.disconnect(true);
    return true;
}

const newsFile = path.join(__dirname, 'news.json');
let news = [];

try {
    if (fs.existsSync(newsFile)) {
        const parsed = JSON.parse(fs.readFileSync(newsFile, 'utf8'));
        if (Array.isArray(parsed)) news = parsed;
    }
} catch (err) {
    console.log('NEWS ERROR:', err);
}

function saveNews() {
    try {
        fs.writeFileSync(newsFile, JSON.stringify(news, null, 2));
    } catch (err) {
        console.log('Error saving news:', err);
    }
}

const ADMIN_CMDS = {};

ADMIN_CMDS.kick = {
    level: 'mod',
    run(by, target, arg) {
        const user = findUser(target);
        if (!user) return { ok: false, error: 'Player not found' };
        if (!canTarget(by, user.username)) return { ok: false, error: 'You cannot target that player' };
        const reason = arg || 'No reason given';
        if (!kickOnline(user.username, 'You were kicked. Reason: ' + reason)) {
            return { ok: false, error: 'Player is not online' };
        }
        logAdmin(by, 'kick', user.username, reason);
        return { ok: true, msg: user.username + ' was kicked' };
    }
};

ADMIN_CMDS.ban = {
    level: 'admin',
    run(by, target, arg) {
        const user = findUser(target);
        if (!user) return { ok: false, error: 'Player not found' };
        if (!canTarget(by, user.username)) return { ok: false, error: 'You cannot target that player' };
        if (!arg) return { ok: false, error: 'A ban needs a reason' };
        if (findBan(user.username)) return { ok: false, error: 'Already banned' };
        bans.push({ username: user.username, reason: arg, by, time: Date.now(), active: true });
        saveBans();
        const code = userRoom.get(user.username);
        const room = code ? rooms[code] : null;
        const inRoom = room ? room.players.get(user.username) : null;
        if (inRoom) forfeit(room, inRoom);
        kickOnline(user.username, banMessage({ reason: arg }));
        logAdmin(by, 'ban', user.username, arg);
        return { ok: true, msg: user.username + ' was banned' };
    }
};

ADMIN_CMDS.unban = {
    level: 'admin',
    run(by, target) {
        const ban = findBan(target);
        if (!ban) return { ok: false, error: 'That player is not banned' };
        ban.active = false;
        ban.unbannedBy = by;
        saveBans();
        logAdmin(by, 'unban', ban.username, '');
        return { ok: true, msg: ban.username + ' was unbanned' };
    }
};

ADMIN_CMDS.announce = {
    level: 'admin',
    run(by, target, arg) {
        if (!arg) return { ok: false, error: 'Type a message' };
        io.emit('notify', { text: 'ANNOUNCEMENT: ' + arg, kind: '' });
        logAdmin(by, 'announce', '', arg);
        return { ok: true, msg: 'Announcement sent' };
    }
};

function liveEntry(name) {
    const user = findUser(name);
    if (!user) return null;
    const code = userRoom.get(user.username);
    const room = code ? rooms[code] : null;
    if (!room || room.phase === 'ended') return null;
    const p = room.players.get(user.username);
    if (!p || p.left) return null;
    return { room, p, user };
}

function allowed(by, name) {
    return name === by || canTarget(by, name);
}

ADMIN_CMDS.god = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        e.p.god = !e.p.god;
        logAdmin(by, 'god', e.user.username, e.p.god ? 'on' : 'off');
        return { ok: true, msg: 'God mode ' + (e.p.god ? 'ON' : 'OFF') + ' for ' + e.user.username };
    }
};

ADMIN_CMDS.ghost = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        e.p.ghost = !e.p.ghost;
        e.p.god = e.p.ghost;
        logAdmin(by, 'ghost', e.user.username, e.p.ghost ? 'on' : 'off');
        return { ok: true, msg: 'Ghost ' + (e.p.ghost ? 'ON' : 'OFF') + ' for ' + e.user.username };
    }
};

ADMIN_CMDS.heal = {
    level: 'mod',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (e.p.st === 'alive') e.p.hp = e.p.mh;
        else restorePlayer(e.p, e.p.mh, Date.now(), 1500);
        logAdmin(by, 'heal', e.user.username, '');
        return { ok: true, msg: e.user.username + ' healed' };
    }
};

ADMIN_CMDS.speed = {
    level: 'admin',
    run(by, target, arg) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        const n = parseFloat(arg);
        if (arg && !(n >= 0.2 && n <= 4)) return { ok: false, error: 'Speed must be between 0.2 and 4' };
        e.p.sm = arg ? n : 1 + 0.1 * (e.p.up.speed || 0);
        logAdmin(by, 'speed', e.user.username, arg);
        return { ok: true, msg: e.user.username + ' speed is now ' + round2(e.p.sm) };
    }
};

ADMIN_CMDS.tp = {
    level: 'admin',
    run(by, target, arg) {
        const e = liveEntry(target || by);
        const dest = liveEntry(arg);
        if (!e || !dest) return { ok: false, error: 'Both players must be in a match' };
        if (e.room !== dest.room) return { ok: false, error: 'They are in different matches' };
        if (!allowed(by, e.user.username)) return { ok: false, error: 'You cannot target that player' };
        const map = catalog.maps[e.room.mapId];
        const spot = pushOutOfWalls(dest.p.x + 40, dest.p.y, PHYS.radius, map.walls);
        e.p.x = clamp(spot[0], PHYS.radius, map.w - PHYS.radius);
        e.p.y = clamp(spot[1], PHYS.radius, map.h - PHYS.radius);
        e.p.vx = 0;
        e.p.vy = 0;
        logAdmin(by, 'tp', e.user.username, dest.user.username);
        return { ok: true, msg: e.user.username + ' teleported to ' + dest.user.username };
    }
};

ADMIN_CMDS.fling = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (!allowed(by, e.user.username)) return { ok: false, error: 'You cannot target that player' };
        if (e.p.st !== 'alive') return { ok: false, error: 'Player is not alive' };
        const angle = Math.random() * Math.PI * 2;
        e.p.vx = Math.cos(angle) * 80;
        e.p.vy = Math.sin(angle) * 80;
        logAdmin(by, 'fling', e.user.username, '');
        return { ok: true, msg: e.user.username + ' was flung' };
    }
};

ADMIN_CMDS.freeze = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (!allowed(by, e.user.username)) return { ok: false, error: 'You cannot target that player' };
        const frozen = e.p.frozenSm !== undefined;
        if (frozen) {
            e.p.sm = e.p.frozenSm;
            delete e.p.frozenSm;
        } else {
            e.p.frozenSm = e.p.sm;
            e.p.sm = 0;
        }
        logAdmin(by, 'freeze', e.user.username, frozen ? 'off' : 'on');
        return { ok: true, msg: e.user.username + (frozen ? ' unfrozen' : ' frozen') };
    }
};

ADMIN_CMDS.kill = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (!allowed(by, e.user.username)) return { ok: false, error: 'You cannot target that player' };
        if (e.p.st !== 'alive') return { ok: false, error: 'Player is not alive' };
        e.p.god = false;
        e.p.ghost = false;
        e.p.invUntil = 0;
        hurtPlayer(e.room, e.p, e.p.hp + 9999, null, null, Date.now());
        logAdmin(by, 'kill', e.user.username, '');
        return { ok: true, msg: e.user.username + ' was killed' };
    }
};

ADMIN_CMDS.nuke = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (e.room.category === 'normal') return { ok: false, error: 'Nuke only works in zombie modes' };
        let count = 0;
        for (const z of e.room.zombies) {
            if (hurtZombie(e.room, z, z.hp + 1, null)) count++;
        }
        logAdmin(by, 'nuke', e.user.username, String(count));
        return { ok: true, msg: 'Nuked ' + count + ' zombies' };
    }
};

ADMIN_CMDS.boss = {
    level: 'admin',
    run(by, target) {
        const e = liveEntry(target || by);
        if (!e) return { ok: false, error: 'Player is not in a match' };
        if (e.room.category === 'normal') return { ok: false, error: 'Bosses only spawn in zombie modes' };
        if (e.room.phase !== 'live') return { ok: false, error: 'The match has not started yet' };
        if (e.room.zombies.length >= MAX_ZOMBIES) return { ok: false, error: 'Too many zombies already' };
        e.room.spawnQueue.unshift('boss');
        spawnZombie(e.room, Date.now());
        logAdmin(by, 'boss', e.user.username, '');
        return { ok: true, msg: 'A boss has been summoned' };
    }
};

ADMIN_CMDS.givecredits = {
    level: 'owner',
    run(by, target, arg) {
        const user = findUser(target || by);
        if (!user) return { ok: false, error: 'Player not found' };
        const n = Math.floor(Number(arg));
        if (!(n >= 1 && n <= 100000)) return { ok: false, error: 'Amount must be 1 to 100000' };
        user.credits += n;
        saveUsers();
        sendProfile(user.username);
        notify(user.username, 'You received ' + n + ' credits', 'gold');
        logAdmin(by, 'givecredits', user.username, String(n));
        return { ok: true, msg: 'Gave ' + n + ' credits to ' + user.username };
    }
};

function staffName(socketId, minRole) {
    const pl = players[socketId];
    return pl && hasRole(pl.username, minRole) ? pl.username : null;
}

const blockedExtensions = ['.json', '.tmp', '.bak', '.log', '.env'];

app.disable('x-powered-by');
D.protect(app, http, io);

app.use((req, res, next) => {
    let requested;
    try {
        requested = decodeURIComponent(req.path).toLowerCase();
    } catch (err) {
        return res.status(400).end();
    }
    if (requested.includes('\0') || requested.includes('\\')) return res.status(404).end();
    const segments = requested.split('/').filter(Boolean);
    const base = segments[segments.length - 1] || '';
    if (
        segments.includes('node_modules') ||
        base.endsWith('server.js') ||
        base.includes('.json') ||
        blockedExtensions.some(ext => base.endsWith(ext))
    ) {
        return res.status(404).end();
    }
    next();
});

app.use(express.static(__dirname, { dotfiles: 'ignore' }));

function resolveClientFile() {
    let files = [];
    try {
        files = fs.readdirSync(__dirname);
    } catch (err) {
        return null;
    }
    const exact = files.find(f => f.toLowerCase() === 'neon_surviver.html');
    if (exact) return exact;
    return files.find(f => f.toLowerCase().endsWith('.html')) || null;
}

app.get('/', (req, res) => {
    const file = resolveClientFile();
    if (!file) return res.status(404).send('Client file not found');
    res.sendFile(file, { root: __dirname }, (err) => {
        if (err && !res.headersSent) res.status(404).send('Client file not found');
    });
});

function generateCode(length = 6) {
    const chars = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789';
    let code = '';
    for (let i = 0; i < length; i++) code += chars.charAt(crypto.randomInt(chars.length));
    return code;
}

function sanitizeProfile(u) {
    return {
        username: u.username,
        avatar: u.avatar || 0,
        credits: u.credits || 0,
        equipped: u.equipped || 'pistol',
        owned: (u.owned || ['pistol']).slice(),
        stats: Object.assign(defaultStats(), u.stats || {})
    };
}

function hasUser(name) {
    return hasOwn(users, name);
}

function findUser(name) {
    if (typeof name !== 'string' || !name || name.length > 32) return null;
    if (hasUser(name)) return users[name];
    const lower = name.toLowerCase();
    for (const key of Object.keys(users)) {
        if (key.toLowerCase() === lower) return users[key];
    }
    return null;
}

function isQueued(socketId) {
    for (const mode of Object.keys(matchQueues)) {
        if (matchQueues[mode].includes(socketId)) return true;
    }
    return false;
}

function activityOf(name) {
    if (userRoom.has(name)) return 'In a match';
    if (userLobby.has(name)) return 'In a lobby';
    const id = socketByUser.get(name);
    if (id && isQueued(id)) return 'Searching for a match';
    return 'Online';
}

function friendView(name) {
    const u = hasUser(name) ? users[name] : null;
    const online = socketByUser.has(name);
    return { username: name, avatar: u ? u.avatar : 0, online, activity: online ? activityOf(name) : '' };
}

function friendsPayload(user) {
    return {
        friends: user.friends.map(friendView),
        incoming: user.friendIn.map(friendView),
        outgoing: user.friendOut.map(friendView)
    };
}

function pushFriends(username) {
    const socketId = socketByUser.get(username);
    if (socketId && hasUser(username)) io.to(socketId).emit('friends', friendsPayload(users[username]));
}

function pushFriendsToFriends(username) {
    if (!hasUser(username)) return;
    for (const name of users[username].friends) pushFriends(name);
}

const activityDirty = new Set();
let activityTimer = null;

function activityChanged(username) {
    activityDirty.add(username);
    if (activityTimer) return;
    activityTimer = setTimeout(() => {
        activityTimer = null;
        const names = [...activityDirty];
        activityDirty.clear();
        for (const name of names) pushFriendsToFriends(name);
    }, 250);
}

function notify(username, text, kind) {
    const socketId = socketByUser.get(username);
    if (socketId) io.to(socketId).emit('notify', { text, kind: kind || '' });
}

function sendProfile(username) {
    const socketId = socketByUser.get(username);
    if (socketId && hasUser(username)) io.to(socketId).emit('profile', sanitizeProfile(users[username]));
}

function hashToken(token) {
    return crypto.createHash('sha256').update(String(token)).digest('hex');
}

function issueToken(user) {
    const token = crypto.randomBytes(32).toString('hex');
    user.tokenHash = hashToken(token);
    user.tokenExpires = Date.now() + TOKEN_TTL_MS;
    saveUsers();
    return token;
}

async function hashPassword(password) {
    const salt = crypto.randomBytes(16);
    const derived = await scryptAsync(password, salt, 64);
    return `scrypt$${salt.toString('hex')}$${derived.toString('hex')}`;
}

async function verifyPassword(user, password) {
    const stored = user.password;
    if (stored.startsWith('scrypt$')) {
        const parts = stored.split('$');
        if (parts.length !== 3) return false;
        const expected = Buffer.from(parts[2], 'hex');
        if (expected.length === 0) return false;
        const actual = await scryptAsync(password, Buffer.from(parts[1], 'hex'), expected.length);
        return actual.length === expected.length && crypto.timingSafeEqual(actual, expected);
    }
    const a = crypto.createHash('sha256').update(stored).digest();
    const b = crypto.createHash('sha256').update(password).digest();
    const matches = stored.length > 0 && crypto.timingSafeEqual(a, b);
    if (matches) {
        user.password = await hashPassword(password);
        saveUsers();
    }
    return matches;
}

function authPayload(user, token, match) {
    const lobby = lobbyOf(user.username);
    const payload = {
        ok: true,
        profile: sanitizeProfile(user),
        friends: friendsPayload(user),
        lobby: lobby ? lobbyView(lobby) : null,
        queue: null,
        match: match || null,
        role: getRole(user.username)
    };
    if (token) payload.token = token;
    return payload;
}

function neededFor(mode) {
    return mode.teamSize * (mode.category === 'zombie' ? 1 : 2);
}

function pickMap(mode) {
    const candidates = Object.keys(catalog.maps).filter(id => catalog.maps[id].category === mode.category);
    if (mode.category === 'zombie') return candidates[Math.floor(Math.random() * candidates.length)];
    const preferred = 'map' + mode.id;
    if (hasOwn(catalog.maps, preferred)) return preferred;
    return candidates.reduce((best, id) => {
        const area = catalog.maps[id].w * catalog.maps[id].h;
        return area > catalog.maps[best].w * catalog.maps[best].h ? id : best;
    }, candidates[0]);
}

function removeFromQueues(socketId) {
    for (const mode of Object.keys(matchQueues)) {
        const before = matchQueues[mode].length;
        matchQueues[mode] = matchQueues[mode].filter(id => id !== socketId);
        if (matchQueues[mode].length !== before) {
            broadcastQueue(mode);
            if (players[socketId]) activityChanged(players[socketId].username);
        }
    }
}

function broadcastQueue(modeId) {
    const queue = matchQueues[modeId] || [];
    if (!hasOwn(catalog.modes, modeId)) return;
    const needed = neededFor(catalog.modes[modeId]);
    for (const id of queue) io.to(id).emit('queue:state', { mode: modeId, found: queue.length, needed });
}

function tryMatch(modeId) {
    const mode = catalog.modes[modeId];
    const needed = neededFor(mode);
    const seen = new Set();
    let queue = (matchQueues[modeId] || []).filter(id => {
        const p = players[id];
        if (!p || userRoom.has(p.username) || seen.has(p.username) || !io.sockets.sockets.has(id)) return false;
        seen.add(p.username);
        return true;
    });
    while (queue.length >= needed) {
        const picked = queue.splice(0, needed);
        const members = picked.map((id, i) => ({
            username: players[id].username,
            socketId: id,
            team: mode.category === 'zombie' ? 0 : i % 2
        }));
        for (const m of members) removeFromQueues(m.socketId);
        createRoom(mode, pickMap(mode), members);
    }
    matchQueues[modeId] = queue;
    broadcastQueue(modeId);
}

function lobbyView(lobby) {
    return {
        code: lobby.code,
        host: lobby.host,
        mode: lobby.mode,
        mapId: lobby.mapId,
        category: lobby.category,
        public: lobby.isPublic,
        maxMembers: lobby.maxMembers,
        members: lobby.members.map(m => ({
            username: m.username,
            avatar: m.avatar,
            team: m.team,
            ready: m.ready
        }))
    };
}

function emitLobby(lobby) {
    io.to(lobby.code).emit('lobby:state', lobbyView(lobby));
}

function lobbyOf(username) {
    const code = userLobby.get(username);
    return code && lobbies[code] ? lobbies[code] : null;
}

function leaveLobby(username) {
    const code = userLobby.get(username);
    userLobby.delete(username);
    const lobby = code ? lobbies[code] : null;
    if (!lobby) return;
    const idx = lobby.members.findIndex(m => m.username === username);
    if (idx !== -1) lobby.members.splice(idx, 1);
    const socketId = socketByUser.get(username);
    const socket = socketId ? io.sockets.sockets.get(socketId) : null;
    if (socket) socket.leave(code);
    activityChanged(username);
    if (lobby.members.length === 0) {
        delete lobbies[code];
        return;
    }
    if (lobby.host === username) {
        lobby.host = lobby.members[0].username;
        lobby.members[0].ready = true;
    }
    emitLobby(lobby);
}

function balancedTeam(lobby) {
    if (lobby.category !== 'normal') return 0;
    const counts = [0, 0];
    for (const m of lobby.members) counts[m.team === 1 ? 1 : 0]++;
    return counts[1] < counts[0] ? 1 : 0;
}

function resetLobbyReady(username) {
    const lobby = lobbyOf(username);
    if (!lobby) return;
    const member = lobby.members.find(m => m.username === username);
    if (member && lobby.host !== username && member.ready) {
        member.ready = false;
        emitLobby(lobby);
    }
}

function releaseSession(socketId) {
    removeFromQueues(socketId);
    const p = players[socketId];
    if (!p) return;
    delete players[socketId];
    if (socketByUser.get(p.username) === socketId) socketByUser.delete(p.username);
    leaveLobby(p.username);
    const code = userRoom.get(p.username);
    if (code && rooms[code]) markDisconnected(rooms[code], p.username);
    pushFriendsToFriends(p.username);
}

function bindSession(socket, user) {
    const username = user.username;
    const current = players[socket.id];
    if (current && current.username !== username) releaseSession(socket.id);
    const previousId = socketByUser.get(username);
    if (previousId && previousId !== socket.id) {
        removeFromQueues(previousId);
        delete players[previousId];
        const old = io.sockets.sockets.get(previousId);
        if (old) {
            old.emit('auth:kicked', { ok: false, error: 'Signed in from another location' });
            old.disconnect(true);
        }
    }
    players[socket.id] = { id: socket.id, username, profile: user };
    socketByUser.set(username, socket.id);
    const lobby = lobbyOf(username);
    if (lobby) {
        socket.join(lobby.code);
        emitLobby(lobby);
    }
    pushFriendsToFriends(username);
}

function resumeMatch(socket, username) {
    const code = userRoom.get(username);
    const room = code ? rooms[code] : null;
    if (!room || room.phase === 'ended') {
        userRoom.delete(username);
        return null;
    }
    const p = room.players.get(username);
    if (!p || p.left) {
        userRoom.delete(username);
        return null;
    }
    const now = Date.now();
    p.connected = true;
    p.socketId = socket.id;
    p.dropAt = 0;
    p.inq = [];
    p.lastSeq = p.ack;
    p.budget = 6;
    p.budgetAt = now;
    return initPayload(room, p, true);
}

const ticksOf = s => Math.max(1, Math.round(s * 60));

function hashRand(seed) {
    let t = (seed + 0x6d2b79f5) | 0;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}

function idNum(id) {
    if (typeof id === 'number' && isFinite(id)) return id;
    let h = 0;
    const s = String(id);
    for (let i = 0; i < s.length; i++) h = (Math.imul(h, 31) + s.charCodeAt(i)) | 0;
    return h;
}

function pelletAngles(w, a, pid, seq) {
    const out = [];
    for (let i = 0; i < w.count; i++) {
        out.push(a + (hashRand(idNum(pid) * 7919 + seq * 104729 + i * 31337) - 0.5) * w.spread);
    }
    return out;
}

function collideAxis(p, map, axis) {
    const r = PHYS.radius;
    const re = r - 0.01;
    if (axis === 'x') p.x = clamp(p.x, r, map.w - r);
    else p.y = clamp(p.y, r, map.h - r);
    for (const w of map.walls) {
        const wx = w[0];
        const wy = w[1];
        const ww = w[2];
        const wh = w[3];
        if (axis === 'x') {
            const dy = p.y - clamp(p.y, wy, wy + wh);
            if (Math.abs(dy) >= re) continue;
            const dx = p.x - clamp(p.x, wx, wx + ww);
            if (dx * dx + dy * dy >= re * re) continue;
            const off = Math.sqrt(Math.max(0, r * r - dy * dy));
            p.x = p.x < wx + ww / 2 ? wx - off : wx + ww + off;
            p.vx = 0;
        } else {
            const dx = p.x - clamp(p.x, wx, wx + ww);
            if (Math.abs(dx) >= re) continue;
            const dy = p.y - clamp(p.y, wy, wy + wh);
            if (dx * dx + dy * dy >= re * re) continue;
            const off = Math.sqrt(Math.max(0, r * r - dx * dx));
            p.y = p.y < wy + wh / 2 ? wy - off : wy + wh + off;
            p.vy = 0;
        }
    }
}

function startReload(p, w) {
    if (w.maxAmmo < 0) return;
    if (p.ammo[w.id] >= w.maxAmmo) return;
    if (p.rl > 0) return;
    p.rl = ticksOf(w.reload);
}

function simPlayer(p, inp, map, weapons) {
    const out = { shot: null, reloadStarted: false };
    if (p.cd > 0) p.cd--;
    if (p.st !== 'alive') {
        p.vx = 0;
        p.vy = 0;
        return out;
    }

    let ax = inp.mx;
    let ay = inp.my;
    if (ax !== 0 && ay !== 0) {
        ax *= 0.707;
        ay *= 0.707;
    }
    p.vx = (p.vx + ax * PHYS.accel * p.sm) * PHYS.friction;
    p.vy = (p.vy + ay * PHYS.accel * p.sm) * PHYS.friction;
    p.x += p.vx;
    collideAxis(p, map, 'x');
    p.y += p.vy;
    collideAxis(p, map, 'y');
    p.a = inp.a;

    if (inp.sw && inp.sw !== p.w && weapons[inp.sw] && p.lo.includes(inp.sw)) {
        p.w = inp.sw;
        p.rl = 0;
        p.cd = Math.max(p.cd, 10);
    }
    const w = weapons[p.w];
    if (!w) return out;

    if (inp.r && p.rl === 0) {
        startReload(p, w);
        if (p.rl > 0) out.reloadStarted = true;
    }
    if (p.rl > 0) {
        p.rl--;
        if (p.rl === 0) p.ammo[w.id] = w.maxAmmo;
    }

    if (inp.f && p.rl === 0 && p.cd === 0) {
        if (w.maxAmmo < 0 || p.ammo[w.id] > 0) {
            p.cd = ticksOf(w.fireRate);
            if (w.maxAmmo >= 0) p.ammo[w.id]--;
            p.vx -= Math.cos(p.a) * w.kick;
            p.vy -= Math.sin(p.a) * w.kick;
            out.shot = { w: w.id, x: p.x, y: p.y, a: p.a };
        } else {
            startReload(p, w);
            if (p.rl > 0) out.reloadStarted = true;
        }
    }
    return out;
}

function pushOutOfWalls(x, y, radius, walls) {
    for (let pass = 0; pass < 3; pass++) {
        let moved = false;
        for (const wall of walls) {
            const wx = wall[0];
            const wy = wall[1];
            const ww = wall[2];
            const wh = wall[3];
            const cx = clamp(x, wx, wx + ww);
            const cy = clamp(y, wy, wy + wh);
            const dx = x - cx;
            const dy = y - cy;
            const d2 = dx * dx + dy * dy;
            if (d2 >= radius * radius) continue;
            if (d2 > 1e-9) {
                const d = Math.sqrt(d2);
                x = cx + dx / d * radius;
                y = cy + dy / d * radius;
            } else {
                const left = x - wx;
                const right = wx + ww - x;
                const top = y - wy;
                const bottom = wy + wh - y;
                const least = Math.min(left, right, top, bottom);
                if (least === left) x = wx - radius;
                else if (least === right) x = wx + ww + radius;
                else if (least === top) y = wy - radius;
                else y = wy + wh + radius;
            }
            moved = true;
        }
        if (!moved) break;
    }
    return [x, y];
}

function segmentRect(x0, y0, x1, y1, rect) {
    const dx = x1 - x0;
    const dy = y1 - y0;
    const axes = [[x0, dx, rect[0], rect[0] + rect[2]], [y0, dy, rect[1], rect[1] + rect[3]]];
    let tmin = 0;
    let tmax = 1;
    for (const axis of axes) {
        const start = axis[0];
        const delta = axis[1];
        const low = axis[2];
        const high = axis[3];
        if (Math.abs(delta) < 1e-9) {
            if (start < low || start > high) return null;
        } else {
            let t1 = (low - start) / delta;
            let t2 = (high - start) / delta;
            if (t1 > t2) {
                const swap = t1;
                t1 = t2;
                t2 = swap;
            }
            tmin = Math.max(tmin, t1);
            tmax = Math.min(tmax, t2);
            if (tmin > tmax) return null;
        }
    }
    return tmin;
}

function segmentCircle(x0, y0, x1, y1, cx, cy, radius) {
    const dx = x1 - x0;
    const dy = y1 - y0;
    const fx = x0 - cx;
    const fy = y0 - cy;
    const c = fx * fx + fy * fy - radius * radius;
    if (c <= 0) return 0;
    const a = dx * dx + dy * dy;
    if (a < 1e-12) return null;
    const b = fx * dx + fy * dy;
    if (b >= 0) return null;
    const disc = b * b - a * c;
    if (disc < 0) return null;
    const t = (-b - Math.sqrt(disc)) / a;
    return t >= 0 && t <= 1 ? t : null;
}

function reachableCells(map) {
    if (reachableCache.has(map.id)) return reachableCache.get(map.id);
    const step = 40;
    const clear = 28;
    const cols = Math.floor(map.w / step);
    const rows = Math.floor(map.h / step);
    const isFree = (col, row) => {
        const x = col * step + step / 2;
        const y = row * step + step / 2;
        if (x < clear || y < clear || x > map.w - clear || y > map.h - clear) return false;
        return !map.walls.some(wall => {
            const cx = clamp(x, wall[0], wall[0] + wall[2]);
            const cy = clamp(y, wall[1], wall[1] + wall[3]);
            return (x - cx) * (x - cx) + (y - cy) * (y - cy) < clear * clear;
        });
    };
    const startCol = clamp(Math.floor(map.spawns[0][0][0] / step), 0, cols - 1);
    const startRow = clamp(Math.floor(map.spawns[0][0][1] / step), 0, rows - 1);
    const cells = [];
    if (isFree(startCol, startRow)) {
        const seen = new Uint8Array(cols * rows);
        const stack = [[startCol, startRow]];
        seen[startRow * cols + startCol] = 1;
        while (stack.length) {
            const cell = stack.pop();
            cells.push([cell[0] * step + step / 2, cell[1] * step + step / 2]);
            for (const delta of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
                const nc = cell[0] + delta[0];
                const nr = cell[1] + delta[1];
                if (nc < 0 || nr < 0 || nc >= cols || nr >= rows) continue;
                const index = nr * cols + nc;
                if (seen[index] || !isFree(nc, nr)) continue;
                seen[index] = 1;
                stack.push([nc, nr]);
            }
        }
    } else {
        for (let r = 0; r < rows; r++) {
            for (let c = 0; c < cols; c++) {
                if (isFree(c, r)) cells.push([c * step + step / 2, r * step + step / 2]);
            }
        }
    }
    reachableCache.set(map.id, cells);
    return cells;
}

function spawnPoint(room, team, slot, jitter) {
    const map = catalog.maps[room.mapId];
    const list = map.spawns[team % map.spawns.length];
    const base = list[slot % list.length];
    const stack = Math.floor(slot / list.length);
    let x = base[0];
    let y = base[1];
    if (stack > 0 || jitter) {
        const angle = stack * 1.7 + (jitter ? Math.random() * Math.PI * 2 : 0);
        x += Math.cos(angle) * 40;
        y += Math.sin(angle) * 40;
    }
    const r = PHYS.radius;
    const resolved = pushOutOfWalls(x, y, r + 2, map.walls);
    return [clamp(resolved[0], r, map.w - r), clamp(resolved[1], r, map.h - r)];
}

function makePlayer(room, user, socketId, team, slot, now) {
    const weaponId = hasOwn(catalog.weapons, user.equipped) && canUseWeapon(user.username, user.equipped) ? user.equipped : 'pistol';
    const p = {
        id: user.username,
        username: user.username,
        avatar: user.avatar,
        socketId,
        connected: true,
        left: false,
        settled: false,
        dropAt: 0,
        team,
        slot,
        x: 0,
        y: 0,
        vx: 0,
        vy: 0,
        a: 0,
        w: weaponId,
        lo: [weaponId],
        ammo: {},
        cd: 0,
        rl: 0,
        st: 'alive',
        sm: 1,
        hp: PLAYER_MAX_HP,
        mh: PLAYER_MAX_HP,
        ack: 0,
        lastSeq: 0,
        inq: [],
        budget: 6,
        budgetAt: now,
        kills: 0,
        deaths: 0,
        streak: 0,
        score: 0,
        cash: 0,
        up: { health: 0, speed: 0 },
        ready: false,
        invUntil: 0,
        respawnAt: 0,
        killedBy: null,
        bleed: 0,
        rv: 0,
        rvUntil: 0
    };
    p.ammo[weaponId] = catalog.weapons[weaponId].maxAmmo;
    const point = spawnPoint(room, team, slot, false);
    p.x = point[0];
    p.y = point[1];
    return p;
}

function createRoom(mode, mapId, members) {
    let code = generateCode(8);
    while (rooms[code]) code = generateCode(8);
    const now = Date.now();
    const room = {
        code,
        mode: mode.id,
        category: mode.category,
        mapId,
        phase: 'countdown',
        createdAt: now,
        startsAt: now + COUNTDOWN_MS,
        startedAt: 0,
        endsAt: 0,
        players: new Map(),
        bullets: [],
        zombies: [],
        events: [],
        nextId: 1,
        scores: [0, 0],
        wave: 0,
        waveSt: 'live',
        spawnQueue: [],
        nextSpawnAt: 0,
        prepUntil: 0
    };
    const counts = [0, 0];
    for (const m of members) {
        const user = users[m.username];
        const team = mode.category === 'zombie' ? 0 : (m.team === 1 ? 1 : 0);
        const slot = counts[team]++;
        const p = makePlayer(room, user, m.socketId, team, slot, now);
        room.players.set(m.username, p);
        userRoom.set(m.username, code);
        activityChanged(m.username);
    }
    rooms[code] = room;
    for (const p of room.players.values()) {
        if (p.socketId) io.to(p.socketId).emit('match:start', initPayload(room, p, false));
    }
    return room;
}

function initPayload(room, p, resumed) {
    return {
        code: room.code,
        mode: room.mode,
        category: room.category,
        mapId: room.mapId,
        you: p.id,
        team: p.team,
        resumed,
        startsAt: room.startsAt,
        players: [...room.players.values()].map(o => ({ id: o.id, name: o.username, team: o.team, avatar: o.avatar }))
    };
}

function contextFor(socket) {
    const pl = players[socket.id];
    if (!pl) return null;
    const code = userRoom.get(pl.username);
    const room = code ? rooms[code] : null;
    if (!room) return null;
    const p = room.players.get(pl.username);
    if (!p || p.left || p.socketId !== socket.id) return null;
    return { room, p };
}

function activePlayers(room) {
    return [...room.players.values()].filter(p => !p.left);
}

function playerEntry(p) {
    return {
        id: p.id,
        x: round1(p.x),
        y: round1(p.y),
        a: round2(p.a),
        st: p.st,
        hp: Math.ceil(p.hp),
        mh: p.mh,
        w: p.w,
        k: p.kills,
        d: p.deaths,
        rv: round2(p.rv),
        gh: !!p.ghost
    };
}

function waveState(room, now) {
    if (room.category !== 'zombie' || room.wave === 0) return null;
    const prep = room.waveSt === 'prep';
    const active = activePlayers(room).filter(p => p.connected);
    return {
        n: prep ? room.wave + 1 : room.wave,
        st: prep ? 'prep' : 'live',
        t: prep ? Math.max(0, (room.prepUntil - now) / 1000) : 0,
        left: room.spawnQueue.length + room.zombies.length,
        rd: active.filter(p => p.ready).length,
        of: active.length
    };
}

function meState(p, now) {
    return {
        x: p.x,
        y: p.y,
        vx: p.vx,
        vy: p.vy,
        w: p.w,
        lo: p.lo,
        cd: p.cd,
        rl: p.rl,
        ammo: p.ammo,
        st: p.st,
        sm: p.sm,
        hp: p.hp,
        mh: p.mh,
        ack: p.ack,
        k: p.kills,
        d: p.deaths,
        ks: p.streak,
        cash: p.cash,
        rd: !!p.ready,
        up: p.up,
        inv: p.invUntil > now || !!p.god,
        rv: round2(p.rv),
        bl: p.st === 'down' ? Math.max(0, p.bleed) : 0,
        rs: p.st === 'dead' && p.respawnAt ? Math.max(0, (p.respawnAt - now) / 1000) : 0,
        kb: p.killedBy
    };
}

function broadcastState(room, now) {
    const mode = catalog.modes[room.mode];
    const base = {
        t: now,
        phase: room.phase,
        cd: room.phase === 'countdown' ? Math.max(0, (room.startsAt - now) / 1000) : 0,
        score: room.scores.slice(),
        timer: room.category === 'normal' ? (room.endsAt ? Math.max(0, (room.endsAt - now) / 1000) : mode.duration) : 0,
        wave: waveState(room, now),
        pads: padCooldowns(room, now),
        pl: activePlayers(room).map(playerEntry),
        z: room.zombies.map(z => ({
            id: z.id,
            ty: z.type,
            x: round1(z.x),
            y: round1(z.y),
            a: round2(z.a),
            hp: Math.ceil(z.hp),
            mh: Math.ceil(z.maxHp)
        }))
    };
    if (room.events.length > 300) room.events.length = 300;
    const events = room.events;
    room.events = [];
    for (const p of room.players.values()) {
        if (p.left || !p.connected || !p.socketId) continue;
        io.to(p.socketId).emit('snap', Object.assign({}, base, { me: meState(p, now), ev: events }));
    }
}

function fireShot(room, p, shot, seq) {
    if (room.phase !== 'live') return;
    const w = catalog.weapons[shot.w];
    if (room.bullets.length + w.count > MAX_BULLETS) return;
    const angles = pelletAngles(w, shot.a, p.id, seq);
    const life = (w.life || 100) / 60;
    for (let i = 0; i < angles.length; i++) {
        room.bullets.push({
            key: p.id + '.' + seq + '.' + i,
            owner: p.id,
            team: p.team,
            x: shot.x + Math.cos(shot.a) * 20,
            y: shot.y + Math.sin(shot.a) * 20,
            vx: Math.cos(angles[i]) * w.speed * 60,
            vy: Math.sin(angles[i]) * w.speed * 60,
            damage: w.damage,
            pierce: w.pierce || 1,
            hit: new Set(),
            life,
            weapon: w.id
        });
    }
    room.events.push({ e: 'shot', p: p.id, s: seq, x: round1(shot.x), y: round1(shot.y), a: shot.a, w: w.id });
}

function noteDamage(victim, attackerId, now) {
    if (!victim.dmgBy) victim.dmgBy = new Map();
    victim.dmgBy.set(attackerId, now);
}

function awardKill(room, victim, killer, now) {
    if (killer) killer.score += SCORE_KILL;
    if (killer && victim.dmgBy) {
        for (const [id, t] of victim.dmgBy) {
            if (id === killer.id || now - t > ASSIST_WINDOW_MS) continue;
            const helper = room.players.get(id);
            if (helper && !helper.left) helper.score += SCORE_ASSIST;
        }
    }
    victim.dmgBy = null;
}

function hurtPlayer(room, victim, damage, attacker, weaponId, now) {
    if (victim.left || victim.st !== 'alive' || victim.invUntil > now || victim.god) return false;
    if (attacker) {
        attacker.score += SCORE_HIT;
        noteDamage(victim, attacker.id, now);
    }
    victim.hp -= damage;
    if (victim.hp > 0) return false;
    victim.hp = 0;
    victim.deaths++;
    victim.streak = 0;
    victim.vx = 0;
    victim.vy = 0;
    const x = round1(victim.x);
    const y = round1(victim.y);
    if (room.category === 'normal') {
        victim.st = 'dead';
        victim.respawnAt = now + RESPAWN_MS;
        victim.killedBy = attacker ? attacker.id : null;
        if (attacker) {
            attacker.kills++;
            attacker.streak++;
            room.scores[attacker.team]++;
        }
        room.events.push({ e: 'kill', k: 'p', x, y, by: attacker ? attacker.id : null, id: victim.id, w: weaponId || null });
    } else {
        const rescuer = [...room.players.values()].some(o => o !== victim && !o.left && o.st === 'alive');
        victim.rv = 0;
        if (rescuer) {
            victim.st = 'down';
            victim.bleed = BLEED_SECONDS;
        } else {
            victim.st = 'dead';
        }
        room.events.push({ e: 'down', p: victim.id, x, y });
        awardKill(room, victim, attacker, now);
    }
    return true;
}

function hurtZombie(room, zombie, damage, ownerId, now = Date.now()) {
    if (zombie.dead) return false;
    const owner = room.players.get(ownerId);
    if (owner) {
        owner.score += SCORE_HIT;
        noteDamage(zombie, ownerId, now);
    }
    zombie.hp -= damage;
    if (zombie.hp > 0) return false;
    zombie.dead = true;
    const cash = zombieCash[zombie.type] || 10;
    if (owner) {
        owner.kills++;
        owner.cash += cash;
    }
    awardKill(room, zombie, owner, now);
    room.scores[0]++;
    room.events.push({ e: 'kill', k: 'z', ty: zombie.type, x: round1(zombie.x), y: round1(zombie.y), by: ownerId, cash });
    return true;
}

function restorePlayer(p, hp, now, protection) {
    p.st = 'alive';
    p.hp = hp;
    p.rl = 0;
    p.cd = 0;
    p.rv = 0;
    p.bleed = 0;
    p.respawnAt = 0;
    p.killedBy = null;
    p.invUntil = now + protection;
    for (const id of p.lo) p.ammo[id] = catalog.weapons[id].maxAmmo;
}

function respawnPlayer(room, p, now, jitter) {
    const point = spawnPoint(room, p.team, p.slot, jitter);
    p.x = point[0];
    p.y = point[1];
    p.vx = 0;
    p.vy = 0;
    restorePlayer(p, p.mh, now, SPAWN_PROTECTION_MS);
    room.events.push({ e: 'respawn', p: p.id, x: round1(p.x), y: round1(p.y) });
}

function reviveInPlace(room, p, by, now) {
    restorePlayer(p, Math.max(1, Math.ceil(p.mh * 0.5)), now, 1500);
    room.events.push({ e: 'revive', p: p.id, by: by ? by.id : null });
}

function tryRevive(room, p, now) {
    let target = null;
    let best = REVIVE_RANGE;
    for (const o of room.players.values()) {
        if (o === p || o.left || o.st !== 'down') continue;
        const d = Math.hypot(o.x - p.x, o.y - p.y);
        if (d <= best) {
            best = d;
            target = o;
        }
    }
    if (!target) return;
    target.rv += STEP / REVIVE_SECONDS;
    target.rvUntil = now + 250;
    if (target.rv >= 1) reviveInPlace(room, target, p, now);
}

function buildWave(wave, activeCount) {
    const count = Math.min(6 + wave * 3 + (activeCount - 1) * 4, 120);
    const tankChance = wave >= 4 ? Math.min(0.25, (wave - 3) * 0.03) : 0;
    const fastChance = wave >= 2 ? Math.min(0.35, wave * 0.03) : 0;
    const bosses = wave % 5 === 0 ? 1 + Math.floor(wave / 25) : 0;
    const list = [];
    for (let i = 0; i < count - bosses; i++) {
        const roll = Math.random();
        list.push(roll < tankChance ? 'tank' : (roll < tankChance + fastChance ? 'fast' : 'normal'));
    }
    for (let i = 0; i < bosses; i++) list.push('boss');
    return list;
}

function startWave(room, wave, now) {
    room.wave = wave;
    room.waveSt = 'live';
    room.prepUntil = 0;
    room.spawnQueue = buildWave(wave, Math.max(1, activePlayers(room).length));
    room.nextSpawnAt = now + 800;
    for (const p of room.players.values()) p.ready = false;
    room.events.push({ e: 'wave', k: 'start', n: wave, boss: room.spawnQueue.includes('boss') });
}

function clearWave(room, now) {
    const bonus = 20 + room.wave * 5;
    room.waveSt = 'prep';
    room.prepUntil = now + PREP_MS;
    room.bullets = [];
    for (const p of room.players.values()) {
        if (p.left) continue;
        p.ready = false;
        p.cash += bonus;
        if (p.st === 'down') {
            restorePlayer(p, p.mh, now, SPAWN_PROTECTION_MS);
            room.events.push({ e: 'revive', p: p.id, by: null });
        } else if (p.st === 'dead') {
            respawnPlayer(room, p, now, true);
        } else {
            p.hp = Math.min(p.mh, p.hp + Math.ceil(p.mh * WAVE_CLEAR_HEAL));
        }
    }
    room.events.push({ e: 'wave', k: 'clear', n: room.wave, bonus });
}

function spawnZombie(room, now) {
    const type = room.spawnQueue.shift();
    const stats = zombieStats[type];
    const map = catalog.maps[room.mapId];
    const cells = reachableCells(map);
    const living = [...room.players.values()].filter(p => !p.left && p.st === 'alive' && !p.ghost);
    let best = null;
    let bestDist = -1;
    for (let attempt = 0; attempt < 14 && cells.length; attempt++) {
        const cell = cells[Math.floor(Math.random() * cells.length)];
        let nearest = Infinity;
        for (const p of living) nearest = Math.min(nearest, Math.hypot(p.x - cell[0], p.y - cell[1]));
        if (nearest > bestDist) {
            bestDist = nearest;
            best = cell;
        }
        if (nearest >= 420) break;
    }
    if (!best) best = map.spawns[0][0];
    const scale = 1 + (room.wave - 1) * 0.1;
    const hp = stats.hp * scale;
    room.zombies.push({
        id: room.nextId++,
        type,
        x: best[0],
        y: best[1],
        a: 0,
        hp,
        maxHp: hp,
        radius: catalog.zombieTypes[type].radius,
        speed: stats.speed * Math.min(1.5, 1 + room.wave * 0.01),
        damage: stats.damage * (1 + room.wave * 0.03),
        cooldown: stats.cooldown,
        nextAttack: now + 600,
        stuck: 0,
        sidestepUntil: 0,
        sideDir: 1,
        dead: false
    });
}

function stepZombies(room, now, dt) {
    const map = catalog.maps[room.mapId];
    if (room.waveSt === 'live' && room.spawnQueue.length > 0 && now >= room.nextSpawnAt && room.zombies.length < MAX_ZOMBIES) {
        spawnZombie(room, now);
        room.nextSpawnAt = now + Math.max(150, 700 - room.wave * 8);
    }
    const living = [...room.players.values()].filter(p => !p.left && p.st === 'alive' && !p.ghost);
    for (const z of room.zombies) {
        if (z.dead || living.length === 0) continue;
        let target = living[0];
        let targetDist = Infinity;
        for (const p of living) {
            const d = Math.hypot(p.x - z.x, p.y - z.y);
            if (d < targetDist) {
                targetDist = d;
                target = p;
            }
        }
        const dist = targetDist || 1;
        z.a = Math.atan2(target.y - z.y, target.x - z.x);
        let ux = (target.x - z.x) / dist;
        let uy = (target.y - z.y) / dist;
        if (z.sidestepUntil > now) {
            const sx = -uy * z.sideDir;
            const sy = ux * z.sideDir;
            ux = sx;
            uy = sy;
        }
        const reach = z.radius + PHYS.radius;
        const step = Math.min(z.speed * dt, Math.max(0, dist - reach + 2));
        const resolved = pushOutOfWalls(z.x + ux * step, z.y + uy * step, z.radius, map.walls);
        const moved = Math.hypot(resolved[0] - z.x, resolved[1] - z.y);
        z.x = clamp(resolved[0], z.radius, map.w - z.radius);
        z.y = clamp(resolved[1], z.radius, map.h - z.radius);
        if (step > 0.5 && moved < step * 0.35) {
            z.stuck += dt;
            if (z.stuck > 0.35) {
                z.sidestepUntil = now + 600;
                z.sideDir = Math.random() < 0.5 ? 1 : -1;
                z.stuck = 0;
            }
        } else {
            z.stuck = Math.max(0, z.stuck - dt);
        }
        if (dist <= reach + 4 && now >= z.nextAttack) {
            z.nextAttack = now + z.cooldown * 1000;
            hurtPlayer(room, target, z.damage, null, null, now);
        }
    }
    const count = room.zombies.length;
    for (let i = 0; i < count; i++) {
        const a = room.zombies[i];
        for (let j = i + 1; j < count; j++) {
            const b = room.zombies[j];
            const dx = b.x - a.x;
            const dy = b.y - a.y;
            const min = (a.radius + b.radius) * 0.8;
            const d2 = dx * dx + dy * dy;
            if (d2 >= min * min) continue;
            const d = Math.sqrt(d2) || 0.001;
            const push = (min - d) / 2;
            const nx = dx / d || 1;
            const ny = dy / d;
            a.x -= nx * push;
            a.y -= ny * push;
            b.x += nx * push;
            b.y += ny * push;
        }
    }
}

function stepBullets(room, now, dt) {
    const map = catalog.maps[room.mapId];
    const zombieMode = room.category === 'zombie';
    const kept = [];
    for (const b of room.bullets) {
        b.life -= dt;
        if (b.life <= 0) continue;
        const x0 = b.x;
        const y0 = b.y;
        const x1 = x0 + b.vx * dt;
        const y1 = y0 + b.vy * dt;
        let wallT = Infinity;
        for (const wall of map.walls) {
            const t = segmentRect(x0, y0, x1, y1, wall);
            if (t !== null && t < wallT) wallT = t;
        }
        const hits = [];
        if (zombieMode) {
            for (const z of room.zombies) {
                if (z.dead || b.hit.has(z.id)) continue;
                const t = segmentCircle(x0, y0, x1, y1, z.x, z.y, z.radius + 3);
                if (t !== null && t <= wallT) hits.push({ t, zombie: z });
            }
        } else {
            for (const p of room.players.values()) {
                if (p.left || p.st !== 'alive' || p.team === b.team || p.invUntil > now || p.god || b.hit.has(p.id)) continue;
                const t = segmentCircle(x0, y0, x1, y1, p.x, p.y, PHYS.radius + 3);
                if (t !== null && t <= wallT) hits.push({ t, player: p });
            }
        }
        hits.sort((a, c) => a.t - c.t);
        let spent = false;
        for (const h of hits) {
            const hx = round1(x0 + (x1 - x0) * h.t);
            const hy = round1(y0 + (y1 - y0) * h.t);
            if (h.zombie) {
                if (h.zombie.dead) continue;
                b.hit.add(h.zombie.id);
                b.pierce--;
                room.events.push({ e: 'hit', k: 'z', x: hx, y: hy, d: b.damage, by: b.owner, bk: b.key, rm: b.pierce <= 0 });
                hurtZombie(room, h.zombie, b.damage, b.owner, now);
            } else {
                if (h.player.st !== 'alive') continue;
                b.hit.add(h.player.id);
                b.pierce--;
                room.events.push({ e: 'hit', k: 'p', x: hx, y: hy, d: b.damage, by: b.owner, bk: b.key, rm: b.pierce <= 0 });
                hurtPlayer(room, h.player, b.damage, room.players.get(b.owner) || null, b.weapon, now);
            }
            if (b.pierce <= 0) {
                spent = true;
                break;
            }
        }
        if (spent || wallT <= 1) continue;
        if (x1 < 0 || y1 < 0 || x1 > map.w || y1 > map.h) continue;
        b.x = x1;
        b.y = y1;
        kept.push(b);
    }
    room.bullets = kept;
}

function runInput(room, p, inp, now) {
    const res = simPlayer(p, inp, catalog.maps[room.mapId], catalog.weapons);
    p.ack = inp.seq;
    if (res.shot) fireShot(room, p, res.shot, inp.seq);
    if (inp.u && room.category === 'zombie' && room.phase === 'live' && p.st === 'alive') tryRevive(room, p, now);
}

function drainInputs(room, p, now) {
    const elapsed = clamp((now - p.budgetAt) / 1000, 0, 0.5);
    p.budgetAt = now;
    p.budget = Math.min(MAX_INPUT_BUDGET, p.budget + elapsed * 60 * 1.1);
    while (p.inq.length > 0 && p.budget >= 1) {
        p.budget -= 1;
        runInput(room, p, p.inq.shift(), now);
    }
}

function settle(room, p, outcome) {
    const result = { credits: 0, lines: [] };
    if (p.settled) return result;
    p.settled = true;
    const u = hasUser(p.username) ? users[p.username] : null;
    if (!u || room.startedAt === 0 || outcome === 'none') return result;
    const add = (label, amount) => {
        if (amount > 0) {
            result.lines.push({ label, amount });
            result.credits += amount;
        }
    };
    const s = u.stats;
    s.deaths += p.deaths;
    if (room.category === 'zombie') {
        const survived = Math.max(0, room.wave - 1);
        s.zombieKills += p.kills;
        s.bestWave = Math.max(s.bestWave, room.wave);
        if (outcome !== 'left') {
            add(`Zombies killed (${p.kills})`, p.kills * 2);
            add(`Waves survived (${survived})`, survived * 10);
            if (outcome === 'win') add('Victory bonus', 500);
        }
    } else {
        s.kills += p.kills;
        if (outcome === 'left') {
            s.losses++;
        } else {
            add(`Kills (${p.kills})`, p.kills * 5);
            if (outcome === 'win') {
                s.wins++;
                add('Victory bonus', 50);
            } else if (outcome === 'draw') {
                add('Draw bonus', 25);
            } else {
                s.losses++;
                add('Participation', 10);
            }
        }
    }
    u.credits += result.credits;
    saveUsers();
    return result;
}

function detachPlayer(room, p) {
    if (userRoom.get(p.username) === room.code) userRoom.delete(p.username);
    p.socketId = null;
    p.connected = false;
    p.inq = [];
    resetLobbyReady(p.username);
    activityChanged(p.username);
}

function endRoom(room, winnerTeam, reason) {
    if (room.phase === 'ended') return;
    room.phase = 'ended';
    const live = room.startedAt > 0;
    if (live) {
        metrics.matches++;
        metrics.modes[room.mode] = (metrics.modes[room.mode] || 0) + 1;
        for (const p of room.players.values()) metrics.kills += p.kills;
        saveMetrics();
    }

    const zombie = room.category === 'zombie';
    const maxWave = zombie ? catalog.modes[room.mode].maxWave : 0;
    const summary = [...room.players.values()].map(p => ({
        id: p.id,
        name: p.username,
        team: p.team,
        k: p.kills,
        d: p.deaths,
        sc: p.score
    }));
    for (const p of room.players.values()) {
        if (p.left) continue;
        let outcome = 'none';
        if (live) {
            if (zombie) outcome = reason === 'victory' ? 'win' : 'loss';
            else if (winnerTeam === null) outcome = 'draw';
            else outcome = p.team === winnerTeam ? 'win' : 'loss';
        }
        let result;
        if (zombie) result = reason === 'victory' ? 'victory' : 'gameover';
        else result = outcome === 'win' ? 'win' : (outcome === 'loss' ? 'loss' : 'draw');
        const rewards = settle(room, p, outcome);
        const profile = hasUser(p.username) ? sanitizeProfile(users[p.username]) : null;
        if (p.socketId) {
            io.to(p.socketId).emit('match:end', {
                code: room.code,
                mode: room.mode,
                category: room.category,
                result,
                reason,
                winnerTeam,
                scores: room.scores.slice(),
                wave: room.wave,
                maxWave,
                players: summary,
                rewards,
                profile
            });
            if (profile) io.to(p.socketId).emit('profile', profile);
        }
        detachPlayer(room, p);
    }
    delete rooms[room.code];
}

function checkNormalEnd(room, now) {
    const mode = catalog.modes[room.mode];
    for (let t = 0; t < 2; t++) {
        if (room.scores[t] >= mode.scoreLimit) return endRoom(room, t, 'score');
    }
    const active = [0, 0];
    for (const p of room.players.values()) {
        if (!p.left) active[p.team]++;
    }
    if (active[0] === 0 && active[1] === 0) return endRoom(room, null, 'abandoned');
    if (active[0] === 0) return endRoom(room, 1, 'forfeit');
    if (active[1] === 0) return endRoom(room, 0, 'forfeit');
    if (room.endsAt && now >= room.endsAt) {
        let winner = null;
        if (room.scores[0] > room.scores[1]) winner = 0;
        else if (room.scores[1] > room.scores[0]) winner = 1;
        return endRoom(room, winner, 'time');
    }
}

function checkZombieEnd(room, now) {
    const active = activePlayers(room);
    if (active.length === 0) return endRoom(room, null, 'abandoned');
    if (room.wave === 0) return;
    if (!active.some(p => p.st === 'alive')) return endRoom(room, null, 'defeat');
    if (room.waveSt === 'live') {
        if (room.spawnQueue.length === 0 && room.zombies.length === 0) {
            if (room.wave >= catalog.modes[room.mode].maxWave) return endRoom(room, 0, 'victory');
            clearWave(room, now);
        }
    } else {
        const connected = active.filter(p => p.connected);
        const allReady = connected.length > 0 && connected.every(p => p.ready);
        if (now >= room.prepUntil || allReady) startWave(room, room.wave + 1, now);
    }
}

function forfeit(room, p) {
    if (p.left) return;
    const live = room.phase === 'live';
    p.left = true;
    p.st = 'dead';
    p.connected = false;
    settle(room, p, live ? 'left' : 'none');
    detachPlayer(room, p);
    if (room.phase === 'ended') return;
    if (room.category === 'normal') checkNormalEnd(room, Date.now());
    else checkZombieEnd(room, Date.now());
}

function markDisconnected(room, username) {
    const p = room.players.get(username);
    if (!p || p.left || room.phase === 'ended') return;
    p.connected = false;
    p.socketId = null;
    p.inq = [];
    p.lastSeq = p.ack;
    p.dropAt = Date.now() + RECONNECT_GRACE_MS;
}

function stepPads(room, now) {
    const map = catalog.maps[room.mapId];
    if (!map.pads) return;
    if (!room.padUntil) room.padUntil = map.pads.map(() => 0);
    for (let i = 0; i < map.pads.length; i++) {
        if (now < room.padUntil[i]) continue;
        const pad = map.pads[i];
        const type = catalog.padTypes[pad[2]];
        for (const p of room.players.values()) {
            if (p.left || p.st !== 'alive' || p.hp >= p.mh) continue;
            if (Math.hypot(p.x - pad[0], p.y - pad[1]) > catalog.padRadius) continue;
            const before = p.hp;
            p.hp = Math.min(p.mh, p.hp + type.heal);
            room.padUntil[i] = now + type.cooldown * 1000;
            room.events.push({ e: 'pad', i, p: p.id, x: pad[0], y: pad[1], hp: Math.ceil(p.hp - before) });
            break;
        }
    }
}

function padCooldowns(room, now) {
    if (!room.padUntil) return [];
    return room.padUntil.map(t => Math.max(0, Math.ceil((t - now) / 1000)));
}

function stepRoom(room, now, dt) {
    if (room.phase === 'ended') return;
    if (room.phase === 'countdown' && now >= room.startsAt) {
        room.phase = 'live';
        room.startedAt = now;
        if (room.category === 'normal') room.endsAt = now + catalog.modes[room.mode].duration * 1000;
        for (const p of room.players.values()) p.budgetAt = now;
        if (room.category === 'zombie') startWave(room, 1, now);
    }
    for (const p of [...room.players.values()]) {
        if (!p.left && !p.connected && now >= p.dropAt) forfeit(room, p);
    }
    if (room.phase === 'ended') return;
    for (const p of room.players.values()) {
        if (!p.left && p.connected) drainInputs(room, p, now);
    }
    if (room.phase === 'live') {
        for (const p of room.players.values()) {
            if (p.left) continue;
            if (p.st === 'dead' && room.category === 'normal' && p.respawnAt && now >= p.respawnAt) {
                respawnPlayer(room, p, now, true);
            } else if (p.st === 'down') {
                p.bleed -= dt;
                if (p.rvUntil < now && p.rv > 0) p.rv = Math.max(0, p.rv - dt * 0.5);
                if (p.bleed <= 0) {
                    p.st = 'dead';
                    p.bleed = 0;
                    p.rv = 0;
                }
            }
        }
        if (room.category === 'zombie') stepZombies(room, now, dt);
        stepBullets(room, now, dt);
        stepPads(room, now);
        if (room.category === 'zombie') {
            room.zombies = room.zombies.filter(z => !z.dead);
            checkZombieEnd(room, now);
        } else {
            checkNormalEnd(room, now);
        }
        if (room.phase === 'ended') return;
    }
    broadcastState(room, now);
}

function abortRoom(room) {
    try {
        endRoom(room, null, 'error');
    } catch (err) {
        console.log('ROOM ABORT ERROR:', err);
        for (const p of room.players.values()) {
            if (userRoom.get(p.username) === room.code) userRoom.delete(p.username);
        }
        delete rooms[room.code];
    }
}

let lastTick = Date.now();
const tickTimer = setInterval(() => {
    const now = Date.now();
    const dt = clamp((now - lastTick) / 1000, 0, 0.2);
    lastTick = now;
    for (const code of Object.keys(rooms)) {
        const room = rooms[code];
        if (!room) continue;
        try {
            stepRoom(room, now, dt);
        } catch (err) {
            console.log(`ROOM ERROR (${code}):`, err);
            abortRoom(room);
        }
    }
}, TICK_MS);

const sweepTimer = setInterval(() => {
    const now = Date.now();
    for (const [name, entry] of failedLogins) {
        if (entry.until < now && entry.at + 600000 < now) failedLogins.delete(name);
    }
}, 60000);

function buildMeta() {
    let inMatch = 0;
    for (const code of Object.keys(rooms)) {
        for (const p of rooms[code].players.values()) {
            if (!p.left) inMatch++;
        }
    }
    const queues = {};
    let queued = 0;
    for (const mode of Object.keys(matchQueues)) {
        queues[mode] = matchQueues[mode].length;
        queued += matchQueues[mode].length;
    }
    return { online: io.engine.clientsCount, inMatch, queued, queues };
}

const metaTimer = setInterval(() => {
    io.emit('meta', buildMeta());
}, 3000);

let cpuLast = process.cpuUsage();
let cpuLastAt = Date.now();
let cpuPercent = 0;

const cpuTimer = setInterval(() => {
    const now = Date.now();
    const used = process.cpuUsage(cpuLast);
    const elapsedMicros = (now - cpuLastAt) * 1000;
    cpuPercent = elapsedMicros > 0
        ? Math.min(100, Math.round((used.user + used.system) / elapsedMicros * 100))
        : 0;
    cpuLast = process.cpuUsage();
    cpuLastAt = now;
}, 2000);
cpuTimer.unref();

function buildStats() {
    const meta = buildMeta();
    let activeRooms = 0;
    for (const code of Object.keys(rooms)) {
        if (rooms[code].phase !== 'ended') activeRooms++;
    }
    let topMode = null;
    let topCount = 0;
    for (const id of Object.keys(metrics.modes)) {
        if (metrics.modes[id] > topCount) {
            topCount = metrics.modes[id];
            topMode = catalog.modes[id] ? catalog.modes[id].label : id;
        }
    }
    return {
        online: meta.online,
        inMatch: meta.inMatch,
        queued: meta.queued,
        peak: metrics.peak,
        visits: metrics.visits,
        accounts: Object.keys(users).length,
        bansTotal: bans.length,
        bansActive: bans.filter(b => b.active).length,
        uptime: Math.floor(process.uptime()),
        rooms: activeRooms,
        errors: metrics.errors,
        lastError: metrics.lastError,
        cpu: cpuPercent,
        memory: Math.round(process.memoryUsage().rss / 1048576),
        matches: metrics.matches,
        kills: metrics.kills,
        topMode,
        topModeCount: topCount
    };
}

function createLimiter() {
    const buckets = new Map();
    return (event, perSecond) => {
        const now = Date.now();
        const capacity = Math.max(1, perSecond * 2);
        let bucket = buckets.get(event);
        if (!bucket) {
            bucket = { tokens: capacity, at: now };
            buckets.set(event, bucket);
        }
        bucket.tokens = Math.min(capacity, bucket.tokens + (now - bucket.at) / 1000 * perSecond);
        bucket.at = now;
        if (bucket.tokens < 1) return false;
        bucket.tokens -= 1;
        return true;
    };
}

function bind(socket, allow, event, perSecond, handler) {
    socket.on(event, (...args) => {
        let ack = null;
        if (args.length > 0 && typeof args[args.length - 1] === 'function') ack = args.pop();
        let replied = false;
        const reply = (payload) => {
            if (replied || !ack) return;
            replied = true;
            try {
                ack(payload);
            } catch (err) {
                console.log(`ACK ERROR (${event}):`, err);
            }
        };
        if (!allow(event, perSecond)) {
            L.warn('rate_limited', { event, ip: L.getIp(socket) }, socket.id + ':' + event);
            return reply({ ok: false, error: 'Too many requests' });
        }
        try {
            const outcome = handler(args[0], reply);
            if (outcome && typeof outcome.then === 'function') {
                outcome.catch((err) => {
                    console.log(`HANDLER ERROR (${event}):`, err);
                    recordError(event, err);
                    reply({ ok: false, error: 'Server error' });
                });
            }
        } catch (err) {
            console.log(`HANDLER ERROR (${event}):`, err);
            recordError(event, err);
            reply({ ok: false, error: 'Server error' });
        }
    });
}

function makeFriends(a, b) {
    for (const [x, y] of [[a, b], [b, a]]) {
        x.friendIn = x.friendIn.filter(n => n !== y.username);
        x.friendOut = x.friendOut.filter(n => n !== y.username);
        if (!x.friends.includes(y.username)) x.friends.push(y.username);
    }
}

io.on('connection', (socket) => {
    const ip = L.getIp(socket);
    L.info('connect', { ip });
    console.log(`Client connected: ${socket.id}`);
    metrics.visits++;
    metrics.peak = Math.max(metrics.peak, io.engine.clientsCount);
    saveMetrics();

    const allow = createLimiter();
    const on = (event, perSecond, handler) => bind(socket, allow, event, perSecond, handler);

    socket.use((packet, next) => {
        if (!allow('*', 300)) {
            L.warn('flood_disconnect', { ip });
            socket.disconnect(true);
            return;
        }
        next();
    });

    socket.on('error', (err) => {
        console.log(`Socket error (${socket.id}):`, err && err.message);
    });

    on('hello', 5, (data, reply) => {
        reply({ ok: true, catalog, meta: buildMeta() });
    });

    on('ping:c', 20, (t, reply) => {
        reply({ ok: true, t: Date.now() });
    });

    on('auth:login', 3, async (data, reply) => {
        const d = plain(data);
        const username = d.username;
        const password = d.password;
        if (typeof username !== 'string' || typeof password !== 'string' || !username || !password || username.length > 64 || password.length > 128 || !hasUser(username)) {
            L.warn('login_unknown', { username, ip }, 'unk:' + ip);
            return reply({ ok: false, error: 'Invalid username or password' });
        }
        const lock = failedLogins.get(username);
        if (lock && lock.until > Date.now()) {
            L.warn('login_while_locked', { username, ip }, 'lock:' + ip);
            return reply({ ok: false, error: 'Too many attempts. Try again shortly' });
        }
        const user = users[username];
        const valid = await verifyPassword(user, password);
        if (!socket.connected) return;
        if (!valid) {
            const entry = failedLogins.get(username) || { count: 0, until: 0, at: 0 };
            entry.count++;
            entry.at = Date.now();
            L.warn('login_failed', { username, ip, attempt: entry.count });
            if (entry.count >= 6) {
                entry.until = Date.now() + 60000;
                entry.count = 0;
                L.warn('login_lockout', { username, ip });
            }
            failedLogins.set(username, entry);
            return reply({ ok: false, error: 'Invalid username or password' });
        }
        failedLogins.delete(username);
        const ban = findBan(username);
        if (ban) {
            L.warn('login_banned', { username, ip });
            return reply({ ok: false, error: banMessage(ban) });
        }
        bindSession(socket, user);
        const match = resumeMatch(socket, username);
        const token = issueToken(user);
        L.info('login_ok', { username, ip });
        reply(authPayload(user, token, match));
    });

    on('auth:register', 1, async (data, reply) => {
        const d = plain(data);
        const username = d.username;
        const password = d.password;
        if (!V.isUsername(username)) {
            return reply({ ok: false, error: 'Username must be 3-16 characters: letters, numbers, - and _' });
        }
        if (!/^[A-Za-z0-9_-]+$/.test(username)) {
            return reply({ ok: false, error: 'Username may only contain letters, numbers, - and _' });
        }
        if (typeof password !== 'string' || password.length < 4 || password.length > 128) {
            return reply({ ok: false, error: 'Password must be 4-128 characters' });
        }
        if (findUser(username)) {
            return reply({ ok: false, error: 'Username already taken' });
        }
        const hashed = await hashPassword(password);
        if (!socket.connected) return;
        if (findUser(username)) {
            return reply({ ok: false, error: 'Username already taken' });
        }
        users[username] = normalizeUser(username, {
            username,
            password: hashed,
            avatar: 0,
            credits: 100,
            equipped: 'pistol',
            owned: ['pistol'],
            stats: defaultStats(),
            friends: []
        });
        L.info('register', { username, ip });
        const user = users[username];
        bindSession(socket, user);
        const token = issueToken(user);
        reply(authPayload(user, token, null));
    });

    on('auth:resume', 5, (data, reply) => {
        const token = plain(data).token;
        if (typeof token !== 'string' || token.length < 16 || token.length > 256) {
            return reply({ ok: false, error: 'Session expired' });
        }
        const hash = hashToken(token);
        let found = null;
        for (const name of Object.keys(users)) {
            if (users[name].tokenHash && users[name].tokenHash === hash) {
                found = users[name];
                break;
            }
        }
        if (!found || found.tokenExpires < Date.now()) {
            return reply({ ok: false, error: 'Session expired' });
        }
        const ban = findBan(found.username);
        if (ban) return reply({ ok: false, error: banMessage(ban) });
        bindSession(socket, found);
        const match = resumeMatch(socket, found.username);
        reply(authPayload(found, null, match));
    });

    on('auth:logout', 2, () => {
        const p = players[socket.id];
        if (p && hasUser(p.username)) {
            users[p.username].tokenHash = '';
            users[p.username].tokenExpires = 0;
            saveUsers();
        }
        releaseSession(socket.id);
    });

    on('profile:avatar', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const avatar = plain(data).avatar;
        if (!Number.isInteger(avatar) || avatar < 0 || avatar >= AVATAR_COUNT) return reply({ ok: false, error: 'Invalid avatar' });
        const u = p.profile;
        u.avatar = avatar;
        saveUsers();
        const lobby = lobbyOf(u.username);
        if (lobby) {
            const member = lobby.members.find(m => m.username === u.username);
            if (member) member.avatar = avatar;
            emitLobby(lobby);
        }
        pushFriendsToFriends(u.username);
        reply({ ok: true, profile: sanitizeProfile(u) });
    });

    on('shop:buy', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const id = plain(data).id;
        if (!hasOwn(catalog.weapons, id)) return reply({ ok: false, error: 'Invalid weapon' });
        const w = catalog.weapons[id];
        if (w.adminOnly) return reply({ ok: false, error: 'Staff weapon' });
        const u = p.profile;
        if (u.owned.includes(w.id)) return reply({ ok: false, error: 'Already owned' });
        if (u.credits < w.price) return reply({ ok: false, error: 'Not enough credits' });
        u.credits -= w.price;
        u.owned.push(w.id);
        saveUsers();
        reply({ ok: true, profile: sanitizeProfile(u) });
    });

    on('shop:equip', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const id = plain(data).id;
        const u = p.profile;
        if (typeof id !== 'string' || !hasOwn(catalog.weapons, id)) {
            return reply({ ok: false, error: 'Weapon not owned' });
        }
        if (catalog.weapons[id].adminOnly) {
            if (!canUseWeapon(u.username, id)) return reply({ ok: false, error: 'Staff weapon' });
        } else if (!u.owned.includes(id)) {
            return reply({ ok: false, error: 'Weapon not owned' });
        }
        u.equipped = id;
        saveUsers();
        reply({ ok: true, profile: sanitizeProfile(u) });
    });

    on('friends:list', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        reply({ ok: true, friends: friendsPayload(p.profile) });
    });

    on('friends:search', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const me = p.profile;
        const q = plain(data).q;
        if (typeof q !== 'string') return reply({ ok: false, error: 'Invalid search' });
        const needle = q.trim().toLowerCase();
        if (needle.length < 2 || needle.length > 16) return reply({ ok: true, results: [] });
        const found = [];
        for (const name of Object.keys(users)) {
            if (name === me.username) continue;
            const lower = name.toLowerCase();
            if (!lower.includes(needle)) continue;
            found.push({ name, rank: lower.startsWith(needle) ? 0 : 1 });
        }
        found.sort((a, b) => a.rank - b.rank || a.name.localeCompare(b.name));
        const results = found.slice(0, 10).map(({ name }) => {
            let relation = 'none';
            if (me.friends.includes(name)) relation = 'friend';
            else if (me.friendOut.includes(name)) relation = 'outgoing';
            else if (me.friendIn.includes(name)) relation = 'incoming';
            return { username: name, avatar: users[name].avatar, online: socketByUser.has(name), relation };
        });
        reply({ ok: true, results });
    });

    on('friends:request', 3, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const me = p.profile;
        const target = findUser(plain(data).username);
        if (!target) return reply({ ok: false, error: 'User not found' });
        if (target.username === me.username) return reply({ ok: false, error: 'You cannot add yourself' });
        if (me.friends.includes(target.username)) return reply({ ok: false, error: 'Already friends' });
        if (me.friendOut.includes(target.username)) return reply({ ok: false, error: 'Request already sent' });
        if (me.friendIn.includes(target.username)) {
            makeFriends(me, target);
            notify(target.username, `${me.username} accepted your friend request`, 'good');
        } else {
            if (me.friendOut.length >= 50 || target.friendIn.length >= 50) return reply({ ok: false, error: 'Too many pending requests' });
            if (me.friends.length >= 100 || target.friends.length >= 100) return reply({ ok: false, error: 'Friend list is full' });
            me.friendOut.push(target.username);
            target.friendIn.push(me.username);
            notify(target.username, `${me.username} sent you a friend request`, 'gold');
        }
        saveUsers();
        pushFriends(target.username);
        reply({ ok: true, friends: friendsPayload(me) });
    });

    on('friends:accept', 3, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const me = p.profile;
        const target = findUser(plain(data).username);
        if (!target || !me.friendIn.includes(target.username)) return reply({ ok: false, error: 'No such request' });
        if (me.friends.length >= 100 || target.friends.length >= 100) return reply({ ok: false, error: 'Friend list is full' });
        makeFriends(me, target);
        saveUsers();
        notify(target.username, `${me.username} accepted your friend request`, 'good');
        pushFriends(target.username);
        reply({ ok: true, friends: friendsPayload(me) });
    });

    for (const event of ['friends:decline', 'friends:cancel']) {
        on(event, 3, (data, reply) => {
            const p = players[socket.id];
            if (!p) return reply(NOT_AUTH);
            const me = p.profile;
            const target = findUser(plain(data).username);
            if (!target) return reply({ ok: false, error: 'User not found' });
            me.friendIn = me.friendIn.filter(n => n !== target.username);
            me.friendOut = me.friendOut.filter(n => n !== target.username);
            target.friendIn = target.friendIn.filter(n => n !== me.username);
            target.friendOut = target.friendOut.filter(n => n !== me.username);
            saveUsers();
            pushFriends(target.username);
            reply({ ok: true, friends: friendsPayload(me) });
        });
    }

    on('friends:remove', 3, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const me = p.profile;
        const target = findUser(plain(data).username);
        if (!target) return reply({ ok: false, error: 'User not found' });
        me.friends = me.friends.filter(n => n !== target.username);
        target.friends = target.friends.filter(n => n !== me.username);
        saveUsers();
        pushFriends(target.username);
        reply({ ok: true, friends: friendsPayload(me) });
    });

    on('queue:join', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const modeId = plain(data).mode;
        if (!hasOwn(catalog.modes, modeId)) return reply({ ok: false, error: 'Invalid mode' });
        if (userRoom.has(p.username)) return reply({ ok: false, error: 'Already in a match' });
        if (userLobby.has(p.username)) return reply({ ok: false, error: 'Leave your lobby first' });
        const mode = catalog.modes[modeId];
        if (!matchQueues[modeId]) matchQueues[modeId] = [];
        if (!matchQueues[modeId].includes(socket.id)) {
            removeFromQueues(socket.id);
            if (!matchQueues[modeId]) matchQueues[modeId] = [];
            matchQueues[modeId].push(socket.id);
            activityChanged(p.username);
        }
        reply({
            ok: true,
            queue: { mode: modeId, found: matchQueues[modeId].length, needed: neededFor(mode) }
        });
        tryMatch(modeId);
    });

    on('queue:leave', 10, (data, reply) => {
        removeFromQueues(socket.id);
        reply({ ok: true });
    });

    on('lobby:create', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        if (userRoom.has(p.username)) return reply({ ok: false, error: 'Already in a match' });
        const d = plain(data);
        const category = d.category ? (d.category === 'zombie' ? 'zombie' : 'normal') : 'zombie';
        const defaultMode = category === 'zombie' ? 'z1' : '1v1';
        const defaultMap = category === 'zombie' ? 'mapz1' : 'map1v1';
        removeFromQueues(socket.id);
        leaveLobby(p.username);
        let code = generateCode(6);
        while (lobbies[code] || rooms[code]) code = generateCode(6);
        const lobby = {
            code,
            host: p.username,
            mode: defaultMode,
            mapId: defaultMap,
            category,
            isPublic: d.public === true || d.isPublic === true,
            maxMembers: neededFor(catalog.modes[defaultMode]),
            members: [{ username: p.username, avatar: p.profile.avatar, team: 0, ready: true }]
        };
        lobbies[code] = lobby;
        userLobby.set(p.username, code);
        socket.join(code);
        activityChanged(p.username);
        reply({ ok: true, lobby: lobbyView(lobby) });
    });

    on('lobby:join', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        if (userRoom.has(p.username)) return reply({ ok: false, error: 'Already in a match' });
        const raw = plain(data).code;
        const code = V.lobbyCode(plain(data).code);
        const lobby = code ? lobbies[code] : null;
        if (!lobby) return reply({ ok: false, error: 'Lobby not found' });
        if (lobby.members.some(m => m.username === p.username)) {
            socket.join(code);
            return reply({ ok: true, lobby: lobbyView(lobby) });
        }
        if (lobby.members.length >= lobby.maxMembers) return reply({ ok: false, error: 'Lobby is full' });
        removeFromQueues(socket.id);
        leaveLobby(p.username);
        lobby.members.push({ username: p.username, avatar: p.profile.avatar, team: balancedTeam(lobby), ready: false });
        userLobby.set(p.username, code);
        socket.join(code);
        activityChanged(p.username);
        emitLobby(lobby);
        reply({ ok: true, lobby: lobbyView(lobby) });
    });

    on('lobby:leave', 10, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        leaveLobby(p.username);
        reply({ ok: true });
    });

    for (const event of ['lobby:set', 'lobby:settings']) {
        on(event, 10, (data, reply) => {
            const p = players[socket.id];
            if (!p) return reply(NOT_AUTH);
            const lobby = lobbyOf(p.username);
            if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
            if (lobby.host !== p.username) return reply({ ok: false, error: 'Only the host can change settings' });
            const d = plain(data);
            let mode = catalog.modes[lobby.mode];
            let mapId = lobby.mapId;
            if (d.mode !== undefined) {
                if (!hasOwn(catalog.modes, d.mode)) return reply({ ok: false, error: 'Invalid mode' });
                if (catalog.modes[d.mode].category !== lobby.category) return reply({ ok: false, error: 'Mode does not match lobby type' });
                mode = catalog.modes[d.mode];
            }
            if (d.mapId !== undefined) {
                if (!hasOwn(catalog.maps, d.mapId) || catalog.maps[d.mapId].category !== lobby.category) return reply({ ok: false, error: 'Invalid map' });
                mapId = d.mapId;
            }
            if (lobby.members.length > neededFor(mode)) return reply({ ok: false, error: 'Too many players for that mode' });
            const changed = mode.id !== lobby.mode || mapId !== lobby.mapId;
            lobby.mode = mode.id;
            lobby.mapId = mapId;
            lobby.maxMembers = neededFor(mode);
            if (d.public !== undefined) lobby.isPublic = d.public === true;
            if (changed) {
                lobby.members.forEach((m, i) => {
                    if (lobby.category === 'normal') m.team = i % 2;
                    m.ready = m.username === lobby.host;
                });
            }
            emitLobby(lobby);
            reply({ ok: true, lobby: lobbyView(lobby) });
        });
    }

    on('lobby:ready', 10, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const lobby = lobbyOf(p.username);
        if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
        const member = lobby.members.find(m => m.username === p.username);
        const requested = plain(data).ready;
        member.ready = p.username === lobby.host ? true : (typeof requested === 'boolean' ? requested : !member.ready);
        emitLobby(lobby);
        reply({ ok: true, lobby: lobbyView(lobby) });
    });

    on('lobby:team', 10, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const lobby = lobbyOf(p.username);
        if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
        if (lobby.category !== 'normal') return reply({ ok: false, error: 'Teams are not used in this lobby' });
        const team = plain(data).team === 1 ? 1 : 0;
        const member = lobby.members.find(m => m.username === p.username);
        const occupied = lobby.members.filter(m => m.team === team && m !== member).length;
        if (occupied >= catalog.modes[lobby.mode].teamSize) return reply({ ok: false, error: 'Team is full' });
        member.team = team;
        if (p.username !== lobby.host) member.ready = false;
        emitLobby(lobby);
        reply({ ok: true, lobby: lobbyView(lobby) });
    });

    on('lobby:kick', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const lobby = lobbyOf(p.username);
        if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
        if (lobby.host !== p.username) return reply({ ok: false, error: 'Only the host can remove players' });
        const name = plain(data).username;
        const member = lobby.members.find(m => m.username === name);
        if (!member || member.username === p.username) return reply({ ok: false, error: 'That player is not in your lobby' });
        const targetSocket = socketByUser.get(name);
        leaveLobby(name);
        if (targetSocket) io.to(targetSocket).emit('lobby:closed', { reason: 'You were removed from the lobby' });
        reply({ ok: true });
    });

    on('lobby:invite', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const lobby = lobbyOf(p.username);
        if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
        if (lobby.members.length >= lobby.maxMembers) return reply({ ok: false, error: 'Lobby is full' });
        const target = findUser(plain(data).username);
        if (!target) return reply({ ok: false, error: 'User not found' });
        if (!p.profile.friends.includes(target.username)) return reply({ ok: false, error: 'You can only invite friends' });
        if (lobby.members.some(m => m.username === target.username)) return reply({ ok: false, error: 'Already in your lobby' });
        const targetSocket = socketByUser.get(target.username);
        if (!targetSocket) return reply({ ok: false, error: `${target.username} is offline` });
        if (userRoom.has(target.username)) return reply({ ok: false, error: `${target.username} is in a match` });
        io.to(targetSocket).emit('lobby:invite', { code: lobby.code, from: p.username, mode: lobby.mode, avatar: p.profile.avatar });
        reply({ ok: true });
    });

    on('lobby:start', 3, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const lobby = lobbyOf(p.username);
        if (!lobby) return reply({ ok: false, error: 'Not in a lobby' });
        if (lobby.host !== p.username) return reply({ ok: false, error: 'Only the host can start the match' });
        if (lobby.members.some(m => !m.ready)) return reply({ ok: false, error: 'Not everyone is ready' });
        const mode = catalog.modes[lobby.mode];
        if (mode.category === 'normal') {
            const counts = [0, 0];
            for (const m of lobby.members) counts[m.team === 1 ? 1 : 0]++;
            if (counts[0] === 0 || counts[1] === 0) return reply({ ok: false, error: 'Both teams need players' });
            if (counts[0] > mode.teamSize || counts[1] > mode.teamSize) return reply({ ok: false, error: 'A team has too many players' });
        } else if (lobby.members.length > mode.teamSize) {
            return reply({ ok: false, error: 'Too many players for that mode' });
        }
        const members = lobby.members.map(m => ({
            username: m.username,
            team: m.team,
            socketId: socketByUser.get(m.username)
        }));
        const problem = MI.checkRoster(mode, lobby.mapId, members, {
            maps: catalog.maps,
            hasUser,
            isBanned: (name) => !!findBan(name),
            inRoom: (name) => userRoom.has(name)
        });
        if (problem) return reply({ ok: false, error: problem });
        if (members.some(m => !m.socketId || userRoom.has(m.username))) return reply({ ok: false, error: 'A player is unavailable' });
        for (const m of members) removeFromQueues(m.socketId);
        reply({ ok: true });
        createRoom(mode, lobby.mapId, members);
    });

    on('browser:list', 5, (data, reply) => {
        if (!players[socket.id]) return reply(NOT_AUTH);
        const category = plain(data).category;
        const list = Object.values(lobbies)
            .filter(l => l.isPublic && l.members.length < l.maxMembers && (!category || l.category === category))
            .slice(0, 50)
            .map(l => ({
                code: l.code,
                host: l.host,
                mode: l.mode,
                mapId: l.mapId,
                category: l.category,
                players: l.members.length,
                maxMembers: l.maxMembers
            }));
        reply({ ok: true, lobbies: list });
    });

    on('in', 80, (data) => {
        const ctx = contextFor(socket);
        if (!ctx || ctx.room.phase === 'ended' || !Array.isArray(data)) return;
        const p = ctx.p;
        const count = Math.min(data.length, 64);
        for (let i = 0; i < count; i++) {
            const inp = V.parseInputEntry(data[i], p.a);
            if (!inp || inp.seq <= p.lastSeq) continue;
            p.lastSeq = inp.seq;
            p.inq.push(inp);
        }
        if (p.inq.length > MAX_INPUT_QUEUE) p.inq.splice(0, p.inq.length - MAX_INPUT_QUEUE);
    });

    on('match:buy', 5, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'Not in a match' });
        const room = ctx.room;
        const p = ctx.p;
        if (room.category !== 'zombie') return reply({ ok: false, error: 'The supply drop is only available in zombie mode' });
        if (room.phase !== 'live' || room.waveSt !== 'prep') return reply({ ok: false, error: 'The supply drop is only open between waves' });
        const d = plain(data);
        if (d.kind === 'weapon') {
            if (!hasOwn(catalog.weapons, d.id)) return reply({ ok: false, error: 'Invalid weapon' });
            const w = catalog.weapons[d.id];
            if (w.adminOnly) return reply({ ok: false, error: 'Staff weapon' });
            if (p.lo.includes(w.id)) return reply({ ok: false, error: 'Already owned' });
            if (p.cash < w.price) return reply({ ok: false, error: 'Not enough credits' });
            p.cash -= w.price;
            p.lo.push(w.id);
            p.ammo[w.id] = w.maxAmmo;
            return reply({ ok: true });
        }
        if (d.kind === 'upgrade') {
            if (!hasOwn(catalog.upgrades, d.id)) return reply({ ok: false, error: 'Invalid upgrade' });
            const u = catalog.upgrades[d.id];
            const level = p.up[d.id] | 0;
            if (level >= u.max) return reply({ ok: false, error: 'Already maxed out' });
            const cost = Math.floor(u.cost * Math.pow(u.growth || 1.5, level));
            if (p.cash < cost) return reply({ ok: false, error: 'Not enough credits' });
            p.cash -= cost;
            p.up[d.id] = level + 1;
            if (d.id === 'health') {
                p.mh += 25;
                p.hp = Math.min(p.mh, p.hp + 25);
            } else if (d.id === 'speed') {
                p.sm = 1 + 0.1 * (level + 1);
            }
            return reply({ ok: true });
        }
        reply({ ok: false, error: 'Invalid purchase' });
    });

    on('match:ready', 10, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'Not in a match' });
        const room = ctx.room;
        if (room.category !== 'zombie' || room.phase !== 'live' || room.waveSt !== 'prep') {
            return reply({ ok: false, error: 'No wave is waiting to start' });
        }
        const requested = plain(data).ready;
        ctx.p.ready = typeof requested === 'boolean' ? requested : !ctx.p.ready;
        reply({ ok: true });
    });

    on('match:leave', 5, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'Not in a match' });
        forfeit(ctx.room, ctx.p);
        const user = players[socket.id] ? players[socket.id].profile : null;
        if (user) sendProfile(user.username);
        reply({ ok: true, profile: user ? sanitizeProfile(user) : null });
    });

    on('dev:stats', 2, (data, reply) => {
        if (!staffName(socket.id, 'mod')) return reply({ ok: false, error: 'No permission' });
        reply({
            ok: true,
            meta: buildMeta(),
            stats: buildStats(),
            rooms: Object.keys(rooms).length,
            bans: bans.slice().reverse().slice(0, 100),
            log: adminLog.slice(-40).reverse()
        });
    });

    on('dev:servers', 2, (data, reply) => {
        if (!staffName(socket.id, 'mod')) return reply({ ok: false, error: 'No permission' });
        const list = [];
        for (const code of Object.keys(rooms)) {
            const room = rooms[code];
            if (room.phase === 'ended') continue;
            list.push({
                code,
                label: catalog.modes[room.mode].label,
                map: catalog.maps[room.mapId].name,
                phase: room.phase,
                wave: room.wave,
                players: activePlayers(room).map(p => p.username)
            });
        }
        reply({ ok: true, servers: list.slice(0, 60) });
    });

    on('dev:join', 1, (data, reply) => {
        const me = staffName(socket.id, 'mod');
        if (!me) return reply({ ok: false, error: 'No permission' });
        const d = plain(data);
        const room = typeof d.code === 'string' && hasOwn(rooms, d.code) ? rooms[d.code] : null;
        if (!room || room.phase === 'ended') return reply({ ok: false, error: 'Server not found' });
        if (userRoom.has(me)) return reply({ ok: false, error: 'You are already in a match' });
        if (lobbyOf(me)) return reply({ ok: false, error: 'Leave your lobby first' });
        if (isQueued(socket.id)) return reply({ ok: false, error: 'Leave the queue first' });
        const now = Date.now();
        const crew = activePlayers(room);
        let team = 0;
        if (room.category === 'normal') {
            const onTeam0 = crew.filter(p => p.team === 0).length;
            team = onTeam0 <= crew.length - onTeam0 ? 0 : 1;
        }
        const slot = crew.filter(p => p.team === team).length;
        const p = makePlayer(room, users[me], socket.id, team, slot, now);
        p.invUntil = now + SPAWN_PROTECTION_MS;
        room.players.set(me, p);
        userRoom.set(me, room.code);
        activityChanged(me);
        socket.emit('match:start', initPayload(room, p, false));
        reply({ ok: true });
    });

    on('admin:cmd', 5, (data, reply) => {
        const pl = players[socket.id];
        if (!pl) return reply(NOT_AUTH);
        const d = plain(data);
        const cmd = typeof d.cmd === 'string' && hasOwn(ADMIN_CMDS, d.cmd) ? ADMIN_CMDS[d.cmd] : null;
        if (!cmd) return reply({ ok: false, error: 'Unknown command' });
        if (!hasRole(pl.username, cmd.level)) {
            L.warn('admin_denied', { user: pl.username, cmd: d.cmd, ip });
            return reply({ ok: false, error: 'No permission' });
        }
        const target = typeof d.target === 'string' ? d.target.trim().slice(0, 32) : '';
        const arg = typeof d.arg === 'string' ? d.arg.trim().slice(0, 120) : '';
        reply(cmd.run(pl.username, target, arg));
    });

    on('news:list', 5, (data, reply) => {
        reply({ ok: true, news: news.slice(-20).reverse() });
    });

    on('news:post', 1, (data, reply) => {
        const pl = players[socket.id];
        if (!pl) return reply(NOT_AUTH);
        if (!hasRole(pl.username, 'admin')) return reply({ ok: false, error: 'No permission' });
        const d = plain(data);
        const title = typeof d.title === 'string' ? d.title.trim().slice(0, 60) : '';
        const body = typeof d.body === 'string' ? d.body.trim().slice(0, 500) : '';
        if (!title || !body) return reply({ ok: false, error: 'Title and text are required' });
        news.push({ id: Date.now(), title, body, by: pl.username, time: Date.now() });
        if (news.length > 100) news.shift();
        saveNews();
        reply({ ok: true });
    });


    on('chat:history', 5, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'You are not in a match' });
        reply({ ok: true, history: ctx.room.chat || [] });
    });

    on('chat:send', 1, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'You are not in a match' });
        const text = cleanChatText(plain(data).text);
        if (!text) return reply({ ok: false, error: 'Message is empty' });
        const msg = addChatMessage(ctx.room, ctx.p, text);
        for (const member of ctx.room.players.values()) {
            if (member.socketId && !member.left) io.to(member.socketId).emit('chat:msg', msg);
        }
        reply({ ok: true });
    });

    socket.on('disconnect', () => {
        console.log(`Client disconnected: ${socket.id}`);
        releaseSession(socket.id);
    });
});

process.on('uncaughtException', (err) => {
    console.log('UNCAUGHT ERROR (server kept running):', err);
    recordError('uncaught', err);
});
process.on('unhandledRejection', (err) => {
    console.log('UNHANDLED PROMISE ERROR (server kept running):', err);
    recordError('promise', err);
});

let shuttingDown = false;

function shutdown() {
    if (shuttingDown) return;
    shuttingDown = true;
    clearInterval(tickTimer);
    clearInterval(sweepTimer);
    clearInterval(metaTimer);
    if (saveTimer) clearTimeout(saveTimer);
    saveUsersSync();
    DB.snapshot(usersFile);
    try {
        fs.writeFileSync(metricsFile, JSON.stringify(metrics, null, 2));
    } catch (err) {
        console.log('Error saving metrics:', err);
    }
    L.flushSync();
    io.close(() => process.exit(0));
    setTimeout(() => process.exit(0), 1000).unref();
}

process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
DB.startBackups([usersFile, bansFile, newsFile], 30 * 60 * 1000);

http.listen(PORT, '0.0.0.0', () => {
    console.log(`NEON SURVIVAL OVERDRIVE SERVER RUNNING ON PORT ${PORT}`);
});