const express = require('express');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const DATA_DIR = process.env.RAILWAY_VOLUME_MOUNT_PATH || process.env.DATA_DIR || __dirname;
try { fs.mkdirSync(DATA_DIR, { recursive: true }); } catch (e) { }
const { promisify } = require('util')
const scryptAsync = promisify(crypto.scrypt);
if (typeof global.FRAMING_ALLOWED === 'undefined') global.FRAMING_ALLOWED = false;
const V = require('../security/12-inputValidation');
const L = require('../security/11-logging');
const D = require('../security/10-ddosResilience');
const DB = require('../security/9-databaseSecurity');
const MI = require('../security/8-matchIntegrity');
const E = require('../security/6-economyProtection');
const C = require('../security/5-chatSecurity');
const A = require('../security/4-accountProtection');
const R = require('../security/3-rateLimiter');
const S = require('../security/2-serverValidation');
const AC = require('../security/1-antiCheat');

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
const ROUND_LOADOUT_MS = 5000;
const VS_INTRO_MS = 3200;
const ROUND_OVER_MS = 3400;
const ROUND_LIVE_MAX_MS = 90000;
const SLOT_TYPES = ['gun', 'spear', 'sword', 'bow'];
const LOADOUT_SLOTS = SLOT_TYPES.length;
const weaponType = (w) => w.type || 'gun';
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
const DASH = { speed: 30, cooldown: 1.5 };
const BOW_SLOW = 0.45;
const MELEE_DEF = {
    spear: { jabCd: 0.45, reach: 90, jabHalf: 12, jabMul: 0.5, throwMul: 1.5, throwSpeed: 21, throwLife: 46 },
    sword: { swingCd: 0.5, reach: 82, arc: 2.4 },
    bow: { chargeTime: 0.9, minPower: 0.25, minSpeed: 9, maxSpeed: 28, minLife: 22, maxLife: 80, drawCd: 0.25 }
};
const mv = (w, k) => (w[k] !== undefined ? w[k] : (MELEE_DEF[weaponType(w)] || {})[k]);

const CHAT_MAX_LEN = 200;
const CHAT_HISTORY = 200;

const SCORE_HIT = 1;
const SCORE_KILL = 10;
const SCORE_ASSIST = 5;
const ASSIST_WINDOW_MS = 10000;

const SOLO_RULES = { ffa: 1, gungame: 1, laststand: 1 };
const isSolo = (mode) => !!mode && hasOwn(SOLO_RULES, mode.rule);
const FLAG_PICKUP_RADIUS = 44;
const FLAG_CAPTURE_RADIUS = 64;
const FLAG_RETURN_MS = 20000;
const HILL_CAPTURE_SECONDS = 5;
const HILL_DECAY_SECONDS = 8;
const HILL_MOVE_SECONDS = 75;
const LAST_STAND_TICK_MS = 500;
const LAST_STAND_STAGES = [
    { wait: 30, shrink: 25, to: 0.62 },
    { wait: 20, shrink: 20, to: 0.42 },
    { wait: 15, shrink: 18, to: 0.27 },
    { wait: 12, shrink: 15, to: 0.15 },
    { wait: 8, shrink: 12, to: 0.06 }
];

const T_MIN = 60 * 1000;
const T_HOUR = 60 * T_MIN;
const T_DAY = 24 * T_HOUR;
const TOURNEY_START_HOUR_UTC = 18;
const TOURNEY_MATCH_GRACE_MS = 3 * T_MIN;
const TOURNEY_MAX_REPLAYS = 2;

const catalog = {
    modes: {
        'z1': { id: 'z1', label: 'Zombies 1s', category: 'zombie', teamSize: 1, maxWave: 100 },
        'z2': { id: 'z2', label: 'Zombies 2s', category: 'zombie', teamSize: 2, maxWave: 100 },
        'z3': { id: 'z3', label: 'Zombies 3s', category: 'zombie', teamSize: 3, maxWave: 100 },
        'z4': { id: 'z4', label: 'Zombies 4s', category: 'zombie', teamSize: 4, maxWave: 100 },
        '1v1': { id: '1v1', label: '1v1 Deathmatch', category: 'normal', rule: 'tdm', teamSize: 1, rounds: true, scoreLimit: 5, duration: 720 },
        '2v2': { id: '2v2', label: '2v2 Team Battle', category: 'normal', rule: 'tdm', teamSize: 2, rounds: true, scoreLimit: 5, duration: 780 },
        '3v3': { id: '3v3', label: '3v3 Team Battle', category: 'normal', rule: 'tdm', teamSize: 3, rounds: true, scoreLimit: 5, duration: 840 },
        '4v4': { id: '4v4', label: '4v4 Pure Chaos', category: 'normal', rule: 'tdm', teamSize: 4, rounds: true, scoreLimit: 5, duration: 900 },
        'ffa': { id: 'ffa', label: 'Free For All', category: 'normal', rule: 'ffa', teamSize: 1, minPlayers: 2, maxPlayers: 8, queueSize: 6, scoreLimit: 20, duration: 360, map: 'mapz3' },
        'ctf': { id: 'ctf', label: 'Capture the Flag', category: 'normal', rule: 'ctf', teamSize: 3, scoreLimit: 3, duration: 600, map: 'map3v3' },
        'koth': { id: 'koth', label: 'King of the Hill', category: 'normal', rule: 'koth', teamSize: 3, scoreLimit: 100, duration: 600, map: 'map4v4' },
        'gungame': {
            id: 'gungame', label: 'Gun Game', category: 'normal', rule: 'gungame', teamSize: 8, minPlayers: 2, maxPlayers: 8, queueSize: 4, scoreLimit: 12, duration: 480, map: 'map2v2',
            ladder: ['smg', 'rifle', 'shotgun', 'carbine', 'pulsar', 'autoshot', 'minigun', 'flame', 'revolver', 'sniper', 'annihilator', 'pistol']
        },
        'tdm': { id: 'tdm', label: 'Team Deathmatch', category: 'normal', rule: 'tdm', teamSize: 4, scoreLimit: 30, duration: 600, map: 'map4v4' },
        'laststand': { id: 'laststand', label: 'Last Stand', category: 'normal', rule: 'laststand', teamSize: 10, minPlayers: 2, maxPlayers: 10, queueSize: 6, scoreLimit: 0, duration: 420, map: 'mapz3' }
    },
    maps: {
        'mapz1': {
            id: 'mapz1',
            name: 'Neon Lab',
            category: 'zombie',
            blurb: 'Tight corridors and horde bottlenecks.',
            w: 2000,
            h: 2000,
            walls: [[400, 400, 1200, 60], [400, 1500, 1200, 60], [400, 400, 60, 1160], [1540, 400, 60, 1160]],
            spawns: [[[1000, 1000]]],
            pads: [[600, 600, 'small'], [1400, 600, 'small'], [600, 1400, 'small'], [1400, 1400, 'small'], [1000, 600, 'mid'], [1000, 1400, 'mid'], [1000, 800, 'big']]
        },
        'mapz2': {
            id: 'mapz2',
            name: 'Cyber City',
            category: 'zombie',
            blurb: 'Open streets with high zombie velocity.',
            w: 2400,
            h: 2400,
            walls: [[600, 600, 300, 300], [1500, 600, 300, 300], [600, 1500, 300, 300], [1500, 1500, 300, 300]], spawns: [[[1200, 1200]]],
            pads: [[250, 250, 'small'], [2150, 250, 'small'], [250, 2150, 'small'], [2150, 2150, 'small'], [1200, 700, 'mid'], [1200, 1700, 'mid'], [700, 1200, 'mid'], [1700, 1200, 'mid'], [1200, 1000, 'big']]
        },
        'map1v1': {
            id: 'map1v1',
            name: 'Grid Arena',
            category: 'normal',
            blurb: 'Symmetrical arena for duel matches.',
            w: 1600,
            h: 1600,
            walls: [[700, 700, 200, 200]],
            spawns: [[[300, 800]], [[1300, 800]]],
            pads: [[400, 400, 'small'], [1200, 400, 'small'], [400, 1200, 'small'], [1200, 1200, 'small'], [800, 560, 'mid'], [800, 1040, 'mid'], [800, 200, 'big'], [800, 1400, 'big']]
        },
        'map2v2': {
            id: 'map2v2',
            name: 'Neon Courtyard',
            category: 'normal',
            blurb: 'Mid-sized tactical map.',
            w: 2000,
            h: 2000,
            walls: [[500, 500, 200, 1000], [1300, 500, 200, 1000]],
            spawns: [[[300, 1000]], [[1700, 1000]]],
            pads: [[300, 500, 'small'], [300, 1500, 'small'], [1700, 500, 'small'], [1700, 1500, 'small'], [1000, 700, 'mid'], [1000, 1300, 'mid'], [1000, 1000, 'big']]
        },
        'map3v3': {
            id: 'map3v3', name: 'Hex Foundry', category: 'normal', blurb: 'Wide lanes and a central block for 3v3 fights.',
            w: 2400, h: 1800,
            walls: [
                [1100, 800, 200, 200],
                [900, 300, 600, 60], [900, 1440, 600, 60],
                [600, 400, 60, 400], [600, 1000, 60, 400],
                [1740, 400, 60, 400], [1740, 1000, 60, 400]
            ],
            spawns: [[[200, 600], [200, 900], [200, 1200]], [[2200, 600], [2200, 900], [2200, 1200]]],
            pads: [[400, 300, 'small'], [400, 1500, 'small'], [2000, 300, 'small'], [2000, 1500, 'small'], [1200, 500, 'mid'], [1200, 1300, 'mid'], [900, 900, 'big'], [1500, 900, 'big']]
        },
        'map4v4': {
            id: 'map4v4', name: 'Gold Citadel', category: 'normal', blurb: 'A big fortress map built for 4v4 team fights.',
            w: 2800, h: 2200,
            walls: [
                [1200, 900, 400, 60], [1200, 1240, 400, 60],
                [1000, 300, 800, 60], [1000, 1840, 800, 60],
                [700, 500, 60, 500], [700, 1200, 60, 500],
                [2040, 500, 60, 500], [2040, 1200, 60, 500],
                [300, 300, 150, 150], [2350, 300, 150, 150], [300, 1750, 150, 150], [2350, 1750, 150, 150]
            ],
            spawns: [[[200, 700], [200, 950], [200, 1250], [200, 1500]], [[2600, 700], [2600, 950], [2600, 1250], [2600, 1500]]],
            pads: [[500, 200, 'small'], [2300, 200, 'small'], [500, 2000, 'small'], [2300, 2000, 'small'], [1400, 500, 'mid'], [1400, 1700, 'mid'], [1000, 1100, 'mid'], [1800, 1100, 'mid'], [1400, 1100, 'big']]
        },
        'mapz3': {
            id: 'mapz3', name: 'Reactor Core', category: 'zombie', blurb: 'Defend the reactor ring. Four gaps, four choke points.',
            w: 2600, h: 2600,
            walls: [
                [1000, 1000, 250, 60], [1350, 1000, 250, 60], [1000, 1540, 250, 60], [1350, 1540, 250, 60],
                [1000, 1060, 60, 190], [1000, 1350, 60, 190], [1540, 1060, 60, 190], [1540, 1350, 60, 190],
                [400, 400, 300, 100], [1900, 400, 300, 100], [400, 2100, 300, 100], [1900, 2100, 300, 100],
                [1250, 400, 100, 300], [1250, 1900, 100, 300], [400, 1250, 100, 300], [2100, 1250, 100, 300]
            ],
            spawns: [[[1200, 1200], [1400, 1200], [1200, 1400], [1400, 1400]]],
            pads: [[200, 200, 'small'], [2400, 200, 'small'], [200, 2400, 'small'], [2400, 2400, 'small'], [1300, 800, 'mid'], [1300, 1800, 'mid'], [800, 1300, 'mid'], [1800, 1300, 'mid'], [1300, 1300, 'big']]
        },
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
        'carbine': { id: 'carbine', name: 'BMG', damage: 24, count: 1, fireRate: 0.08, speed: 28, maxAmmo: 50, price: 4000, color: '#00ff99', reload: 1, kick: 1.2, spread: 0.12 },
        'spear': { id: 'spear', type: 'spear', name: 'Iron Spear', damage: 60, count: 1, fireRate: 1.5, speed: 30, maxAmmo: -1, price: 800, color: '#c8a165', reload: 0, kick: 0, spread: 0.01, jabDamage: 30, jabCd: 0.45, reach: 90, throwDamage: 90, throwSpeed: 21, throwLife: 46 },
        'sword': { id: 'sword', type: 'sword', name: 'Plasma Blade', damage: 45, count: 1, fireRate: 0.5, speed: 22, maxAmmo: -1, price: 600, color: '#00e5ff', reload: 0, kick: 0, spread: 0.01, swingCd: 0.5, reach: 82, arc: 2.4 },
        'bow': { id: 'bow', type: 'bow', name: 'Hunter Bow', damage: 35, count: 1, fireRate: 0.8, speed: 26, maxAmmo: -1, price: 700, color: '#7cff6b', reload: 0, kick: 0, spread: 0.01, chargeTime: 0.9, minPower: 0.25, minSpeed: 9, maxSpeed: 28, minLife: 22, maxLife: 80, drawCd: 0.25 },
        'trident': { id: 'trident', type: 'spear', name: 'Storm Trident', damage: 75, count: 1, fireRate: 1.5, speed: 30, maxAmmo: -1, price: 1800, color: '#4fc3ff', reload: 0, kick: 0, spread: 0.01, jabDamage: 38, jabCd: 0.4, reach: 100, throwDamage: 110, throwSpeed: 24, throwLife: 50 },
        'katana': { id: 'katana', type: 'sword', name: 'Katana', damage: 38, count: 1, fireRate: 0.5, speed: 22, maxAmmo: -1, price: 1200, color: '#ff4d6d', reload: 0, kick: 0, spread: 0.01, swingCd: 0.35, reach: 78, arc: 2.0 },
        'longbow': { id: 'longbow', type: 'bow', name: 'Longbow', damage: 55, count: 1, fireRate: 0.8, speed: 26, maxAmmo: -1, price: 2200, color: '#ffd166', reload: 0, kick: 0, spread: 0.01, chargeTime: 1.2, minPower: 0.2, minSpeed: 10, maxSpeed: 34, minLife: 24, maxLife: 95, drawCd: 0.3 },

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

const MAX_LEVEL = 200;
const xpToNext = (lvl) => lvl >= MAX_LEVEL ? 0 : Math.round(80 + 18 * (Math.min(lvl, 100) - 1) + 0.35 * (Math.min(lvl, 100) - 1) ** 2);
const MAX_XP = (() => { let t = 0; for (let l = 1; l < MAX_LEVEL; l++) t += xpToNext(l); return t; })();
const levelCredits = (l) => 50 + l * 5 + (l % 10 === 0 ? 250 : 0);

function levelInfo(xp) {
    const total = clamp(Math.floor(Number(xp) || 0), 0, MAX_XP);
    let level = 1;
    let rem = total;
    while (level < MAX_LEVEL && rem >= xpToNext(level)) { rem -= xpToNext(level); level++; }
    return { level, into: level >= MAX_LEVEL ? 0 : rem, need: xpToNext(level), total };
}

const lv = (n) => ({ level: n });
const bd = (id) => ({ badge: id });
const items = (rows) => rows.map(([id, name, rule, v]) => ({ id, name, rule: rule || null, v: v || '' }));
const PROG = {
    titles: items([
        ['rookie', 'Rookie', lv(1)], ['survivor', 'Survivor', lv(5)], ['scrapper', 'Scrapper', lv(10)], ['hunter', 'Hunter', lv(15)],
        ['gunslinger', 'Gunslinger', lv(20)], ['veteran', 'Veteran', lv(30)], ['warden', 'Warden', lv(40)], ['neon_knight', 'Neon Knight', lv(50)],
        ['warlord', 'Warlord', lv(65)], ['legend', 'Legend', lv(80)], ['neon_god', 'Neon God', lv(100)],
        ['horde_ender_t', 'Horde Ender', bd('horde_ender')], ['duelist_t', 'The Duelist', bd('duelist')], ['wave_breaker_t', 'Wave Breaker', bd('wave_breaker')],
        ['unbroken', 'The Unbroken', bd('flawless')], ['champion_t', 'Champion', bd('champion')], ['apocalypse_t', 'Apocalypse Walker', bd('apocalypse')],
        ['cr_contender', 'Contender', { rank: 'bronze' }], ['cr_legend', 'Living Legend', { rank: 'legend' }]
    ]),
    skins: items([
        ['none', 'Default'], ['ember', 'Ember', lv(3), '#ff5500'], ['aqua', 'Aqua', lv(8), '#33ffff'], ['toxic', 'Toxic', lv(12), '#b6ff00'],
        ['royal', 'Royal', lv(18), '#8866ff'], ['rose', 'Rose', lv(25), '#ff8fb8'], ['crimson', 'Crimson', lv(35), '#ff0033'], ['gold', 'Gold', lv(45), '#ffd000'],
        ['prism', 'Prism', lv(60), 'prism'], ['void', 'Void', lv(75), '#7a00ff'], ['phantom', 'Phantom', bd('undefeated'), '#ffffff'],
        ['cr_auric', 'Auric', { rank: 'gold' }, '#ffc107'], ['cr_regal', 'Regal', { rank: 'champion' }, '#c084fc']
    ]),
    frames: items([
        ['none', 'None'], ['ring', 'Neon Ring', lv(2)], ['hazard', 'Hazard', lv(10)], ['plasma', 'Plasma', lv(20)], ['inferno', 'Inferno', lv(30)],
        ['gilded', 'Gilded', lv(50)], ['prismatic', 'Prismatic', lv(80)], ['laurel', 'Laurel', bd('apocalypse')],
        ['cr_silver', 'Silver Crest', { rank: 'silver' }], ['cr_facet', 'Facet', { rank: 'diamond' }]
    ]),
    colors: items([
        ['none', 'Default'], ['cyan', 'Cyan', lv(4), '#00ffee'], ['lime', 'Lime', lv(14), '#a6ff00'], ['magenta', 'Magenta', lv(22), '#ff3cf0'],
        ['gold', 'Gold', lv(40), '#ffd000'], ['prism', 'Prismatic', lv(90), 'prism'],
        ['cr_ion', 'Ion', { rank: 'platinum' }, '#7ee7ff']
    ]),
    badges: [
        ['first_blood', 'First Blood', 'Get your first kill', 'common', '★'], ['zombie_bane', 'Zombie Bane', 'Kill 500 zombies', 'rare', '☣'],
        ['horde_ender', 'Horde Ender', 'Kill 5,000 zombies', 'epic', '☠'], ['duelist', 'Duelist', 'Get 100 PvP kills', 'rare', '⚔'],
        ['executioner', 'Executioner', 'Get 1,000 PvP kills', 'epic', '✖'], ['victor', 'Victor', 'Win a PvP match', 'common', '✚'],
        ['champion', 'Champion', 'Win 25 PvP matches', 'rare', '♛'], ['undefeated', 'Undefeated', 'Win 100 PvP matches', 'legendary', '♚'],
        ['wave_runner', 'Wave Runner', 'Reach wave 10', 'common', '⚑'], ['wave_breaker', 'Wave Breaker', 'Reach wave 25', 'rare', '⚑'],
        ['last_stand', 'Last Stand', 'Reach wave 50', 'epic', '⛨'], ['apocalypse', 'Apocalypse', 'Reach wave 100', 'legendary', '✹'],
        ['streaker', 'Streaker', 'Get a 10 kill streak in PvP', 'epic', '↯'], ['flawless', 'Flawless', 'Win a PvP match without dying', 'rare', '◆'],
        ['challenger', 'Challenger', 'Complete 10 challenges', 'common', '✦'], ['overachiever', 'Overachiever', 'Complete 50 challenges', 'epic', '✧'],
        ['level_25', 'Level 25', 'Reach level 25', 'rare', '25'], ['level_50', 'Level 50', 'Reach level 50', 'epic', '50'], ['level_100', 'Level 100', 'Reach the max level', 'legendary', '100']
    ].map(([id, name, desc, rarity, icon]) => ({ id, name, desc, rarity, icon }))
};
const BADGE_RULES = {
    first_blood: u => u.stats.kills + u.stats.zombieKills >= 1, zombie_bane: u => u.stats.zombieKills >= 500, horde_ender: u => u.stats.zombieKills >= 5000,
    duelist: u => u.stats.kills >= 100, executioner: u => u.stats.kills >= 1000, victor: u => u.stats.wins >= 1,
    champion: u => u.stats.wins >= 25, undefeated: u => u.stats.wins >= 100, wave_runner: u => u.stats.bestWave >= 10,
    wave_breaker: u => u.stats.bestWave >= 25, last_stand: u => u.stats.bestWave >= 50, apocalypse: u => u.stats.bestWave >= 100,
    streaker: u => u.prog.bestStreak >= 10, flawless: u => u.prog.flawless >= 1, challenger: u => u.prog.cc >= 10, overachiever: u => u.prog.cc >= 50,
    level_25: u => levelInfo(u.prog.xp).level >= 25, level_50: u => levelInfo(u.prog.xp).level >= 50, level_100: u => levelInfo(u.prog.xp).level >= 100
};
const CHALLENGES = [
    { id: 'kills25', label: 'Get 25 kills in any mode', metric: 'kills', target: 25, xp: 150 },
    { id: 'zk60', label: 'Kill 60 zombies', metric: 'zk', target: 60, xp: 150 },
    { id: 'waves8', label: 'Survive 8 waves in total', metric: 'waves', target: 8, xp: 150 },
    { id: 'wins2', label: 'Win 2 PvP matches', metric: 'wins', target: 2, xp: 175 },
    { id: 'play3', label: 'Finish 3 matches', metric: 'matches', target: 3, xp: 100 },
    { id: 'streak5', label: 'Reach a 5 kill streak in PvP', metric: 'streak', target: 5, xp: 150, max: true },
    { id: 'flawless', label: 'Win a PvP match without dying', metric: 'flawless', target: 1, xp: 200 }
];
catalog.progression = {
    maxLevel: MAX_LEVEL, titles: PROG.titles, skins: PROG.skins, frames: PROG.frames, colors: PROG.colors, badges: PROG.badges,
    challenges: CHALLENGES.map(c => ({ id: c.id, label: c.label, target: c.target, xp: c.xp }))
};
const SLOTS = { title: 'titles', skin: 'skins', frame: 'frames', color: 'colors' };

function normalizeProg(raw) {
    const r = plain(raw);
    const n = (v) => Number.isFinite(v) && v > 0 ? Math.floor(v) : 0;
    const str = (v, max = 32) => typeof v === 'string' ? v.slice(0, max) : '';
    const d = plain(r.daily);
    const dp = {};
    for (const c of CHALLENGES) { const v = n(plain(d.prog)[c.id]); if (v) dp[c.id] = Math.min(v, c.target); }
    return {
        xp: Math.min(n(r.xp), MAX_XP), title: str(r.title), skin: str(r.skin), frame: str(r.frame), color: str(r.color),
        badges: Array.isArray(r.badges) ? [...new Set(r.badges.filter(id => PROG.badges.some(b => b.id === id)))] : [],
        cc: n(r.cc), flawless: n(r.flawless), bestStreak: n(r.bestStreak),
        daily: { day: str(d.day, 10), prog: dp, done: Array.isArray(d.done) ? d.done.filter(id => CHALLENGES.some(c => c.id === id)) : [] }
    };
}

function ruleMet(u, rule) {
    if (!rule) return true;
    if (rule.level) return levelInfo(u.prog.xp).level >= rule.level;
    if (rule.badge) return u.prog.badges.includes(rule.badge);
    if (rule.rank) return rankRuleMet(u.username, rule.rank);
    return false;
}

function fixEquipped(u) {
    let changed = false;
    for (const slot of Object.keys(SLOTS)) {
        const it = PROG[SLOTS[slot]].find(i => i.id === u.prog[slot]);
        if (!it || !ruleMet(u, it.rule)) {
            const fallback = slot === 'title' ? 'rookie' : 'none';
            if (u.prog[slot] !== fallback) changed = true;
            u.prog[slot] = fallback;
        }
    }
    return changed;
}

function unlockedIds(u) {
    const out = new Set();
    for (const slot of Object.keys(SLOTS)) for (const it of PROG[SLOTS[slot]]) if (ruleMet(u, it.rule)) out.add(slot + ':' + it.id);
    return out;
}

function describeUnlocks(u, before) {
    const out = [];
    for (const slot of Object.keys(SLOTS)) {
        for (const it of PROG[SLOTS[slot]]) {
            if (!before.has(slot + ':' + it.id) && ruleMet(u, it.rule)) out.push({ slot, id: it.id, name: it.name });
        }
    }
    return out;
}

function awardBadges(u) {
    const fresh = [];
    for (const b of PROG.badges) {
        if (u.prog.badges.includes(b.id) || !BADGE_RULES[b.id](u)) continue;
        u.prog.badges.push(b.id);
        fresh.push({ id: b.id, name: b.name, rarity: b.rarity, icon: b.icon });
    }
    return fresh;
}

function grantXp(u, amount) {
    const before = levelInfo(u.prog.xp);
    u.prog.xp = Math.min(MAX_XP, u.prog.xp + Math.max(0, Math.floor(amount)));
    const after = levelInfo(u.prog.xp);
    const levelUps = [];
    for (let l = before.level + 1; l <= after.level; l++) {
        const c = levelCredits(l);
        u.credits += c;
        levelUps.push({ level: l, credits: c });
    }
    return { before, after, levelUps };
}

const dayKey = (now) => new Date(now || Date.now()).toISOString().slice(0, 10);

function dailyIds(day) {
    const seed = Math.floor(Date.parse(day + 'T00:00:00Z') / 86400000) || 0;
    return CHALLENGES.map((c, i) => ({ id: c.id, r: hashRand(seed * 97 + i * 31) })).sort((a, b) => a.r - b.r).slice(0, 3).map(c => c.id);
}

function rollDaily(prog) {
    const day = dayKey();
    if (prog.daily.day !== day) prog.daily = { day, prog: {}, done: [] };
}

function awardProgress(u, p, room, outcome) {
    const prog = u.prog;
    const unlockedBefore = unlockedIds(u);
    const zombie = room.category === 'zombie';
    const survived = Math.max(0, room.wave - 1);
    const lines = [];
    const addXp = (label, amount) => { if (amount > 0) lines.push({ label, amount: Math.floor(amount) }); };
    addXp('Match completed', 25);
    if (zombie) {
        addXp(`Zombies killed (${p.kills})`, p.kills * 4);
        addXp(`Waves survived (${survived})`, survived * 20);
        if (outcome === 'win') addXp('Victory bonus', 1000);
    } else {
        addXp(`Kills (${p.kills})`, p.kills * 10);
        if (outcome === 'win') addXp('Victory bonus', 100);
        else if (outcome === 'draw') addXp('Draw bonus', 50);
    }
    const won = !zombie && outcome === 'win';
    const m = { kills: p.kills, zk: zombie ? p.kills : 0, waves: survived * (zombie ? 1 : 0), wins: won ? 1 : 0, matches: 1, streak: p.bestStreak || 0, flawless: won && p.deaths === 0 ? 1 : 0 };
    if (m.flawless) prog.flawless++;
    prog.bestStreak = Math.max(prog.bestStreak, m.streak);
    rollDaily(prog);
    const challenges = [];
    for (const id of dailyIds(prog.daily.day)) {
        const c = CHALLENGES.find(x => x.id === id);
        if (prog.daily.done.includes(id)) continue;
        const cur = prog.daily.prog[id] || 0;
        const next = Math.min(c.target, c.max ? Math.max(cur, m[c.metric]) : cur + m[c.metric]);
        prog.daily.prog[id] = next;
        if (next >= c.target) {
            prog.daily.done.push(id);
            prog.cc++;
            addXp('Challenge: ' + c.label, c.xp);
            challenges.push(c.label);
        }
    }
    const gained = lines.reduce((s, l) => s + l.amount, 0);
    const g = grantXp(u, gained);
    const badges = awardBadges(u);
    return {
        lines, gained, challenges, badges, unlocks: describeUnlocks(u, unlockedBefore), levelUps: g.levelUps,
        fromLevel: g.before.level, fromInto: g.before.into, fromNeed: g.before.need,
        level: g.after.level, into: g.after.into, need: g.after.need
    };
}

function progView(u) {
    const prog = u.prog;
    rollDaily(prog);
    const li = levelInfo(prog.xp);
    return {
        level: li.level, xp: li.total, into: li.into, need: li.need, maxLevel: MAX_LEVEL,
        title: prog.title, skin: prog.skin, frame: prog.frame, color: prog.color,
        rank: lbRankForUser(u.username), cr: lbRating(u.username),
        badges: prog.badges.slice(), unlocked: [...unlockedIds(u)], challengesDone: prog.cc,
        daily: dailyIds(prog.daily.day).map(id => {
            const c = CHALLENGES.find(x => x.id === id);
            return { id, label: c.label, target: c.target, xp: c.xp, progress: prog.daily.prog[id] || 0, done: prog.daily.done.includes(id) };
        })
    };
}

function skinOf(u) {
    const it = u && u.prog ? PROG.skins.find(s => s.id === u.prog.skin) : null;
    return it && ruleMet(u, it.rule) && it.v ? it.v : '';
}

const metricsFile = path.join(DATA_DIR, 'stats.json');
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

const MAX_HISTORY = 20;

function normalizeHistory(raw) {
    if (!Array.isArray(raw)) return [];
    const n = (v, max) => Number.isFinite(v) ? clamp(Math.floor(v), 0, max) : 0;
    const out = [];
    for (const item of raw) {
        const h = plain(item);
        if (typeof h.mode !== 'string' || !hasOwn(catalog.modes, h.mode)) continue;
        out.push({
            t: n(h.t, 8.64e15),
            mode: h.mode,
            outcome: ['win', 'loss', 'draw', 'left'].includes(h.outcome) ? h.outcome : 'loss',
            team: n(h.team, 1),
            kills: n(h.kills, 9999),
            deaths: n(h.deaths, 9999),
            acc: Number.isFinite(h.acc) ? n(h.acc, 100) : null,
            dur: n(h.dur, 86400),
            xp: n(h.xp, 1e9),
            wave: n(h.wave, 1000),
            scores: Array.isArray(h.scores) ? [n(h.scores[0], 9999), n(h.scores[1], 9999)] : [0, 0],
            players: (Array.isArray(h.players) ? h.players : []).slice(0, 8).map(q => {
                const pl = plain(q);
                return {
                    name: typeof pl.name === 'string' ? pl.name.slice(0, 32) : '',
                    team: n(pl.team, 1), k: n(pl.k, 9999), d: n(pl.d, 9999), sc: n(pl.sc, 1e9)
                };
            })
        });
        if (out.length >= MAX_HISTORY) break;
    }
    return out;
}

function recordMatch(u, room, p, outcome, xp) {
    const shots = p.shots || 0;
    u.history.unshift({
        t: Date.now(),
        mode: room.mode,
        outcome,
        team: p.team,
        kills: p.kills,
        deaths: p.deaths,
        acc: shots > 0 ? Math.min(100, Math.round((p.hits || 0) / shots * 100)) : null,
        dur: Math.max(0, Math.round((Date.now() - room.startedAt) / 1000)),
        xp,
        wave: room.category === 'zombie' ? room.wave : 0,
        scores: room.scores.slice(),
        players: [...room.players.values()].map(q => ({ name: q.username, team: q.team, k: q.kills, d: q.deaths, sc: q.score }))
    });
    if (u.history.length > MAX_HISTORY) u.history.length = MAX_HISTORY;
}

const usersFile = path.join(DATA_DIR, 'users.json');
const usersTempFile = usersFile + '.tmp';
let users = Object.create(null);

function defaultStats() {
    return {
        kills: 0,
        deaths: 0,
        wins: 0,
        losses: 0,
        zombieKills: 0,
        bestWave: 0,
        winStreak: 0,
        bestWinStreak: 0
    };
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
    for (const key of Object.keys(stats)) {
        stats[key] = Number.isFinite(rawStats[key]) ? rawStats[key] : 0;
    }
    u.friends = nameList(u.friends, name);
    u.friendIn = nameList(u.friendIn, name);
    u.friendOut = nameList(u.friendOut, name);
    delete u.token;
    u.tokenHash = typeof u.tokenHash === 'string' ? u.tokenHash : '';
    u.tokenExpires = Number.isFinite(u.tokenExpires) ? u.tokenExpires : 0;
    const progRaw = u.prog;
    const histRaw = u.history;
    DB.clampUser(u);
    u.prog = normalizeProg(progRaw);
    u.history = normalizeHistory(histRaw);
    return u;
}

if (fs.existsSync(usersFile)) {
    console.log(`ECONOMY AUDIT: ${E.auditAll(users)} fixes`);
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
            fs.copyFileSync(usersFile, path.join(DATA_DIR, `users.corrupt-${Date.now()}.bak`));
        } catch (copyErr) {
            console.log("DATABASE BACKUP ERROR:", copyErr);
        }
        users = Object.create(null);
    }
}

A.buildTokenIndex(users);
A.countLegacy(users);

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

const lbFile = path.join(DATA_DIR, 'leaderboard.json');
const LB_LIMIT = 50;
const LB_CACHE_MS = 4000;
const LB_MIN_WINRATE_MATCHES = 10;
const LB_MIN_CR_MATCHES = 5;
const CR_START = 1000;
const CR_K = 32;
const CR_FLOOR = 0;
const CR_CEIL = 10000;
const CR_RANKS = [
    { id: 'bronze', min: 0 }, { id: 'silver', min: 1128 }, { id: 'gold', min: 1256 },
    { id: 'platinum', min: 1384 }, { id: 'diamond', min: 1512 },
    { id: 'champion', min: 1640 }, { id: 'legend', min: 1768 }
];
const RANKED_CR_WINDOW_START = 100;
const RANKED_CR_WINDOW_STEP = 50;
const RANKED_CR_WINDOW_WAIT_MS = 15000;
const RANKED_CR_WINDOW_MAX = 600;
const LB_BOARDS = { global: 1, weekly: 1, monthly: 1, kills: 1, winrate: 1, cr: 1, zombie: 1 };
const DAY_MS = 86400000;

function lbNum(value, max = 1e12) {
    return Number.isFinite(value) && value > 0 ? Math.min(Math.floor(value), max) : 0;
}

function lbCleanRecord(raw) {
    const r = plain(raw);
    const cr = Number.isFinite(r.cr) ? clamp(Math.round(r.cr), CR_FLOOR, CR_CEIL) : CR_START;
    const peak = Number.isFinite(r.peak) ? clamp(Math.round(r.peak), CR_FLOOR, CR_CEIL) : cr;
    return { cr, peak: Math.max(cr, peak), rated: lbNum(r.rated, 1e7), zw: lbNum(r.zw, 1e8) };
}

function lbCleanPeriod(raw) {
    const r = plain(raw);
    const rows = plain(r.players);
    const players = Object.create(null);
    for (const name of Object.keys(rows)) {
        const e = plain(rows[name]);
        players[name] = { xp: lbNum(e.xp), elims: lbNum(e.elims, 1e9), wins: lbNum(e.wins, 1e8), matches: lbNum(e.matches, 1e8) };
    }
    return { key: typeof r.key === 'string' ? r.key.slice(0, 16) : '', players };
}

function lbEmpty() {
    return {
        players: Object.create(null),
        weekly: { key: '', players: Object.create(null) },
        monthly: { key: '', players: Object.create(null) },
        season: null
    };
}

function lbLoad() {
    const out = lbEmpty();
    try {
        if (fs.existsSync(lbFile)) {
            const raw = fs.readFileSync(lbFile, 'utf8');
            if (raw) {
                const parsed = plain(JSON.parse(raw));
                const rows = plain(parsed.players);
                for (const name of Object.keys(rows)) out.players[name] = lbCleanRecord(rows[name]);
                out.weekly = lbCleanPeriod(parsed.weekly);
                out.monthly = lbCleanPeriod(parsed.monthly);
                const season = plain(parsed.season);
                if (typeof season.key === 'string' && Number.isFinite(season.startAt) && Number.isFinite(season.endAt)) {
                    out.season = { key: season.key.slice(0, 16), startAt: season.startAt, endAt: season.endAt };
                }
            }
        }
    } catch (err) {
        console.log('LEADERBOARD ERROR:', err);
        try {
            fs.copyFileSync(lbFile, path.join(DATA_DIR, `leaderboard.corrupt-${Date.now()}.bak`));
        } catch (copyErr) {
            console.log('LEADERBOARD BACKUP ERROR:', copyErr);
        }
        return lbEmpty();
    }
    return out;
}

let lb = lbLoad();
let lbTimer = null;
let lbSaving = false;
let lbDirty = false;
const lbCache = new Map();

function lbSave() {
    lbDirty = true;
    if (!lbTimer && !lbSaving) lbTimer = setTimeout(lbFlush, 500);
}

function lbFlush() {
    lbTimer = null;
    if (!lbDirty || lbSaving) return;
    lbDirty = false;
    lbSaving = true;
    const tmp = lbFile + '.tmp';
    fs.promises.writeFile(tmp, JSON.stringify(lb)).then(() => fs.promises.rename(tmp, lbFile)).then(() => {
        lbSaving = false;
        if (lbDirty && !lbTimer) lbTimer = setTimeout(lbFlush, 500);
    }).catch((err) => {
        console.log('Error saving leaderboard:', err);
        lbSaving = false;
        lbDirty = true;
        if (!lbTimer) lbTimer = setTimeout(lbFlush, 2000);
    });
}

function lbSaveSync() {
    try {
        const tmp = lbFile + '.tmp';
        fs.writeFileSync(tmp, JSON.stringify(lb));
        fs.renameSync(tmp, lbFile);
        lbDirty = false;
    } catch (err) {
        console.log('Error saving leaderboard:', err);
    }
}

function lbNewRecord(seedWaves) {
    return { cr: CR_START, peak: CR_START, rated: 0, zw: lbNum(seedWaves, 1e8) };
}

(function seedLeaderboard() {
    let seeded = false;
    for (const name of Object.keys(users)) {
        if (hasOwn(lb.players, name)) continue;
        const best = users[name].stats ? users[name].stats.bestWave : 0;
        lb.players[name] = lbNewRecord(Math.max(0, lbNum(best, 1000) - 1));
        seeded = true;
    }
    if (seeded) lbSave();
})();
lbRollSeason(Date.now());
let startupCosmeticsChanged = false;
for (const name of Object.keys(users)) startupCosmeticsChanged = fixEquipped(users[name]) || startupCosmeticsChanged;
if (startupCosmeticsChanged) saveUsers();
function lbRec(name) {
    if (!hasOwn(lb.players, name)) lb.players[name] = lbNewRecord(0);
    return lb.players[name];
}

function lbRating(name) {
    lbRollSeason(Date.now());
    return hasOwn(lb.players, name) ? lb.players[name].cr : CR_START;
}

function lbWeek(now) {
    const d = new Date(now);
    const sinceMonday = (d.getUTCDay() + 6) % 7;
    const start = Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate() - sinceMonday);
    return { key: new Date(start).toISOString().slice(0, 10), resetsAt: start + 7 * DAY_MS };
}

function lbMonth(now) {
    const d = new Date(now);
    return { key: d.toISOString().slice(0, 7), resetsAt: Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1) };
}

function lbRoll(now) {
    const week = lbWeek(now);
    const month = lbMonth(now);
    let rolled = false;
    if (lb.weekly.key !== week.key) {
        lb.weekly = { key: week.key, players: Object.create(null) };
        rolled = true;
    }
    if (lb.monthly.key !== month.key) {
        lb.monthly = { key: month.key, players: Object.create(null) };
        rolled = true;
    }
    if (rolled) {
        lbCache.clear();
        lbSave();
    }
    return { week, month };
}

function lbPeriodEntry(period, name) {
    if (!hasOwn(period.players, name)) period.players[name] = { xp: 0, elims: 0, wins: 0, matches: 0 };
    return period.players[name];
}

function lbSeasonAt(now) {
    const d = new Date(now);
    const quarter = Math.floor(d.getUTCMonth() / 3);
    const startAt = Date.UTC(d.getUTCFullYear(), quarter * 3, 1);
    const endAt = Date.UTC(d.getUTCFullYear(), (quarter + 1) * 3, 1);
    return { key: `${d.getUTCFullYear()}-Q${quarter + 1}`, startAt, endAt };
}

function lbRollSeason(now) {
    const current = lbSeasonAt(now);
    if (lb.season && lb.season.key === current.key) return current;
    const hadPreviousSeason = !!lb.season;
    lb.season = current;
    if (hadPreviousSeason) {
        for (const name of Object.keys(lb.players)) {
            const rec = lb.players[name];
            rec.cr = CR_START;
            rec.peak = CR_START;
            rec.rated = 0;
        }
    }
    let userChanged = false;
    for (const name of Object.keys(users)) userChanged = fixEquipped(users[name]) || userChanged;
    if (userChanged) saveUsers();
    lbCache.clear();
    lbSave();
    return current;
}

function lbRankForRating(rating) {
    let rank = CR_RANKS[0].id;
    for (const tier of CR_RANKS) if (rating >= tier.min) rank = tier.id;
    return rank;
}

function lbRankForUser(username) {
    lbRollSeason(Date.now());
    const rec = hasOwn(lb.players, username) ? lb.players[username] : null;
    return rec && rec.rated > 0 ? lbRankForRating(rec.cr) : null;
}

function rankRuleMet(username, requiredRank) {
    lbRollSeason(Date.now());
    const rec = hasOwn(lb.players, username) ? lb.players[username] : null;
    const rank = rec && rec.rated > 0 ? lbRankForRating(Math.max(rec.cr, rec.peak)) : null;
    if (!rank) return false;
    const actualIndex = CR_RANKS.findIndex(t => t.id === rank);
    const requiredIndex = CR_RANKS.findIndex(t => t.id === requiredRank);
    return requiredIndex >= 0 && actualIndex >= requiredIndex;
}

function lbRecordMatch(u, room, p, outcome, xpGained) {
    lbRoll(Date.now());
    lbRollSeason(Date.now());
    const name = u.username;
    const zombie = room.category === 'zombie';
    const won = !zombie && outcome === 'win';
    for (const period of [lb.weekly, lb.monthly]) {
        const e = lbPeriodEntry(period, name);
        e.xp += lbNum(xpGained, 1e9);
        e.elims += lbNum(p.kills, 1e6);
        if (outcome !== 'left') e.matches++;
        if (won) e.wins++;
    }
    const rec = lbRec(name);
    let change = null;
    if (zombie) {
        rec.zw += Math.max(0, room.wave - 1);
    } else if (room.ranked === true && room.seasonKey === lb.season.key) {
        const foes = [...room.players.values()].filter(q => q.team !== p.team);
        if (foes.length > 0) {
            const foeAvg = foes.reduce((sum, q) => sum + (Number.isFinite(q.cr0) ? q.cr0 : CR_START), 0) / foes.length;
            const actual = outcome === 'win' ? 1 : (outcome === 'draw' ? 0.5 : 0);
            const expected = 1 / (1 + Math.pow(10, (foeAvg - rec.cr) / 400));
            let delta = Math.round(CR_K * (actual - expected));
            if (actual === 1 && delta < 1) delta = 1;
            if (actual === 0 && delta > -1) delta = -1;
            const before = rec.cr;
            rec.cr = clamp(before + delta, CR_FLOOR, CR_CEIL);
            rec.peak = Math.max(rec.peak, rec.cr);
            rec.rated++;
            change = { before, after: rec.cr, delta: rec.cr - before, rank: lbRankForRating(rec.cr) };
        }
    }
    lbCache.clear();
    lbSave();
    if (change) {
        try {
            fixEquipped(u);
        } catch (err) {
            recordError('cosmetics', err);
        }
    }
    return change;
}

function lbBannedSet() {
    const set = new Set();
    for (const b of bans) {
        if (b && b.active && typeof b.username === 'string') set.add(b.username.toLowerCase());
    }
    return set;
}

function lbRows(board, sort, now) {
    const banned = lbBannedSet();
    const period = board === 'weekly' ? lb.weekly : (board === 'monthly' ? lb.monthly : null);
    const rows = [];
    for (const name of Object.keys(users)) {
        if (banned.has(name.toLowerCase())) continue;
        const u = users[name];
        const s = u.stats;
        let row = null;
        if (board === 'global') {
            const xp = u.prog.xp;
            row = { n: name, v: xp, d: {}, q: xp > 0 };
        } else if (period) {
            const e = hasOwn(period.players, name) ? period.players[name] : { xp: 0, elims: 0, wins: 0, matches: 0 };
            row = { n: name, v: e.xp, d: { elims: e.elims, wins: e.wins, matches: e.matches }, q: e.xp > 0 };
        } else if (board === 'kills') {
            const total = s.kills + s.zombieKills;
            row = { n: name, v: total, d: { pvp: s.kills, zombies: s.zombieKills }, q: total > 0 };
        } else if (board === 'winrate') {
            const decided = s.wins + s.losses;
            const rate = decided > 0 ? Math.round(s.wins / decided * 1000) / 10 : 0;
            row = { n: name, v: rate, d: { wins: s.wins, losses: s.losses, matches: decided }, q: decided >= LB_MIN_WINRATE_MATCHES };
        } else if (board === 'cr') {
            const r = hasOwn(lb.players, name) ? lb.players[name] : lbNewRecord(0);
            row = { n: name, v: r.cr, d: { peak: r.peak, rated: r.rated }, q: r.rated >= LB_MIN_CR_MATCHES };
        } else if (board === 'zombie') {
            const r = lbRec(name);
            const v = sort === 'total' ? r.zw : s.bestWave;
            row = { n: name, v, d: { best: s.bestWave, total: r.zw, zk: s.zombieKills }, q: v > 0 };
        }
        if (row) rows.push(row);
    }
    return rows;
}

function lbSorted(rows, board, sort) {
    const list = rows.filter(r => r.q);
    list.sort((a, b) => {
        if (b.v !== a.v) return b.v - a.v;
        if (board === 'winrate' && b.d.matches !== a.d.matches) return b.d.matches - a.d.matches;
        if (board === 'cr' && b.d.rated !== a.d.rated) return b.d.rated - a.d.rated;
        if (board === 'zombie') {
            const x = sort === 'total' ? a.d.best : a.d.total;
            const y = sort === 'total' ? b.d.best : b.d.total;
            if (y !== x) return y - x;
        }
        return a.n.localeCompare(b.n);
    });
    return list;
}

function lbNote(board, sort) {
    if (board === 'global') return 'Ranked by total XP earned across every mode.';
    if (board === 'weekly') return 'XP earned this week. Resets every Monday at 00:00 UTC.';
    if (board === 'monthly') return 'XP earned this month. Resets on the 1st at 00:00 UTC.';
    if (board === 'kills') return 'Player and zombie eliminations combined.';
    if (board === 'winrate') return `PvP wins divided by finished matches. Minimum ${LB_MIN_WINRATE_MATCHES} matches to qualify.`;
    if (board === 'cr') return `Ranked queue PvP changes CR; Casual and lobby matches are unrated. Seasons reset each UTC quarter. Minimum ${LB_MIN_CR_MATCHES} ranked matches to qualify for the leaderboard.`;
    return sort === 'total' ? 'Total waves survived across all Zombies matches.' : 'Highest wave reached in Zombies mode.';
}

function lbHint(board, sort, row) {
    if (!row) return 'Play a match to get on the board.';
    if (board === 'winrate') {
        const need = LB_MIN_WINRATE_MATCHES - row.d.matches;
        return need > 0 ? `Finish ${need} more PvP match${need === 1 ? '' : 'es'} to qualify.` : '';
    }
    if (board === 'cr') {
        const need = LB_MIN_CR_MATCHES - row.d.rated;
        return need > 0 ? `Play ${need} more ranked PvP match${need === 1 ? '' : 'es'} to qualify.` : '';
    }
    if (board === 'zombie') return 'Play a Zombies match to get on the board.';
    if (board === 'weekly') return 'Earn XP this week to get on the board.';
    if (board === 'monthly') return 'Earn XP this month to get on the board.';
    return 'Play a match to get on the board.';
}

function lbView(row, rank) {
    const u = users[row.n];
    return {
        pos: rank,
        username: row.n,
        avatar: u.avatar || 0,
        prog: { level: levelInfo(u.prog.xp).level, title: u.prog.title, frame: u.prog.frame, color: u.prog.color },
        v: row.v,
        d: row.d,
        rank: lbRankForUser(row.n)
    };
}

function lbQuery(board, sort, me) {
    const now = Date.now();
    const times = lbRoll(now);
    const season = lbRollSeason(now);
    const key = board + ':' + sort;
    let hit = lbCache.get(key);
    if (!hit || now - hit.at > LB_CACHE_MS) {
        const rows = lbRows(board, sort, now);
        hit = { at: now, rows, all: lbSorted(rows, board, sort) };
        lbCache.set(key, hit);
    }
    const entries = hit.all.slice(0, LB_LIMIT).map((row, i) => lbView(row, i + 1));
    const idx = hit.all.findIndex(r => r.n === me);
    let mine = null;
    if (hasUser(me)) {
        if (idx >= 0) {
            mine = { rank: idx + 1, entry: lbView(hit.all[idx], idx + 1), hint: '' };
        } else {
            const own = hit.rows.find(r => r.n === me) || null;
            mine = { rank: null, entry: own ? lbView(own, 0) : null, hint: lbHint(board, sort, own) };
        }
    }
    const reset = board === 'weekly' ? times.week.resetsAt : (board === 'monthly' ? times.month.resetsAt : 0);
    return { ok: true, board, sort, note: lbNote(board, sort), total: hit.all.length, limit: LB_LIMIT, resetsAt: reset, season, entries, me: mine, now };
}

const STAFF = {
    'RNT': 'owner',
    'Firelighter': 'admin',
    'beanson': 'mod',
    'Cryozync': 'mod'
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

const bansFile = path.join(DATA_DIR, 'bans.json');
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

function entrantById(t, id) {
    return t.entrants.find(e => e.id === id) || null;
}

function melbourneParts(timestamp) {
    const parts = new Intl.DateTimeFormat('en-AU', {
        timeZone: 'Australia/Melbourne',
        year: 'numeric',
        month: '2-digit',
        day: '2-digit',
        hour: '2-digit',
        minute: '2-digit',
        second: '2-digit',
        hourCycle: 'h23'
    }).formatToParts(new Date(timestamp));

    return Object.fromEntries(
        parts.filter(p => p.type !== 'literal').map(p => [p.type, Number(p.value)])
    );
}

function melbourneLocalToUtc(year, month, day, hour, minute = 0) {
    const target = Date.UTC(year, month - 1, day, hour, minute);
    let guess = target;

    for (let i = 0; i < 5; i++) {
        const p = melbourneParts(guess);
        const represented = Date.UTC(
            p.year, p.month - 1, p.day,
            p.hour, p.minute, p.second
        );
        guess += target - represented;
    }

    return guess;
}

function nextWeeklyShowdownTime(after) {
    const local = melbourneParts(after);

    for (let offset = 0; offset < 8; offset++) {
        const date = new Date(Date.UTC(
            local.year,
            local.month - 1,
            local.day + offset
        ));

        if (date.getUTCDay() !== 0) continue;

        const candidate = melbourneLocalToUtc(
            date.getUTCFullYear(),
            date.getUTCMonth() + 1,
            date.getUTCDate(),
            17,
            45
        );

        if (candidate > after) return candidate;
    }

    throw new Error('Unable to calculate next Weekly Showdown time');
}

function nextDailyCupTime(after) {
    const local = melbourneParts(after);

    for (let offset = 0; offset < 4; offset++) {
        const date = new Date(Date.UTC(
            local.year,
            local.month - 1,
            local.day + offset
        ));

        const candidate = melbourneLocalToUtc(
            date.getUTCFullYear(),
            date.getUTCMonth() + 1,
            date.getUTCDate(),
            13
        );

        if (candidate > after) return candidate;
    }

    throw new Error('Unable to calculate next Daily Cup time');
}

function nextTourneyTime(kind, after) {
    if (kind === 'daily') {
        return nextDailyCupTime(after);
    }

    if (kind === 'weekly') {
        return nextWeeklyShowdownTime(after);
    }

    const d = new Date(after);
    let t = Date.UTC(
        d.getUTCFullYear(),
        d.getUTCMonth(),
        d.getUTCDate(),
        TOURNEY_START_HOUR_UTC,
        0,
        0
    );

    for (let i = 0; i < 9; i++, t += T_DAY) {
        if (t <= after) continue;
        return t;
    }

    return t;
}

function ensureScheduled(now) {
    let changed = false;
    for (const kind of ['daily', 'weekly']) {
        const ofKind = tournaments.filter(t => t.kind === kind);
        const pending = ofKind.find(
            t => t.status === 'upcoming' || t.status === 'open'
        );

        if (pending) {
            if (pending.startsAt > now) {
                const desired = nextTourneyTime(kind, now);

                if (pending.startsAt !== desired) {
                    pending.startsAt = desired;
                    pending.registrationOpensAt = desired - TOURNEY_TEMPLATES[kind].registrationMs;
                    pending.status = now >= pending.registrationOpensAt ? 'open' : 'upcoming';
                    changed = true;
                }
            }
            continue;
        }

        const last = ofKind.reduce((max, t) => Math.max(max, t.startsAt), 0);

        tournaments.push(
            makeTournament(
                TOURNEY_TEMPLATES[kind],
                nextTourneyTime(kind, Math.max(now, last))
            )
        );

        changed = true;
    }
    for (const event of TOURNEY_SEASONAL) {
        const seasonId = event.name + ':' + event.startsAt;
        if (event.startsAt <= now || tournaments.some(t => t.seasonId === seasonId)) continue;
        const t = makeTournament(event, event.startsAt);
        t.seasonId = seasonId;
        tournaments.push(t);
        changed = true;
    }
    if (changed) saveTournaments();
}

function startTourney(t, now) {
    const bracket = t.entrants.length >= 2 ? buildBracket(t.entrants) : null;
    if (!bracket) {
        t.status = 'finished';
        t.cancelled = true;
        t.finishedAt = now;
        for (const e of t.entrants) {
            for (const name of e.members) notify(name, t.name + ' was cancelled: not enough entrants', 'gold');
        }
        return;
    }
    t.bracket = bracket;
    t.status = 'ongoing';
    t.startedAt = now;
    for (const e of t.entrants) {
        for (const name of e.members) notify(name, t.name + ' has started! Stay online for your match', 'gold');
    }
}

function finishTourney(t, now) {
    t.status = 'finished';
    t.finishedAt = now;
    const champion = entrantById(t, t.bracket.championId);
    if (champion) {
        for (const name of champion.members) notify(name, 'You won ' + t.name + '!', 'good');
    }
    saveTournaments();
}

function finishTourneyMatch(t, match, winnerId) {
    const res = reportTourneyResult(t, match.id, winnerId);
    if (res.ok && res.championId) finishTourney(t, Date.now());
    return res;
}

function tourneyPresent(name) {
    return socketByUser.has(name) && !userRoom.has(name);
}

function pickNoShowWinner(ea, eb) {
    const ca = ea.members.filter(tourneyPresent).length;
    const cb = eb.members.filter(tourneyPresent).length;
    if (ca !== cb) return ca > cb ? ea : eb;
    return ea.registeredAt <= eb.registeredAt ? ea : eb;
}

function launchTourneyMatch(t, match, ea, eb) {
    const members = [];
    for (const [entrant, team] of [[ea, 0], [eb, 1]]) {
        for (const name of entrant.members) {
            members.push({ username: name, socketId: socketByUser.get(name), team });
        }
    }
    for (const m of members) {
        removeFromQueues(m.socketId);
        leaveLobby(m.username);
    }
    const mode = catalog.modes[TOURNEY_MODES[t.mode].matchMode];
    const room = createRoom(mode, pickMap(mode), members, 'lobby', { ranked: false });
    room.tourney = { id: t.id, matchId: match.id };
    match.status = 'live';
    match.room = room.code;
}

function tourneyRoomEnded(room, winnerTeam, reason) {
    try {
        const t = findTournament(room.tourney.id);
        if (!t || !t.bracket) return;
        const match = t.bracket.rounds.flat().find(m => m.id === room.tourney.matchId);
        if (!match || match.status !== 'live' || match.room !== room.code) return;
        if (winnerTeam === 0 || winnerTeam === 1) {
            finishTourneyMatch(t, match, winnerTeam === 0 ? match.a : match.b);
            return;
        }
        match.replays = (match.replays || 0) + 1;
        if (match.replays > TOURNEY_MAX_REPLAYS) {
            finishTourneyMatch(t, match, crypto.randomInt(2) === 0 ? match.a : match.b);
            return;
        }
        match.status = 'ready';
        match.room = null;
        match.readyAt = 0;
        for (const e of [entrantById(t, match.a), entrantById(t, match.b)]) {
            if (e) for (const name of e.members) notify(name, 'Draw! Rematch coming up', 'gold');
        }
        saveTournaments();
    } catch (err) {
        console.log('TOURNEY MATCH ERROR:', err);
    }
}

function tourneyTick(now) {
    ensureScheduled(now);
    refreshTourneys(now);
    let changed = false;
    for (const t of tournaments) {
        if (t.status !== 'ongoing' || !t.bracket) continue;
        for (const match of t.bracket.rounds.flat()) {
            if (match.status === 'live' && !rooms[match.room]) {
                match.status = 'ready';
                match.room = null;
                match.readyAt = 0;
                changed = true;
            }
            if (match.status !== 'ready') continue;
            const ea = entrantById(t, match.a);
            const eb = entrantById(t, match.b);
            if (!ea || !eb) continue;
            if (!match.readyAt) {
                match.readyAt = now;
                changed = true;
                for (const name of ea.members.concat(eb.members)) {
                    notify(name, t.name + ': your match is ready. Be online within 3 minutes!', 'gold');
                }
                continue;
            }
            const aHere = ea.members.every(tourneyPresent);
            const bHere = eb.members.every(tourneyPresent);
            if (aHere && bHere) {
                try {
                    launchTourneyMatch(t, match, ea, eb);
                } catch (err) {
                    console.log('TOURNEY LAUNCH ERROR:', err);
                }
                changed = true;
            } else if (now - match.readyAt >= TOURNEY_MATCH_GRACE_MS) {
                finishTourneyMatch(t, match, pickNoShowWinner(ea, eb).id);
                changed = true;
            }
        }
    }
    if (changed) saveTournaments();
}

const tourneyTimer = setInterval(() => {
    try {
        tourneyTick(Date.now());
    } catch (err) {
        console.log('TOURNEY TICK ERROR:', err);
    }
}, 5000);
tourneyTimer.unref();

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

const newsFile = path.join(DATA_DIR, 'news.json');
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

const tourneyFile = path.join(DATA_DIR, 'tournaments.json');


const TOURNEY_MODES = {
    solo: { teamSize: 1, matchMode: '1v1', label: 'Solo' },
    duo: { teamSize: 2, matchMode: '2v2', label: 'Duos' },
    trio: { teamSize: 3, matchMode: '3v3', label: 'Trios' }
};

const TOURNEY_TEMPLATES = {
    daily: {
        kind: 'daily', name: 'Daily Cup', mode: 'solo',
        everyMs: T_DAY, registrationMs: 2 * T_HOUR, maxEntrants: 32,
        rewards: {
            first: { credits: 500 },
            second: { credits: 300 },
            semifinalist: { credits: 150 },
            participation: { credits: 50 }
        }
    },
    weekly: {
        kind: 'weekly', name: 'Weekly Showdown', mode: 'duo',
        everyMs: 7 * T_DAY, registrationMs: 24 * T_HOUR, maxEntrants: 32,
        rewards: {
            first: { credits: 2000, skin: 'tn_weekly', title: 'tn_weekly_champ', badge: 'tn_weekly_gold' },
            second: { credits: 1200, badge: 'tn_weekly_silver' },
            semifinalist: { credits: 600 },
            participation: { credits: 100 }
        }
    }
};

const TOURNEY_SEASONAL = [
    {
        kind: 'seasonal', name: 'Winter Overdrive Invitational', mode: 'trio',
        startsAt: Date.UTC(2026, 11, 20, 18, 0, 0), registrationMs: 3 * T_DAY, maxEntrants: 64,
        rewards: {
            first: { credits: 10000, skin: 'tn_winter', title: 'tn_winter_champ', badge: 'tn_winter_gold' },
            second: { credits: 6000, badge: 'tn_winter_silver' },
            semifinalist: { credits: 3000, badge: 'tn_winter_bronze' },
            participation: { credits: 300, badge: 'tn_winter_player' }
        }
    }
];

let tournaments = [];

try {
    if (fs.existsSync(tourneyFile)) {
        const parsed = JSON.parse(fs.readFileSync(tourneyFile, 'utf8'));
        if (Array.isArray(parsed)) tournaments = parsed;
    }
} catch (err) {
    console.log('TOURNAMENTS ERROR:', err);
}

function saveTournaments() {
    try {
        DB.writeAtomicSync(tourneyFile, JSON.stringify(tournaments, null, 2));
    } catch (err) {
        console.log('Error saving tournaments:', err);
    }
}

function makeTournament(template, startsAt) {
    const mode = TOURNEY_MODES[template.mode];
    return {
        id: 't' + startsAt.toString(36) + crypto.randomBytes(2).toString('hex'),
        kind: template.kind,
        name: template.name,
        mode: template.mode,
        teamSize: mode.teamSize,
        status: 'upcoming',
        startsAt: startsAt,
        registrationOpensAt: startsAt - template.registrationMs,
        maxEntrants: template.maxEntrants,
        rewards: template.rewards,
        entrants: [],
        bracket: null,
        results: []
    };
}

function refreshTourneys(now) {
    let changed = false;
    for (const t of tournaments) {
        if (t.status === 'upcoming' && now >= t.registrationOpensAt && now < t.startsAt) {
            t.status = 'open';
            changed = true;
        }
        if ((t.status === 'upcoming' || t.status === 'open') && now >= t.startsAt) {
            startTourney(t, now);
            changed = true;
        }
    }
    if (changed) saveTournaments();
}

function findTournament(id) {
    return tournaments.find(t => t.id === id) || null;
}

function entrantOf(t, username) {
    return t.entrants.find(e => e.members.includes(username)) || null;
}

function tourneyView(t, me) {
    const mine = me ? entrantOf(t, me) : null;
    return {
        id: t.id,
        kind: t.kind,
        name: t.name,
        mode: t.mode,
        teamSize: t.teamSize,
        status: t.status,
        startsAt: t.startsAt,
        registrationOpensAt: t.registrationOpensAt,
        maxEntrants: t.maxEntrants,
        rewards: t.rewards,
        entrantCount: t.entrants.length,
        registered: !!mine,
        myTeam: mine ? mine.members : null
    };
}

function registerForTourney(t, user, teammates) {
    refreshTourneys(Date.now());
    if (t.status !== 'open') return { ok: false, error: 'Registration is not open' };
    if (t.entrants.length >= t.maxEntrants) return { ok: false, error: 'Tournament is full' };

    const names = [user.username];
    for (const raw of teammates) {
        const mate = typeof raw === 'string' ? findUser(raw) : null;
        if (!mate) return { ok: false, error: 'Player not found' };
        names.push(mate.username);
    }
    if (names.length !== t.teamSize || new Set(names).size !== names.length) {
        return { ok: false, error: 'You need exactly ' + t.teamSize + ' different player' + (t.teamSize === 1 ? '' : 's') };
    }
    for (const name of names) {
        if (entrantOf(t, name)) return { ok: false, error: name + ' is already registered' };
    }
    for (const name of names.slice(1)) {
        if (!user.friends.includes(name)) return { ok: false, error: 'You can only team up with friends' };
    }

    const entrant = {
        id: crypto.randomBytes(3).toString('hex'),
        name: t.teamSize === 1 ? user.username : user.username + "'s team",
        captain: user.username,
        members: names,
        registeredAt: Date.now()
    };
    t.entrants.push(entrant);
    saveTournaments();
    for (const name of names.slice(1)) {
        notify(name, user.username + ' entered you in ' + t.name, 'gold');
    }
    return { ok: true };
}

function leaveTourney(t, username) {
    refreshTourneys(Date.now());
    if (t.status !== 'open' && t.status !== 'upcoming') return { ok: false, error: 'Too late to withdraw' };
    const entrant = entrantOf(t, username);
    if (!entrant) return { ok: false, error: 'You are not registered' };
    t.entrants = t.entrants.filter(e => e !== entrant);
    saveTournaments();
    for (const name of entrant.members) {
        if (name !== username) notify(name, username + ' withdrew your team from ' + t.name, 'gold');
    }
    return { ok: true };
}

function seedOrder(size) {
    let order = [1];
    while (order.length < size) {
        const total = order.length * 2 + 1;
        const next = [];
        for (const s of order) next.push(s, total - s);
        order = next;
    }
    return order;
}

function advanceWinner(bracket, match, winnerId) {
    match.winner = winnerId;
    match.loser = winnerId === match.a ? match.b : match.a;
    match.status = 'done';
    const nextRound = bracket.rounds[match.round + 1];
    if (!nextRound) {
        bracket.championId = winnerId;
        return;
    }
    const target = nextRound[Math.floor(match.index / 2)];
    if (match.index % 2 === 0) target.a = winnerId;
    else target.b = winnerId;
    if (target.a && target.b) target.status = 'ready';
}

function buildBracket(entrants) {
    if (entrants.length < 2) return null;
    const ids = entrants.map(e => e.id);
    for (let i = ids.length - 1; i > 0; i--) {
        const j = crypto.randomInt(i + 1);
        [ids[i], ids[j]] = [ids[j], ids[i]];
    }
    let size = 2;
    while (size < ids.length) size *= 2;
    const order = seedOrder(size);
    const rounds = [];
    for (let r = 0, count = size / 2; count >= 1; r++, count /= 2) {
        const row = [];
        for (let i = 0; i < count; i++) {
            row.push({ id: r + '-' + i, round: r, index: i, a: null, b: null, winner: null, loser: null, status: 'waiting', bye: false, room: null });
        }
        rounds.push(row);
    }
    const bracket = { size, rounds, championId: null };
    rounds[0].forEach((m, i) => {
        const sa = order[i * 2];
        const sb = order[i * 2 + 1];
        m.a = sa <= ids.length ? ids[sa - 1] : null;
        m.b = sb <= ids.length ? ids[sb - 1] : null;
    });
    for (const m of rounds[0]) {
        if (m.a && m.b) {
            m.status = 'ready';
        } else {
            m.bye = true;
            advanceWinner(bracket, m, m.a || m.b);
        }
    }
    return bracket;
}

function reportTourneyResult(t, matchId, winnerId) {
    if (!t.bracket) return { ok: false, error: 'No bracket yet' };
    const match = t.bracket.rounds.flat().find(m => m.id === matchId);
    if (!match) return { ok: false, error: 'Match not found' };
    if (match.status !== 'ready' && match.status !== 'live') return { ok: false, error: 'Match is not playable' };
    if (winnerId !== match.a && winnerId !== match.b) return { ok: false, error: 'Winner is not in this match' };
    advanceWinner(t.bracket, match, winnerId);
    saveTournaments();
    return { ok: true, championId: t.bracket.championId };
}

function bracketView(t) {
    if (!t.bracket) return null;
    const nameOf = (id) => {
        const e = t.entrants.find(x => x.id === id);
        return e ? e.name : null;
    };
    return {
        size: t.bracket.size,
        championId: t.bracket.championId,
        championName: nameOf(t.bracket.championId),
        rounds: t.bracket.rounds.map(row => row.map(m => ({
            id: m.id, a: m.a, b: m.b, aName: nameOf(m.a), bName: nameOf(m.b),
            winner: m.winner, status: m.status, bye: m.bye
        })))
    };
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

ADMIN_CMDS.givexp = {
    level: 'owner',
    run(by, target, arg) {
        const user = findUser(target || by);
        if (!user) return { ok: false, error: 'Player not found' };
        const n = Math.floor(Number(arg));
        if (!(n >= 1 && n <= 1000000)) return { ok: false, error: 'Amount must be 1 to 1000000' };
        const before = unlockedIds(user);
        const g = grantXp(user, n);
        awardBadges(user);
        saveUsers();
        sendProfile(user.username);
        const sid = socketByUser.get(user.username);
        if (sid && g.levelUps.length) io.to(sid).emit('levelup', { fromLevel: g.before.level, level: g.after.level, levelUps: g.levelUps, unlocks: describeUnlocks(user, before), badges: [] });
        logAdmin(by, 'givexp', user.username, String(n));
        return { ok: true, msg: 'Gave ' + n + ' XP to ' + user.username };
    }
};

ADMIN_CMDS.removecredits = {
    level: 'owner',
    run(by, target, arg) {
        const user = findUser(target || by);
        if (!user) return { ok: false, error: 'Player not found' };
        const n = Math.floor(Number(arg));
        if (!(n >= 1 && n <= 100000000)) return { ok: false, error: 'Amount must be 1 to 100000000' };
        const taken = Math.min(n, Math.max(0, user.credits));
        user.credits = Math.max(0, user.credits - n);
        saveUsers();
        sendProfile(user.username);
        notify(user.username, taken + ' credits were removed', 'red');
        logAdmin(by, 'removecredits', user.username, String(taken));
        return { ok: true, msg: 'Removed ' + taken + ' credits from ' + user.username };
    }
};

ADMIN_CMDS.removexp = {
    level: 'owner',
    run(by, target, arg) {
        const user = findUser(target || by);
        if (!user) return { ok: false, error: 'Player not found' };
        const n = Math.floor(Number(arg));
        if (!(n >= 1 && n <= 100000000)) return { ok: false, error: 'Amount must be 1 to 100000000' };
        const taken = Math.min(n, Math.max(0, user.prog.xp));
        user.prog.xp = Math.max(0, user.prog.xp - n);
        fixEquipped(user);
        saveUsers();
        sendProfile(user.username);
        notify(user.username, taken + ' XP was removed', 'red');
        logAdmin(by, 'removexp', user.username, String(taken));
        return { ok: true, msg: 'Removed ' + taken + ' XP from ' + user.username };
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
    const exact = files.find(f => f.toLowerCase() === 'index.html');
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
    if (fixEquipped(u)) saveUsers();
    return {
        username: u.username,
        avatar: u.avatar || 0,
        credits: u.credits || 0,
        equipped: u.equipped || 'pistol',
        owned: (u.owned || ['pistol']).slice(),
        stats: Object.assign(defaultStats(), u.stats || {}),
        level: levelInfo(u.prog.xp).level,
        prog: progView(u)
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
    A.unindexToken(user.tokenHash);
    user.tokenHash = hashToken(token);
    A.indexToken(user);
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
    if (isSolo(mode)) return mode.queueSize;
    return mode.teamSize * (mode.category === 'zombie' ? 1 : 2);
}

function capacityFor(mode) {
    if (isSolo(mode)) return mode.maxPlayers;
    return neededFor(mode);
}

function pickMap(mode) {
    const candidates = Object.keys(catalog.maps).filter(id => catalog.maps[id].category === mode.category);
    if (mode.category === 'zombie') return candidates[Math.floor(Math.random() * candidates.length)];
    const preferred = mode.map || ('map' + mode.id);
    if (hasOwn(catalog.maps, preferred)) return preferred;
    return candidates.reduce((best, id) => {
        const area = catalog.maps[id].w * catalog.maps[id].h;
        return area > catalog.maps[best].w * catalog.maps[best].h ? id : best;
    }, candidates[0]);
}

function removeFromQueues(socketId) {
    for (const queueId of Object.keys(matchQueues)) {
        const before = matchQueues[queueId].length;
        matchQueues[queueId] = matchQueues[queueId].filter(id => id !== socketId);
        if (matchQueues[queueId].length !== before) {
            broadcastQueue(queueId);
            if (players[socketId]) activityChanged(players[socketId].username);
        }
    }
    queuedAt.delete(socketId);
}

const queuedAt = new Map();

function queueParts(queueId) {
    const ranked = queueId.startsWith('ranked:');
    const modeId = ranked ? queueId.slice('ranked:'.length) : queueId;
    return { queueId, modeId, ranked };
}

function broadcastQueue(queueId) {
    const queue = matchQueues[queueId] || [];
    const { modeId, ranked } = queueParts(queueId);
    if (!hasOwn(catalog.modes, modeId)) return;
    const needed = neededFor(catalog.modes[modeId]);
    for (const id of queue) io.to(id).emit('queue:state', { mode: modeId, ranked, found: queue.length, needed });
}

function rankedWindow(oldestId, now) {
    const wait = Math.max(0, now - (queuedAt.get(oldestId) || now));
    return Math.min(RANKED_CR_WINDOW_MAX,
        RANKED_CR_WINDOW_START + Math.floor(wait / RANKED_CR_WINDOW_WAIT_MS) * RANKED_CR_WINDOW_STEP);
}

function pickRankedGroup(queue, needed, now) {
    for (const anchor of queue) {
        const anchorRating = lbRating(players[anchor].username);
        const window = rankedWindow(anchor, now);
        const candidates = queue
            .filter(id => id !== anchor && Math.abs(lbRating(players[id].username) - anchorRating) <= window)
            .sort((a, b) => Math.abs(lbRating(players[a].username) - anchorRating) - Math.abs(lbRating(players[b].username) - anchorRating)
                || (queuedAt.get(a) || now) - (queuedAt.get(b) || now));
        if (candidates.length + 1 >= needed) return [anchor].concat(candidates.slice(0, needed - 1));
    }
    return null;
}

function tryMatch(queueId) {
    const { modeId, ranked } = queueParts(queueId);
    const mode = catalog.modes[modeId];
    if (!mode) return;
    const needed = neededFor(mode);
    const seen = new Set();
    let queue = (matchQueues[queueId] || []).filter(id => {
        const p = players[id];
        if (!p || userRoom.has(p.username) || seen.has(p.username) || !io.sockets.sockets.has(id)) {
            queuedAt.delete(id);
            return false;
        }
        seen.add(p.username);
        return true;
    });
    while (queue.length >= needed) {
        let picked;
        if (!ranked) {
            picked = queue.slice(0, needed);
        } else {
            picked = pickRankedGroup(queue, needed, Date.now());
            if (!picked) break;
        }
        const pickedSet = new Set(picked);
        queue = queue.filter(id => !pickedSet.has(id));
        matchQueues[queueId] = queue;
        let members;
        if (mode.category === 'zombie') {
            members = picked.map(id => ({ username: players[id].username, socketId: id, team: 0 }));
        } else if (ranked) {
            const rated = picked.map(id => ({ id, username: players[id].username, rating: lbRating(players[id].username) }))
                .sort((a, b) => b.rating - a.rating);
            const teams = [[], []];
            const totals = [0, 0];
            const half = needed / 2;
            for (const entry of rated) {
                let team = totals[0] <= totals[1] ? 0 : 1;
                if (teams[team].length >= half) team = 1 - team;
                teams[team].push(entry);
                totals[team] += entry.rating;
            }
            members = teams.flatMap((team, teamId) => team.map(entry => ({ username: entry.username, socketId: entry.id, team: teamId })));
        } else {
            members = picked.map((id, i) => ({ username: players[id].username, socketId: id, team: i % 2 }));
        }
        for (const id of picked) {
            queuedAt.delete(id);
            removeFromQueues(id);
        }
        createRoom(mode, pickMap(mode), members, 'queue', { ranked });
    }
    matchQueues[queueId] = queue;
    broadcastQueue(queueId);
}

const queueMatchTimer = setInterval(() => {
    for (const queueId of Object.keys(matchQueues)) tryMatch(queueId);
}, 2000);
queueMatchTimer.unref();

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
    if (p.dc > 0) p.dc--;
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
    if (inp.d && !(p.dc > 0)) {
        let dx = inp.mx;
        let dy = inp.my;
        if (dx === 0 && dy === 0) { dx = Math.cos(inp.a); dy = Math.sin(inp.a); }
        const len = Math.hypot(dx, dy);
        p.vx = dx / len * DASH.speed;
        p.vy = dy / len * DASH.speed;
        p.dc = ticksOf(DASH.cooldown);
        out.dashed = true;
    }
    const w0 = weapons[p.w];
    const slow = inp.sl && w0 && w0.type === 'bow' ? BOW_SLOW : 1;
    p.vx = (p.vx + ax * PHYS.accel * p.sm * slow) * PHYS.friction;
    p.vy = (p.vy + ay * PHYS.accel * p.sm * slow) * PHYS.friction;
    p.x += p.vx;
    collideAxis(p, map, 'x');
    p.y += p.vy;
    collideAxis(p, map, 'y');
    p.a = inp.a;

    if (inp.sw && inp.sw !== p.w && weapons[inp.sw] && p.lo.includes(inp.sw)) {
        p.w = inp.sw;
        p.rl = 0;
        p.cd = Math.max(p.cd, 10);
        p.chT = 0;
    }
    const w = weapons[p.w];
    if (!w) return out;
    if ((w.type || 'gun') !== 'gun') {
        p.rl = 0;
        return out;
    }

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

function ffaSpawn(room, team) {
    const map = catalog.maps[room.mapId];
    const r = PHYS.radius;
    const foes = [...room.players.values()].filter(o => !o.left && o.st === 'alive' && o.team !== team);
    let best = null;
    let bestDist = -1;
    for (let i = 0; i < 24; i++) {
        const raw = pushOutOfWalls(r * 3 + Math.random() * (map.w - r * 6), r * 3 + Math.random() * (map.h - r * 6), r + 2, map.walls);
        const x = clamp(raw[0], r, map.w - r);
        const y = clamp(raw[1], r, map.h - r);
        let nearest = Infinity;
        for (const o of foes) nearest = Math.min(nearest, Math.hypot(o.x - x, o.y - y));
        if (nearest > bestDist) {
            bestDist = nearest;
            best = [x, y];
        }
    }
    return best;
}

function spawnPoint(room, team, slot, jitter) {
    if (isSolo(catalog.modes[room.mode])) return ffaSpawn(room, team);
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
    const weaponId = room.category !== 'zombie' && hasOwn(catalog.weapons, user.equipped) && canUseWeapon(user.username, user.equipped) ? user.equipped : 'pistol';
    const p = {
        id: user.username,
        username: user.username,
        avatar: user.avatar,
        sk: skinOf(user),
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
        thrown: {},
        chT: 0,
        cd: 0,
        dc: 0,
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
        cr0: lbRating(user.username),
        kills: 0,
        deaths: 0,
        streak: 0,
        shots: 0,
        hits: 0,
        score: 0,
        cash: 0,
        up: { health: 0, speed: 0 },
        ready: false,
        invUntil: 0,
        respawnAt: 0,
        killedBy: null,
        bleed: 0,
        rv: 0,
        rvUntil: 0,
        o: 0,
        hillAcc: 0
    };
    p.ammo[weaponId] = catalog.weapons[weaponId].maxAmmo;
    const point = spawnPoint(room, team, slot, false);
    p.x = point[0];
    p.y = point[1];
    return p;
}

function createRoom(mode, mapId, members, source, options = {}) {
    const ranked = source === 'queue' && options.ranked === true && mode.rule === 'tdm' && mode.rounds === true;
    const season = ranked ? lbRollSeason(Date.now()) : null;
    let code = generateCode(8);
    while (rooms[code]) code = generateCode(8);
    const now = Date.now();
    const room = {
        code,
        mode: mode.id,
        category: mode.category,
        source: source === 'queue' ? 'queue' : 'lobby',
        ranked,
        seasonKey: season ? season.key : null,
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
    if (mode.rounds) {
        room.startsAt = now + VS_INTRO_MS + ROUND_LOADOUT_MS;
        room.rd = { n: 1, ph: 'loadout', until: room.startsAt, win: -1, target: mode.scoreLimit };
    }
    const ffa = isSolo(mode);
    const counts = [0, 0];
    let index = 0;
    for (const m of members) {
        const user = users[m.username];
        const team = mode.category === 'zombie' ? 0 : (ffa ? index : (m.team === 1 ? 1 : 0));
        const slot = ffa ? 0 : counts[team]++;
        index++;
        const p = makePlayer(room, user, m.socketId, team, slot, now);
        room.players.set(m.username, p);
        userRoom.set(m.username, code);
        activityChanged(m.username);
    }
    if (ffa) room.scores = members.map(() => 0);
    const kit = hasOwn(modeRules, mode.rule) ? modeRules[mode.rule] : null;
    if (kit && kit.init) kit.init(room, mode);
    if (kit && kit.initPlayer) {
        for (const p of room.players.values()) kit.initPlayer(room, p);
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
        ranked: room.ranked === true,
        season: room.ranked ? room.seasonKey : null,
        mapId: room.mapId,
        you: p.id,
        team: p.team,
        resumed,
        startsAt: room.startsAt,
        players: [...room.players.values()].map(o => ({ id: o.id, name: o.username, team: o.team, avatar: o.avatar, sk: o.sk || '' }))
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
        bc: p.chT > 0 && catalog.weapons[p.w] && weaponType(catalog.weapons[p.w]) === 'bow'
            ? round2(Math.min(1, p.chT / ticksOf(mv(catalog.weapons[p.w], 'chargeTime')))) : 0,
        gh: !!p.ghost,
        o: p.o | 0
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
        dc: p.dc,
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
        kb: p.killedBy,
        o: p.o | 0
    };
}

function roundView(room, now) {
    const rd = room.rd;
    const countdown = room.phase === 'countdown';
    const ph = countdown ? 'loadout' : rd.ph;
    const until = countdown ? room.startsAt : rd.until;
    const out = [];
    if (ph === 'live' || ph === 'over') {
        for (const p of room.players.values()) {
            if (!p.left && p.st !== 'alive') out.push(p.id);
        }
    }
    return { n: rd.n, ph, t: round1(Math.max(0, (until - now) / 1000)), w: room.scores.slice(0, 2), win: rd.win, out };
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
    if (room.rd) base.rv = roundView(room, now);
    const kit = hasOwn(modeRules, mode.rule) ? modeRules[mode.rule] : null;
    if (kit && kit.view) base.obj = kit.view(room, now);
    if (room.events.length > 300) room.events.length = 300;
    const events = room.events;
    room.events = [];
    for (const p of room.players.values()) {
        if (p.left || !p.connected || !p.socketId) continue;
        io.to(p.socketId).emit('snap', Object.assign({}, base, { me: meState(p, now), ev: events }));
    }
}

function launchProjectile(room, p, w, kind, seq, speed, lifeTicks, damage, pierce, power) {
    if (room.bullets.length >= MAX_BULLETS) return;
    p.shots = (p.shots || 0) + 1;
    room.bullets.push({
        key: p.id + '.' + seq + '.0',
        owner: p.id,
        team: p.team,
        x: p.x + Math.cos(p.a) * (kind === 'spear' ? 24 : 26),
        y: p.y + Math.sin(p.a) * (kind === 'spear' ? 24 : 26),
        vx: Math.cos(p.a) * speed * 60,
        vy: Math.sin(p.a) * speed * 60,
        damage,
        pierce,
        hit: new Set(),
        life: lifeTicks / 60,
        weapon: w.id
    });
    room.events.push({ e: 'proj', p: p.id, s: seq, x: round1(p.x), y: round1(p.y), a: p.a, w: w.id, k: kind, sp: speed, lf: lifeTicks, pw: round2(power) });
}

function meleeHit(room, p, reach, arc, half, damage, now) {
    const map = catalog.maps[room.mapId];
    const ca = Math.cos(p.a);
    const sa = Math.sin(p.a);
    const inReach = (x, y, r) => {
        const dx = x - p.x;
        const dy = y - p.y;
        if (arc === 0) {
            const along = dx * ca + dy * sa;
            const perp = Math.abs(-dx * sa + dy * ca);
            if (!(along > 0 && along < reach + r * 0.5 && perp < r + half)) return false;
        } else {
            const d = Math.hypot(dx, dy);
            if (d > reach + r) return false;
            let da = Math.atan2(dy, dx) - p.a;
            da = Math.atan2(Math.sin(da), Math.cos(da));
            if (Math.abs(da) > arc / 2 + Math.atan2(r, Math.max(d, 1))) return false;
        }
        for (const wall of map.walls) if (segmentRect(p.x, p.y, x, y, wall) !== null) return false;
        return true;
    };
    let landed = false;
    if (room.category === 'zombie') {
        for (const z of room.zombies.slice()) {
            if (z.dead || !inReach(z.x, z.y, z.radius)) continue;
            landed = true;
            room.events.push({ e: 'hit', k: 'z', x: round1(z.x), y: round1(z.y), d: damage, by: p.id });
            hurtZombie(room, z, damage, p.id, now);
        }
    } else {
        for (const o of [...room.players.values()]) {
            if (o === p || o.left || o.st !== 'alive' || o.team === p.team || o.invUntil > now || o.god) continue;
            if (!inReach(o.x, o.y, PHYS.radius)) continue;
            landed = true;
            room.events.push({ e: 'hit', k: 'p', x: round1(o.x), y: round1(o.y), d: damage, by: p.id });
            hurtPlayer(room, o, damage, p, p.w, now);
        }
    }
    if (landed) p.hits = (p.hits || 0) + 1;
}

function meleeAct(room, p, inp, now, heldId) {
    if (room.phase !== 'live' || (room.rd && room.rd.ph !== 'live') || p.st !== 'alive') {
        p.chT = 0;
        return;
    }
    const w = catalog.weapons[heldId || p.w];
    const wt = w ? weaponType(w) : 'gun';
    if (wt === 'gun') {
        p.chT = 0;
        return;
    }
    if (!p.thrown) p.thrown = {};
    if (wt === 'spear') {
        if (p.thrown[w.id]) return;
        if (inp.j && p.cd === 0) {
            p.cd = ticksOf(mv(w, 'jabCd'));
            p.shots = (p.shots || 0) + 1;
            room.events.push({ e: 'melee', p: p.id, k: 'jab', a: p.a, w: w.id });
            const dmg = w.jabDamage !== undefined ? w.jabDamage : w.damage * mv(w, 'jabMul');
            meleeHit(room, p, mv(w, 'reach'), 0, mv(w, 'jabHalf'), dmg, now);
        } else if (inp.t) {
            p.thrown[w.id] = true;
            const dmg = w.throwDamage !== undefined ? w.throwDamage : w.damage * mv(w, 'throwMul');
            launchProjectile(room, p, w, 'spear', inp.seq, mv(w, 'throwSpeed'), mv(w, 'throwLife'), dmg, 1, 1);
        }
    } else if (wt === 'sword') {
        if (inp.s && p.cd === 0) {
            p.cd = ticksOf(mv(w, 'swingCd'));
            p.shots = (p.shots || 0) + 1;
            room.events.push({ e: 'melee', p: p.id, k: 'swing', a: p.a, w: w.id });
            meleeHit(room, p, mv(w, 'reach'), mv(w, 'arc'), 0, w.damage, now);
        }
    } else if (wt === 'bow') {
        const full = ticksOf(mv(w, 'chargeTime'));
        if (inp.sl && p.cd === 0) p.chT = Math.min(full, (p.chT || 0) + 1);
        else if (!inp.b) p.chT = 0;
        if (inp.b) {
            const c = clamp((p.chT || 0) / full, 0, 1);
            p.chT = 0;
            p.cd = ticksOf(mv(w, 'drawCd'));
            const power = mv(w, 'minPower') + (1 - mv(w, 'minPower')) * c;
            const speed = mv(w, 'minSpeed') + (mv(w, 'maxSpeed') - mv(w, 'minSpeed')) * c;
            const life = mv(w, 'minLife') + (mv(w, 'maxLife') - mv(w, 'minLife')) * c;
            launchProjectile(room, p, w, 'arrow', inp.seq, speed, life, w.damage * power, c > 0.95 ? 2 : 1, c);
        }
    }
}

function fireShot(room, p, shot, seq) {
    if (room.phase !== 'live') return;
    if (room.rd && room.rd.ph !== 'live') return;
    const w = catalog.weapons[shot.w];
    if (room.bullets.length + w.count > MAX_BULLETS) return;
    const angles = pelletAngles(w, shot.a, p.id, seq);
    p.shots = (p.shots || 0) + angles.length;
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
    if (room.rd && room.rd.ph !== 'live') return false;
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
        victim.respawnAt = room.rd || catalog.modes[room.mode].rule === 'laststand' ? 0 : now + RESPAWN_MS;
        victim.killedBy = attacker ? attacker.id : null;
        if (attacker) {
            attacker.kills++;
            attacker.streak++;
            attacker.bestStreak = Math.max(attacker.bestStreak || 0, attacker.streak);
            modeRules[catalog.modes[room.mode].rule].onKill(room, attacker, victim, now);
        }
        const deathKit = modeRules[catalog.modes[room.mode].rule];
        if (deathKit.onDeath) deathKit.onDeath(room, victim, attacker, now);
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
    p.dc = 0;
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
    p.thrown = {};
    p.chT = 0;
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

function countHit(room, b) {
    if (b.hit.size > 0) return;
    const owner = room.players.get(b.owner);
    if (owner) owner.hits = (owner.hits || 0) + 1;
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
                countHit(room, b);
                b.hit.add(h.zombie.id);
                b.pierce--;
                room.events.push({ e: 'hit', k: 'z', x: hx, y: hy, d: b.damage, by: b.owner, bk: b.key, rm: b.pierce <= 0 });
                hurtZombie(room, h.zombie, b.damage, b.owner, now);
            } else {
                if (h.player.st !== 'alive') continue;
                countHit(room, b);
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
    if (room.rd && (room.phase !== 'live' || room.rd.ph !== 'live')) {
        inp = { seq: inp.seq, mx: 0, my: 0, a: inp.a, f: 0, r: 0, u: 0, sw: '' };
    }
    const heldId = p.w;
    const res = simPlayer(p, inp, catalog.maps[room.mapId], catalog.weapons);
    p.ack = inp.seq;
    if (res.shot) fireShot(room, p, res.shot, inp.seq);
    AC.onInput(room, p, inp, res.shot, now);
    meleeAct(room, p, inp, now, inp.t ? heldId : p.w);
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
            s.winStreak = 0;
        } else {
            add(`Kills (${p.kills})`, p.kills * 5);
            if (outcome === 'win') {
                s.wins++;
                s.winStreak++;
                s.bestWinStreak = Math.max(s.bestWinStreak, s.winStreak);
                add('Victory bonus', 50);
            } else if (outcome === 'draw') {
                add('Draw bonus', 25);
            } else {
                s.losses++;
                s.winStreak = 0;
                add('Participation', 10);
            }
        }
    }
    try {
        if (outcome !== 'left') result.xp = awardProgress(u, p, room, outcome);
        recordMatch(u, room, p, outcome, result.xp ? result.xp.gained : 0);
    } catch (err) {
        recordError('progress', err);
    }
    try {
        const crChange = lbRecordMatch(u, room, p, outcome, result.xp ? result.xp.gained : 0);
        if (crChange) result.cr = crChange;
    } catch (err) {
        recordError('leaderboard', err);
    }
    const granted = E.matchPayout(u, result, Date.now() - room.startedAt, room.category === 'zombie', 'match:' + room.code);
    if (granted < result.credits) {
        result.lines = granted > 0 ? [{ label: 'Match rewards (limit reached)', amount: granted }] : [];
        result.credits = granted;
    }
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
    const endKit = !zombie && hasOwn(modeRules, catalog.modes[room.mode].rule) ? modeRules[catalog.modes[room.mode].rule] : null;
    if (endKit && endKit.finalize) endKit.finalize(room, winnerTeam);
    const summary = [...room.players.values()].map(p => ({
        id: p.id,
        name: p.username,
        team: p.team,
        k: p.kills,
        d: p.deaths,
        sc: p.score,
        o: p.o | 0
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
    if (room.tourney) tourneyRoomEnded(room, winnerTeam, reason);
    try {
        finalizeReports(room);
    } catch (err) {
        recordError('reports', err);
    }
    delete rooms[room.code];
}

function ffaLeader(room) {
    const list = [...room.players.values()].filter(p => !p.left);
    let best = null;
    let tie = false;
    for (const p of list) {
        if (!best) {
            best = p;
            continue;
        }
        const x = room.scores[p.team];
        const y = room.scores[best.team];
        if (x > y || (x === y && p.deaths < best.deaths)) {
            best = p;
            tie = false;
        } else if (x === y && p.deaths === best.deaths) {
            tie = true;
        }
    }
    return best && !tie ? best.team : null;
}

const modeRules = {
    tdm: {
        onKill(room, attacker, victim, now) {
            if (room.rd) return;
            room.scores[attacker.team]++;
        },
        checkScore(room, mode) {
            if (room.rd) return;
            for (let t = 0; t < 2; t++) {
                if (room.scores[t] >= mode.scoreLimit) return endRoom(room, t, 'score');
            }
        },
        checkForfeit(room) {
            const active = [0, 0];
            for (const p of room.players.values()) {
                if (!p.left) active[p.team]++;
            }
            if (active[0] === 0 && active[1] === 0) return endRoom(room, null, 'abandoned');
            if (active[0] === 0) return endRoom(room, 1, 'forfeit');
            if (active[1] === 0) return endRoom(room, 0, 'forfeit');
        },
        onTimeUp(room) {
            let winner = null;
            if (room.scores[0] > room.scores[1]) winner = 0;
            else if (room.scores[1] > room.scores[0]) winner = 1;
            else if (room.rd) {
                const kills = [0, 0];
                for (const p of room.players.values()) kills[p.team] += p.kills;
                if (kills[0] > kills[1]) winner = 0;
                else if (kills[1] > kills[0]) winner = 1;
            }
            return endRoom(room, winner, 'time');
        }
    },
    ffa: {
        onKill(room, attacker, victim, now) {
            if (attacker.team !== victim.team) room.scores[attacker.team]++;
        },
        checkScore(room, mode) {
            for (let t = 0; t < room.scores.length; t++) {
                if (room.scores[t] >= mode.scoreLimit) return endRoom(room, t, 'score');
            }
        },
        checkForfeit(room) {
            const remaining = [...room.players.values()].filter(p => !p.left);
            if (remaining.length === 0) return endRoom(room, null, 'abandoned');
            if (remaining.length === 1) return endRoom(room, remaining[0].team, 'forfeit');
        },
        onTimeUp(room) {
            return endRoom(room, ffaLeader(room), 'time');
        }
    }
};

function teamAnchor(map, team) {
    const list = map.spawns.length > 1 ? map.spawns[team % map.spawns.length] : null;
    let x;
    let y;
    if (list && list.length) {
        x = list.reduce((sum, q) => sum + q[0], 0) / list.length;
        y = list.reduce((sum, q) => sum + q[1], 0) / list.length;
    } else {
        x = map.w * (team === 0 ? 0.1 : 0.9);
        y = map.h / 2;
    }
    const spot = pushOutOfWalls(x, y, 50, map.walls);
    return [clamp(spot[0], 50, map.w - 50), clamp(spot[1], 50, map.h - 50)];
}

function objectivePlayers(room) {
    const out = [];
    for (const p of room.players.values()) {
        if (!p.left && p.connected && p.st === 'alive' && !p.ghost) out.push(p);
    }
    return out;
}

function ctfDrop(room, flag, x, y, byId, now) {
    const map = catalog.maps[room.mapId];
    const spot = pushOutOfWalls(x, y, 20, map.walls);
    flag.st = 'dropped';
    flag.by = null;
    flag.x = clamp(spot[0], 20, map.w - 20);
    flag.y = clamp(spot[1], 20, map.h - 20);
    flag.returnAt = now + FLAG_RETURN_MS;
    room.events.push({ e: 'flag', k: 'drop', t: flag.t, p: byId, x: round1(flag.x), y: round1(flag.y) });
}

function ctfHome(flag) {
    flag.st = 'home';
    flag.by = null;
    flag.x = flag.hx;
    flag.y = flag.hy;
    flag.returnAt = 0;
}

function ctfReturn(room, flag, byId) {
    ctfHome(flag);
    const ev = { e: 'flag', k: 'return', t: flag.t, x: round1(flag.hx), y: round1(flag.hy) };
    if (byId) ev.p = byId;
    room.events.push(ev);
}

function hillSpots(map, radius) {
    const fractions = [[0.5, 0.5], [0.5, 0.2], [0.5, 0.8], [0.28, 0.5], [0.72, 0.5], [0.34, 0.3], [0.66, 0.7], [0.34, 0.7], [0.66, 0.3]];
    const spots = [];
    for (const f of fractions) {
        const spot = pushOutOfWalls(map.w * f[0], map.h * f[1], radius * 0.5, map.walls);
        const x = clamp(spot[0], radius * 0.6, map.w - radius * 0.6);
        const y = clamp(spot[1], radius * 0.6, map.h - radius * 0.6);
        if (!spots.some(s => Math.hypot(s[0] - x, s[1] - y) < radius)) spots.push([round1(x), round1(y)]);
    }
    return spots;
}

function hillSettle(h) {
    h.cap = h.own;
    h.prog = h.own >= 0 ? 1 : 0;
}

function hillMove(room, now) {
    const h = room.obj;
    if (h.spots.length > 1) {
        let next = h.spot;
        while (next === h.spot) next = Math.floor(Math.random() * h.spots.length);
        h.spot = next;
        h.x = h.spots[next][0];
        h.y = h.spots[next][1];
    }
    h.own = -1;
    h.cap = -1;
    h.prog = 0;
    h.con = false;
    h.hold = [0, 0];
    h.nextMoveAt = now + HILL_MOVE_SECONDS * 1000;
    room.events.push({ e: 'hill', k: 'move', x: round1(h.x), y: round1(h.y) });
}

function giveLadderWeapon(p, id) {
    applyLoadout(p, [id]);
    p.cd = 10;
}

function lastStandZone(room, now) {
    const o = room.obj;
    const el = room.startedAt ? Math.max(0, (now - room.startedAt) / 1000) : 0;
    let r = o.r0;
    let t = 0;
    for (let i = 0; i < LAST_STAND_STAGES.length; i++) {
        const st = LAST_STAND_STAGES[i];
        const target = o.r0 * st.to;
        if (el < t + st.wait) return { r, nr: target, t: t + st.wait - el, stage: i, closing: false };
        t += st.wait;
        if (el < t + st.shrink) return { r: r + (target - r) * ((el - t) / st.shrink), nr: target, t: 0, stage: i, closing: true };
        t += st.shrink;
        r = target;
    }
    return { r, nr: 0, t: 0, stage: LAST_STAND_STAGES.length, closing: false };
}

function lastStandAlive(room, except) {
    let n = 0;
    for (const p of room.players.values()) {
        if (p !== except && !p.left && p.st === 'alive') n++;
    }
    return n;
}

modeRules.ctf = {
    init(room) {
        const map = catalog.maps[room.mapId];
        room.obj = {
            flags: [0, 1].map(t => {
                const anchor = teamAnchor(map, t);
                return { t, hx: anchor[0], hy: anchor[1], x: anchor[0], y: anchor[1], st: 'home', by: null, returnAt: 0 };
            })
        };
    },
    step(room, now) {
        const flags = room.obj.flags;
        const present = objectivePlayers(room);
        for (const flag of flags) {
            if (flag.st !== 'carried') continue;
            const carrier = room.players.get(flag.by);
            if (!carrier || carrier.left || !carrier.connected || carrier.st !== 'alive') {
                ctfDrop(room, flag, carrier ? carrier.x : flag.x, carrier ? carrier.y : flag.y, flag.by, now);
            } else {
                flag.x = carrier.x;
                flag.y = carrier.y;
            }
        }
        for (const flag of flags) {
            if (flag.st === 'carried') continue;
            if (flag.st === 'dropped' && now >= flag.returnAt) {
                ctfReturn(room, flag, null);
                continue;
            }
            const fx = flag.st === 'home' ? flag.hx : flag.x;
            const fy = flag.st === 'home' ? flag.hy : flag.y;
            for (const p of present) {
                if (Math.hypot(p.x - fx, p.y - fy) > FLAG_PICKUP_RADIUS) continue;
                if (p.team === flag.t) {
                    if (flag.st !== 'dropped') continue;
                    ctfReturn(room, flag, p.id);
                    p.score += 10;
                    break;
                }
                flag.st = 'carried';
                flag.by = p.id;
                flag.x = p.x;
                flag.y = p.y;
                flag.returnAt = 0;
                p.score += 5;
                room.events.push({ e: 'flag', k: 'take', t: flag.t, p: p.id, x: round1(fx), y: round1(fy) });
                break;
            }
        }
        for (const flag of flags) {
            if (flag.st !== 'carried') continue;
            const carrier = room.players.get(flag.by);
            if (!carrier) continue;
            const own = flags[carrier.team];
            if (!own || own.st !== 'home') continue;
            if (Math.hypot(carrier.x - own.hx, carrier.y - own.hy) > FLAG_CAPTURE_RADIUS) continue;
            room.scores[carrier.team]++;
            carrier.o++;
            carrier.score += 50;
            room.events.push({ e: 'flag', k: 'cap', t: flag.t, p: carrier.id, x: round1(own.hx), y: round1(own.hy) });
            ctfHome(flag);
        }
    },
    view(room, now) {
        return {
            flags: room.obj.flags.map(f => ({
                t: f.t,
                x: round1(f.x),
                y: round1(f.y),
                hx: f.hx,
                hy: f.hy,
                st: f.st,
                by: f.st === 'carried' ? f.by : null,
                rt: f.st === 'dropped' ? round1(Math.max(0, (f.returnAt - now) / 1000)) : 0
            }))
        };
    },
    onKill() { },
    onDeath(room, victim, attacker, now) {
        for (const flag of room.obj.flags) {
            if (flag.st !== 'carried' || flag.by !== victim.id) continue;
            ctfDrop(room, flag, victim.x, victim.y, victim.id, now);
            if (attacker && attacker.team !== victim.team) attacker.score += 15;
        }
    },
    onLeave(room, p) {
        for (const flag of room.obj.flags) {
            if (flag.st === 'carried' && flag.by === p.id) ctfDrop(room, flag, p.x, p.y, p.id, Date.now());
        }
    },
    checkScore(room, mode) {
        for (let t = 0; t < 2; t++) {
            if (room.scores[t] >= mode.scoreLimit) return endRoom(room, t, 'score');
        }
    },
    checkForfeit: modeRules.tdm.checkForfeit,
    onTimeUp(room) {
        let winner = null;
        if (room.scores[0] > room.scores[1]) winner = 0;
        else if (room.scores[1] > room.scores[0]) winner = 1;
        return endRoom(room, winner, 'time');
    }
};

modeRules.koth = {
    init(room) {
        const map = catalog.maps[room.mapId];
        const r = clamp(Math.round(Math.min(map.w, map.h) * 0.075), 100, 160);
        const spots = hillSpots(map, r);
        room.obj = { r, spots, spot: 0, x: spots[0][0], y: spots[0][1], own: -1, cap: -1, prog: 0, con: false, hold: [0, 0], nextMoveAt: 0 };
    },
    step(room, now, dt) {
        const h = room.obj;
        if (!h.nextMoveAt) h.nextMoveAt = now + HILL_MOVE_SECONDS * 1000;
        if (now >= h.nextMoveAt) hillMove(room, now);
        const counts = [0, 0];
        const on = [[], []];
        for (const p of objectivePlayers(room)) {
            if (Math.hypot(p.x - h.x, p.y - h.y) > h.r) continue;
            counts[p.team]++;
            on[p.team].push(p);
        }
        h.con = counts[0] > 0 && counts[1] > 0;
        const sole = h.con ? -1 : (counts[0] > 0 ? 0 : (counts[1] > 0 ? 1 : -1));
        if (sole >= 0) {
            const rate = (1 + 0.35 * (Math.min(counts[sole], 4) - 1)) / HILL_CAPTURE_SECONDS;
            if (sole === h.own) {
                if (h.cap !== h.own) {
                    h.prog = Math.max(0, h.prog - rate * 1.5 * dt);
                    if (h.prog <= 0) hillSettle(h);
                }
                h.hold[sole] += dt;
                while (h.hold[sole] >= 1) {
                    h.hold[sole] -= 1;
                    room.scores[sole]++;
                }
                for (const p of on[sole]) {
                    p.hillAcc += dt;
                    while (p.hillAcc >= 1) {
                        p.hillAcc -= 1;
                        p.o++;
                        p.score += 1;
                    }
                }
            } else if (h.cap === sole) {
                h.prog = Math.min(1, h.prog + rate * dt);
                if (h.prog >= 1) {
                    const previous = h.own;
                    h.own = sole;
                    hillSettle(h);
                    h.hold[sole] = 0;
                    if (previous >= 0) room.events.push({ e: 'hill', k: 'lose', t: previous });
                    room.events.push({ e: 'hill', k: 'cap', t: sole });
                    for (const p of on[sole]) p.score += 10;
                }
            } else if (h.cap >= 0 && h.cap !== h.own && h.prog > 0) {
                h.prog = Math.max(0, h.prog - rate * dt);
                if (h.prog <= 0) {
                    h.cap = sole;
                    h.prog = 0;
                }
            } else {
                h.cap = sole;
                h.prog = 0;
            }
        } else if (!h.con && h.cap !== h.own && h.prog > 0) {
            h.prog = Math.max(0, h.prog - dt / HILL_DECAY_SECONDS);
            if (h.prog <= 0) hillSettle(h);
        }
    },
    view(room, now) {
        const h = room.obj;
        return {
            hill: {
                x: h.x,
                y: h.y,
                r: h.r,
                own: h.own,
                cap: h.cap,
                prog: round2(h.prog),
                con: h.con,
                next: h.nextMoveAt ? round1(Math.max(0, (h.nextMoveAt - now) / 1000)) : HILL_MOVE_SECONDS
            }
        };
    },
    onKill() { },
    checkScore(room, mode) {
        for (let t = 0; t < 2; t++) {
            if (room.scores[t] >= mode.scoreLimit) return endRoom(room, t, 'score');
        }
    },
    checkForfeit: modeRules.tdm.checkForfeit,
    onTimeUp(room) {
        let winner = null;
        if (room.scores[0] > room.scores[1]) winner = 0;
        else if (room.scores[1] > room.scores[0]) winner = 1;
        return endRoom(room, winner, 'time');
    }
};

modeRules.gungame = {
    init(room, mode) {
        room.ladder = mode.ladder.slice();
        room.ggWinner = null;
    },
    initPlayer(room, p) {
        p.o = 1;
        giveLadderWeapon(p, room.ladder[0]);
        p.cd = 0;
        while (room.scores.length <= p.team) room.scores.push(0);
        room.scores[p.team] = 1;
    },
    onKill(room, attacker, victim) {
        if (attacker.team === victim.team || room.ggWinner !== null) return;
        const total = room.ladder.length;
        if (attacker.o >= total) {
            room.ggWinner = attacker.team;
            attacker.score += 50;
            return;
        }
        attacker.o++;
        attacker.score += 10;
        room.scores[attacker.team] = attacker.o;
        const id = room.ladder[attacker.o - 1];
        giveLadderWeapon(attacker, id);
        room.events.push({ e: 'gg', k: 'up', p: attacker.id, w: id, l: attacker.o, fin: attacker.o >= total });
    },
    checkScore(room) {
        if (room.ggWinner !== null) return endRoom(room, room.ggWinner, 'score');
    },
    checkForfeit: modeRules.ffa.checkForfeit,
    onTimeUp(room) {
        const list = [...room.players.values()].filter(p => !p.left);
        list.sort((a, b) => (b.o | 0) - (a.o | 0) || b.kills - a.kills || a.deaths - b.deaths);
        const top = list[0];
        const tie = list.length > 1 && (list[1].o | 0) === (top.o | 0) && list[1].kills === top.kills && list[1].deaths === top.deaths;
        return endRoom(room, top && !tie ? top.team : null, 'time');
    }
};

modeRules.laststand = {
    init(room) {
        const map = catalog.maps[room.mapId];
        const center = pushOutOfWalls(map.w / 2, map.h / 2, 60, map.walls);
        const x = clamp(center[0], 60, map.w - 60);
        const y = clamp(center[1], 60, map.h - 60);
        room.obj = {
            x: round1(x),
            y: round1(y),
            r0: Math.hypot(Math.max(x, map.w - x), Math.max(y, map.h - y)),
            total: room.players.size,
            nextDamageAt: 0,
            closing: -1,
            final: false
        };
    },
    step(room, now) {
        const o = room.obj;
        const zone = lastStandZone(room, now);
        if (zone.closing && o.closing !== zone.stage) {
            o.closing = zone.stage;
            room.events.push({ e: 'ls', k: 'zone' });
        }
        if (now < o.nextDamageAt) return;
        o.nextDamageAt = now + LAST_STAND_TICK_MS;
        const damage = (3 + 3 * zone.stage) * LAST_STAND_TICK_MS / 1000;
        for (const p of [...room.players.values()]) {
            if (p.left || p.st !== 'alive') continue;
            if (Math.hypot(p.x - o.x, p.y - o.y) <= zone.r) continue;
            hurtPlayer(room, p, damage, null, null, now);
        }
    },
    view(room, now) {
        const o = room.obj;
        const zone = lastStandZone(room, now);
        return {
            alive: lastStandAlive(room, null),
            total: o.total,
            zone: { x: o.x, y: o.y, r: round1(zone.r), nr: round1(zone.nr), t: round1(zone.t) }
        };
    },
    onKill(room, attacker, victim) {
        if (attacker.team !== victim.team) room.scores[attacker.team]++;
    },
    onDeath(room, victim) {
        const left = lastStandAlive(room, null);
        victim.o = left + 1;
        room.events.push({ e: 'ls', k: 'out', p: victim.id, left });
        if (left === 2 && !room.obj.final) {
            room.obj.final = true;
            room.events.push({ e: 'ls', k: 'final' });
        }
    },
    onLeave(room, p, live) {
        if (!live || p.st !== 'alive') return;
        const left = lastStandAlive(room, p);
        p.o = left + 1;
        room.events.push({ e: 'ls', k: 'out', p: p.id, left });
    },
    checkScore(room) {
        if (room.phase !== 'live') return;
        const alive = [...room.players.values()].filter(p => !p.left && p.st === 'alive');
        if (alive.length > 1) return;
        let winner = alive[0] || null;
        if (!winner) winner = [...room.players.values()].find(p => p.o === 1) || null;
        return endRoom(room, winner ? winner.team : null, 'score');
    },
    checkForfeit(room) {
        const remaining = [...room.players.values()].filter(p => !p.left);
        if (remaining.length === 0) return endRoom(room, null, 'abandoned');
        if (remaining.length === 1) return endRoom(room, remaining[0].team, 'forfeit');
    },
    onTimeUp(room) {
        const alive = [...room.players.values()].filter(p => !p.left && p.st === 'alive');
        alive.sort((a, b) => b.kills - a.kills || b.hp - a.hp);
        const tie = alive.length > 1 && alive[0].kills === alive[1].kills && alive[0].hp === alive[1].hp;
        return endRoom(room, alive.length > 0 && !tie ? alive[0].team : null, 'time');
    },
    finalize(room, winnerTeam) {
        const list = [...room.players.values()];
        const winner = winnerTeam === null ? null : (list.find(p => p.team === winnerTeam) || null);
        const pending = list.filter(p => !(p.o > 0) && p !== winner);
        pending.sort((a, b) => b.kills - a.kills || b.hp - a.hp);
        let place = 1;
        if (winner) winner.o = place++;
        for (const p of pending) p.o = place++;
    }
};

function checkNormalEnd(room, now) {
    const mode = catalog.modes[room.mode];
    const rule = modeRules[mode.rule];
    rule.checkScore(room, mode);
    if (room.phase === 'ended') return;
    rule.checkForfeit(room);
    if (room.phase === 'ended') return;
    if (room.endsAt && now >= room.endsAt) rule.onTimeUp(room);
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
    let outcome = live ? 'left' : 'none';
    if (room.category === 'normal') {
        const kit = modeRules[catalog.modes[room.mode].rule];
        if (live && kit === modeRules.laststand && p.o > 0) outcome = 'loss';
        if (kit && kit.onLeave) kit.onLeave(room, p, live);
    }
    p.left = true;
    p.st = 'dead';
    p.connected = false;
    settle(room, p, outcome);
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

function applyLoadout(p, lo) {
    p.lo = lo.slice();
    p.w = p.lo[0];
    p.ammo = {};
    for (const id of p.lo) p.ammo[id] = catalog.weapons[id].maxAmmo;
    p.rl = 0;
    p.cd = 0;
    p.thrown = {};
    p.chT = 0;
}

function startRoundLoadout(room, now) {
    const rd = room.rd;
    rd.n++;
    rd.ph = 'loadout';
    rd.until = now + ROUND_LOADOUT_MS;
    rd.win = -1;
    room.bullets = [];
    for (const p of room.players.values()) {
        if (p.left) continue;
        p.dmgBy = null;
        respawnPlayer(room, p, now, false);
        p.w = p.lo[0];
    }
}

function startRoundLive(room, now) {
    const rd = room.rd;
    rd.ph = 'live';
    rd.until = now + ROUND_LIVE_MAX_MS;
    for (const p of room.players.values()) p.invUntil = 0;
}

function finishRound(room, winner, now) {
    const rd = room.rd;
    rd.ph = 'over';
    rd.win = winner;
    rd.until = now + ROUND_OVER_MS;
    room.bullets = [];
    if (winner === 0 || winner === 1) room.scores[winner]++;
}

function stepRounds(room, now) {
    const rd = room.rd;
    if (rd.ph === 'live') {
        const alive = [0, 0];
        const hp = [0, 0];
        for (const p of room.players.values()) {
            if (p.left || p.st !== 'alive') continue;
            alive[p.team]++;
            hp[p.team] += p.hp;
        }
        if (alive[0] === 0 || alive[1] === 0) {
            finishRound(room, alive[0] === alive[1] ? -1 : alive[0] === 0 ? 1 : 0, now);
        } else if (now >= rd.until) {
            let winner = -1;
            if (alive[0] !== alive[1]) winner = alive[0] > alive[1] ? 0 : 1;
            else if (hp[0] !== hp[1]) winner = hp[0] > hp[1] ? 0 : 1;
            finishRound(room, winner, now);
        }
    } else if (rd.ph === 'over') {
        if (now < rd.until) return;
        for (let t = 0; t < 2; t++) {
            if (room.scores[t] >= rd.target) return endRoom(room, t, 'score');
        }
        startRoundLoadout(room, now);
    } else if (rd.ph === 'loadout' && now >= rd.until) {
        startRoundLive(room, now);
    }
}

function stepRoom(room, now, dt) {
    if (room.phase === 'ended') return;
    if (room.phase === 'countdown' && now >= room.startsAt) {
        room.phase = 'live';
        room.startedAt = now;
        if (room.category === 'normal') room.endsAt = now + catalog.modes[room.mode].duration * 1000;
        for (const p of room.players.values()) p.budgetAt = now;
        if (room.rd) {
            room.rd.ph = 'live';
            room.rd.until = now + ROUND_LIVE_MAX_MS;
            for (const p of room.players.values()) p.invUntil = 0;
        }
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
            const stepKit = modeRules[catalog.modes[room.mode].rule];
            if (stepKit && stepKit.step) stepKit.step(room, now, dt);
            if (room.rd) stepRounds(room, now);
            if (room.phase !== 'ended') checkNormalEnd(room, now);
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

const reportsFile = path.join(DATA_DIR, 'reports.json');
const reportsTempFile = reportsFile + '.tmp';
const REPORT_REASONS = ['Aimbot or auto-aim', 'Wall hacks or ESP', 'Speed or teleport', 'Exploiting a glitch', 'Other'];
const REPORT_LEVELS = ['none', 'watch', 'suspicious', 'likely'];
const REPORT_WINDOW_MS = 7 * 24 * 60 * 60 * 1000;
const REPORT_DAY_MS = 24 * 60 * 60 * 1000;
const REPORT_DAILY_LIMIT = 10;
const REPORT_MAX_CASES = 500;
const REPORT_MAX_PER_CASE = 100;
let reportCases = Object.create(null);

try {
    if (fs.existsSync(reportsFile)) {
        const parsed = JSON.parse(fs.readFileSync(reportsFile, 'utf8'));
        if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
            for (const key of Object.keys(parsed)) {
                const c = parsed[key];
                if (c && typeof c.target === 'string' && Array.isArray(c.reports)) reportCases[key] = c;
            }
        }
    }
} catch (err) {
    console.log('REPORTS ERROR:', err);
}

function saveReports() {
    try {
        fs.writeFileSync(reportsTempFile, JSON.stringify(reportCases));
        fs.renameSync(reportsTempFile, reportsFile);
    } catch (err) {
        console.log('Error saving reports:', err);
    }
}

function lastReportAt(c) {
    return c.reports.length ? c.reports[c.reports.length - 1].at : 0;
}

function pruneReports() {
    const now = Date.now();
    for (const key of Object.keys(reportCases)) {
        const c = reportCases[key];
        if (c.status !== 'confirmed' && now - lastReportAt(c) > REPORT_WINDOW_MS) delete reportCases[key];
    }
    const keys = Object.keys(reportCases);
    if (keys.length <= REPORT_MAX_CASES) return;
    keys.sort((a, b) => lastReportAt(reportCases[a]) - lastReportAt(reportCases[b]));
    for (const key of keys) {
        if (Object.keys(reportCases).length <= REPORT_MAX_CASES) break;
        if (reportCases[key].status !== 'confirmed') delete reportCases[key];
    }
}

function reportEvidence(room, p) {
    const shots = p.shots || 0;
    const hits = p.hits || 0;
    const mins = room.startedAt > 0 ? Math.max(0.1, (Date.now() - room.startedAt) / 60000) : 0.1;
    return {
        kills: p.kills | 0,
        deaths: p.deaths | 0,
        shots,
        hits,
        acc: shots > 0 ? Math.min(100, Math.round(hits / shots * 100)) : null,
        mins: Math.round(mins * 10) / 10,
        mode: room.mode
    };
}

function reportSignals(ev) {
    const out = [];
    if (!ev) return out;
    if (ev.shots >= 40 && ev.acc !== null && ev.acc >= 90) out.push(`${ev.acc}% accuracy over ${ev.shots} shots`);
    if (ev.kills >= 12 && ev.kills >= 10 * Math.max(1, ev.deaths)) out.push(`${ev.kills} kills for ${ev.deaths} deaths`);
    if (ev.kills >= 8 && ev.mins >= 1 && ev.kills / ev.mins >= 6) out.push(`${Math.round(ev.kills / ev.mins * 10) / 10} kills per minute`);
    return out;
}

function reportVerdict(c) {
    const now = Date.now();
    const since = Math.max(now - REPORT_WINDOW_MS, c.clearedAt || 0);
    const recent = c.reports.filter(r => r.at > since);
    const reporters = new Set(recent.map(r => r.by.toLowerCase())).size;
    const matches = new Set(recent.map(r => r.match)).size;
    const perMatch = new Map();
    for (const r of recent) if (r.ev) perMatch.set(r.match, r.ev);
    const signals = new Set();
    for (const ev of perMatch.values()) for (const s of reportSignals(ev)) signals.add(s);
    const counts = {};
    for (const r of recent) counts[r.reason] = (counts[r.reason] || 0) + 1;
    const reasons = Object.keys(counts).sort((a, b) => counts[b] - counts[a]).map(k => ({ reason: k, count: counts[k] }));
    let rank = 0;
    if (reporters >= 1 && (signals.size > 0 || reporters >= 2)) rank = 1;
    if (reporters >= 3 || (reporters >= 2 && signals.size > 0)) rank = 2;
    if (reporters >= 4 && matches >= 2 && signals.size > 0) rank = 3;
    return { level: REPORT_LEVELS[rank], rank, reporters, matches, signals: [...signals], reasons };
}

function alertReportStaff(c, v) {
    for (const [name, sid] of socketByUser) {
        if (!hasRole(name, 'mod')) continue;
        io.to(sid).emit('report:alert', { target: c.target, level: v.level, reporters: v.reporters });
    }
}

function evaluateCase(c) {
    const v = reportVerdict(c);
    const had = Math.max(0, REPORT_LEVELS.indexOf(c.flagged));
    if (v.rank >= 2 && v.rank > had) {
        c.flagged = v.level;
        const detail = `${v.level}: ${v.reporters} reporter${v.reporters === 1 ? '' : 's'}, ${v.matches} match${v.matches === 1 ? '' : 'es'}${v.signals.length ? ', ' + v.signals.join('; ') : ''}`;
        logAdmin('Reports', 'flag', c.target, detail);
        alertReportStaff(c, v);
    }
    return v;
}

function submitReport(room, me, d) {
    const target = typeof d.target === 'string' ? d.target.trim().slice(0, 32) : '';
    const reason = typeof d.reason === 'string' ? d.reason : '';
    if (!target || !REPORT_REASONS.includes(reason)) return { ok: false, error: 'Invalid report' };
    if (room.phase === 'ended') return { ok: false, error: 'This match has ended' };
    const tp = room.players.get(target);
    if (!tp) return { ok: false, error: 'That player is not in your match' };
    if (tp.username === me.username) return { ok: false, error: 'You cannot report yourself' };
    if (getRole(tp.username)) return { ok: true, msg: 'Report received' };
    const now = Date.now();
    const meKey = me.username.toLowerCase();
    let today = 0;
    for (const k of Object.keys(reportCases)) {
        for (const r of reportCases[k].reports) {
            if (now - r.at < REPORT_DAY_MS && r.by.toLowerCase() === meKey) today++;
        }
    }
    if (today >= REPORT_DAILY_LIMIT) return { ok: false, error: 'You have reached the daily report limit' };
    const key = tp.username.toLowerCase();
    let c = reportCases[key];
    if (!c) {
        c = { target: tp.username, status: 'open', clearedAt: 0, flagged: 'none', reports: [] };
        reportCases[key] = c;
    }
    if (c.reports.some(r => r.match === room.code && r.by.toLowerCase() === meKey)) {
        return { ok: false, error: 'You already reported this player in this match' };
    }
    c.reports.push({ by: me.username, reason, match: room.code, mode: room.mode, at: now, ev: reportEvidence(room, tp), final: false });
    if (c.reports.length > REPORT_MAX_PER_CASE) c.reports.splice(0, c.reports.length - REPORT_MAX_PER_CASE);
    if (c.status === 'dismissed') c.status = 'open';
    if (!room.reported) room.reported = new Set();
    room.reported.add(key);
    evaluateCase(c);
    pruneReports();
    saveReports();
    return { ok: true, msg: 'Report received' };
}

function finalizeReports(room) {
    if (!room.reported || !room.reported.size) return;
    for (const key of room.reported) {
        const c = reportCases[key];
        if (!c) continue;
        const tp = room.players.get(c.target);
        if (!tp) continue;
        const ev = reportEvidence(room, tp);
        for (const r of c.reports) {
            if (r.match === room.code && !r.final) {
                r.ev = ev;
                r.final = true;
            }
        }
        evaluateCase(c);
    }
    saveReports();
}

function bindRaw(socket, allow, event, perSecond, handler) {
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
        if (!allow(event, perSecond)) return reply({ ok: false, error: 'Too many requests' });
        try {
            handler(args[0], reply);
        } catch (err) {
            console.log(`HANDLER ERROR (${event}):`, err);
            recordError(event, err);
            reply({ ok: false, error: 'Server error' });
        }
    });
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
            const verdict = S.validate(socket, event, args[0]);
            if (!verdict.ok) {
                reply({ ok: false, error: 'Invalid request' });
                if (verdict.kick) socket.disconnect(true);
                return;
            }
            const outcome = handler(verdict.data, reply);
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

    const allow = R.createLimiter({
        id: socket.id,
        ip,
        getUser: () => (players[socket.id] ? players[socket.id].username : null),
        onAbuse: () => socket.disconnect(true)
    });
    const on = (event, perSecond, handler) => bind(socket, allow, event, perSecond, handler);
    const rawOn = (event, perSecond, handler) => bindRaw(socket, allow, event, perSecond, handler);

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
        if (typeof username !== 'string' || typeof password !== 'string' || !username || !password || username.length > 64 || password.length > 128) {
            return reply({ ok: false, error: 'Invalid username or password' });
        }
        const allowed = A.loginAllowed(username, ip);
        if (!allowed.ok) {
            L.warn('login_while_locked', { username, ip }, 'lock:' + ip);
            return reply({ ok: false, error: allowed.error });
        }
        const known = hasUser(username);
        const attempt = await A.gate(() => known ? verifyPassword(users[username], password) : A.dummyVerify(password));
        if (!socket.connected) return;
        if (attempt.busy) return reply({ ok: false, error: 'Server is busy. Try again in a moment' });
        if (!attempt.value) {
            A.loginFailed(username, ip);
            L.warn('login_failed', { username, known, ip });
            return reply({ ok: false, error: 'Invalid username or password' });
        }
        A.loginSucceeded(username, ip);
        const user = users[username];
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
        const regOk = A.registerAllowed(ip);
        if (!regOk.ok) {
            L.warn('register_limited', { ip }, 'reg:' + ip);
            return reply({ ok: false, error: regOk.error });
        }
        const passError = A.checkPassword(password, username);
        if (passError) return reply({ ok: false, error: passError });
        const nameError = A.reservedReason(username, Object.keys(STAFF));
        if (nameError) return reply({ ok: false, error: nameError });
        if (findUser(username)) {
            return reply({ ok: false, error: 'Username already taken' });
        }
        const hashing = await A.gate(() => hashPassword(password));
        if (!socket.connected) return;
        if (hashing.busy) return reply({ ok: false, error: 'Server is busy. Try again in a moment' });
        const hashed = hashing.value;
        if (findUser(username)) {
            return reply({ ok: false, error: 'Username already taken' });
        }
        A.registerDone(ip);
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
        const found = A.findByToken(users, hash);
        if (!found || !(found.tokenExpires > Date.now())) {
            L.warn('resume_failed', { ip }, 'resume:' + ip);
            return reply({ ok: false, error: 'Session expired' });
        }
        const ban = findBan(found.username);
        if (ban) return reply({ ok: false, error: banMessage(ban) });
        bindSession(socket, found);
        const match = resumeMatch(socket, found.username);
        reply(authPayload(found, null, match));
    });

    on('auth:logout', 2, (data, reply) => {
        const p = players[socket.id];
        if (p && hasUser(p.username)) {
            A.unindexToken(users[p.username].tokenHash);
            users[p.username].tokenHash = '';
            users[p.username].tokenExpires = 0;
            saveUsers();
        }
        releaseSession(socket.id);
        reply({ ok: true });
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

    on('profile:customize', 5, (data, reply) => {
        const p = players[socket.id];
        if (!p) return reply(NOT_AUTH);
        const d = plain(data);
        if (!hasOwn(SLOTS, d.slot) || typeof d.id !== 'string') return reply({ ok: false, error: 'Invalid item' });
        const item = PROG[SLOTS[d.slot]].find(i => i.id === d.id);
        const u = p.profile;
        if (!item || !ruleMet(u, item.rule)) return reply({ ok: false, error: 'That item is locked' });
        u.prog[d.slot] = item.id;
        saveUsers();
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
        if (E.priceOf(w) < 0) return reply({ ok: false, error: 'Not for sale' });
        if (!E.spend(u, E.priceOf(w), 'shop:' + w.id)) return reply({ ok: false, error: 'Not enough credits' });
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
        if (weaponType(catalog.weapons[id]) !== 'gun') {
            return reply({ ok: false, error: 'Pick that weapon in your loadout' });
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
        const d = plain(data);
        const modeId = d.mode;
        if (!hasOwn(catalog.modes, modeId)) return reply({ ok: false, error: 'Invalid mode' });
        const ranked = d.ranked === true || d.ranked === 'true' || d.ranked === 1 || d.queueType === 'ranked' || d.type === 'ranked' || d.queue === 'ranked';
        if (ranked && !(catalog.modes[modeId].rule === 'tdm' && catalog.modes[modeId].rounds === true)) return reply({ ok: false, error: 'Ranked queue is only available for team deathmatch modes' });
        const queueId = ranked ? `ranked:${modeId}` : modeId;
        if (userRoom.has(p.username)) return reply({ ok: false, error: 'Already in a match' });
        if (userLobby.has(p.username)) return reply({ ok: false, error: 'Leave your lobby first' });
        const mode = catalog.modes[modeId];
        if (!matchQueues[queueId]) matchQueues[queueId] = [];
        if (!matchQueues[queueId].includes(socket.id)) {
            removeFromQueues(socket.id);
            if (!matchQueues[queueId]) matchQueues[queueId] = [];
            matchQueues[queueId].push(socket.id);
            queuedAt.set(socket.id, Date.now());
            activityChanged(p.username);
        }
        reply({
            ok: true,
            queue: { mode: modeId, ranked, found: matchQueues[queueId].length, needed: neededFor(mode) }
        });
        tryMatch(queueId);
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
            if (d.mapId === undefined && mode.id !== lobby.mode && mode.category === 'normal') {
                mapId = pickMap(mode);
            }
            if (lobby.members.length > capacityFor(mode)) return reply({ ok: false, error: 'Too many players for that mode' });
            const changed = mode.id !== lobby.mode || mapId !== lobby.mapId;
            lobby.mode = mode.id;
            lobby.mapId = mapId;
            lobby.maxMembers = capacityFor(mode);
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
        if (isSolo(catalog.modes[lobby.mode])) return reply({ ok: false, error: 'This mode has no teams' });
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
        if (isSolo(mode)) {
            if (lobby.members.length < mode.minPlayers) return reply({ ok: false, error: 'Need at least ' + mode.minPlayers + ' players' });
        } else if (mode.category === 'normal') {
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
        const problem = !(mode.rounds === true || mode.category === 'zombie')
            ? (!hasOwn(catalog.maps, lobby.mapId) || members.some(m => !hasUser(m.username) || findBan(m.username)) ? 'A player is unavailable' : null)
            : MI.checkRoster(mode, lobby.mapId, members, {
                maps: catalog.maps,
                hasUser,
                isBanned: (name) => !!findBan(name),
                inRoom: (name) => userRoom.has(name)
            });
        if (problem) return reply({ ok: false, error: problem });
        if (members.some(m => !m.socketId || userRoom.has(m.username))) return reply({ ok: false, error: 'A player is unavailable' });
        for (const m of members) removeFromQueues(m.socketId);
        reply({ ok: true });
        createRoom(mode, lobby.mapId, members, 'lobby');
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
            const raw = data[i];
            let dashBit = 0;
            let act = 0;
            let entry = raw;
            if (Array.isArray(raw) && Number.isFinite(raw[4])) {
                const bits = raw[4] | 0;
                dashBit = (bits & 8) ? 1 : 0;
                act = bits;
                entry = raw.slice(0, 6);
                entry[4] = bits & 7;
            }
            const parsed = V.parseInputEntry(entry, p.a);
            if (!parsed || parsed.seq <= p.lastSeq) continue;
            const inp = Object.assign({}, parsed, {
                d: dashBit,
                j: (act & 16) ? 1 : 0,
                t: (act & 32) ? 1 : 0,
                s: (act & 64) ? 1 : 0,
                b: (act & 128) ? 1 : 0,
                sl: (act & 256) ? 1 : 0
            });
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

    on('match:loadout', 8, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'Not in a match' });
        const room = ctx.room;
        const p = ctx.p;
        if (!room.rd || room.phase === 'ended') return reply({ ok: false, error: 'Loadouts are not available in this mode' });
        if (room.phase !== 'countdown' && room.rd.ph !== 'loadout') return reply({ ok: false, error: 'The loadout is locked' });
        const u = hasUser(p.username) ? users[p.username] : null;
        if (!u) return reply({ ok: false, error: 'Not authenticated' });
        const raw = Array.isArray(plain(data).lo) ? plain(data).lo.slice(0, LOADOUT_SLOTS) : [];
        const lo = [];
        for (let i = 0; i < raw.length; i++) {
            const id = raw[i];
            if (typeof id !== 'string' || !hasOwn(catalog.weapons, id) || lo.includes(id)) continue;
            if (weaponType(catalog.weapons[id]) !== SLOT_TYPES[i]) continue;
            if (catalog.weapons[id].adminOnly) {
                if (!canUseWeapon(u.username, id)) continue;
            } else if (!u.owned.includes(id)) {
                continue;
            }
            lo.push(id);
        }
        if (!lo.length) return reply({ ok: false, error: 'Pick at least one weapon you own' });
        applyLoadout(p, lo);
        reply({ ok: true, lo: p.lo.slice() });
    });

    on('match:leave', 5, (data, reply) => {
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'Not in a match' });
        forfeit(ctx.room, ctx.p);
        const user = players[socket.id] ? players[socket.id].profile : null;
        if (user) sendProfile(user.username);
        reply({ ok: true, profile: user ? sanitizeProfile(user) : null });
    });

    rawOn('player:report', 2, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        const ctx = contextFor(socket);
        if (!ctx) return reply({ ok: false, error: 'You can only report players during a match' });
        reply(submitReport(ctx.room, ctx.p, plain(data)));
    });

    rawOn('reports:list', 2, (data, reply) => {
        if (!staffName(socket.id, 'mod')) return reply({ ok: false, error: 'No permission' });
        const cases = Object.keys(reportCases)
            .map(k => ({ c: reportCases[k], v: reportVerdict(reportCases[k]) }))
            .filter(x => x.v.reporters > 0)
            .sort((a, b) => b.v.rank - a.v.rank || b.v.reporters - a.v.reporters)
            .slice(0, 50)
            .map(x => ({
                target: x.c.target,
                status: x.c.status,
                level: x.v.level,
                reporters: x.v.reporters,
                matches: x.v.matches,
                signals: x.v.signals,
                reasons: x.v.reasons,
                last: lastReportAt(x.c)
            }));
        reply({ ok: true, cases });
    });

    rawOn('reports:resolve', 2, (data, reply) => {
        const me = staffName(socket.id, 'mod');
        if (!me) return reply({ ok: false, error: 'No permission' });
        const d = plain(data);
        const key = typeof d.target === 'string' ? d.target.trim().slice(0, 32).toLowerCase() : '';
        const c = key ? reportCases[key] : null;
        if (!c) return reply({ ok: false, error: 'No reports for that player' });
        const note = typeof d.note === 'string' ? d.note.trim().slice(0, 120) : '';
        if (d.action === 'dismiss') {
            c.status = 'dismissed';
            c.clearedAt = Date.now();
            c.flagged = 'none';
            logAdmin(me, 'report-dismiss', c.target, note);
            saveReports();
            return reply({ ok: true, msg: 'Reports dismissed' });
        }
        if (d.action === 'confirm') {
            if (d.ban === true && !hasRole(me, 'admin')) return reply({ ok: false, error: 'Banning needs admin' });
            c.status = 'confirmed';
            c.confirmedAt = Date.now();
            logAdmin(me, 'report-confirm', c.target, note);
            saveReports();
            if (d.ban !== true) return reply({ ok: true, msg: 'Marked as confirmed cheating' });
            const res = ADMIN_CMDS.ban.run(me, c.target, note || 'Cheating, confirmed by staff review');
            return reply(res.ok ? { ok: true, msg: 'Confirmed and banned ' + c.target } : { ok: false, error: 'Confirmed, but the ban failed: ' + res.error });
        }
        reply({ ok: false, error: 'Unknown action' });
    });

    on('dev:stats', 2, (data, reply) => {
        if (!staffName(socket.id, 'mod')) return reply({ ok: false, error: 'No permission' });
        reply({
            ok: true,
            meta: buildMeta(),
            stats: buildStats(),
            rooms: Object.keys(rooms).length,
            bans: bans.slice().reverse().slice(0, 100),
            validation: S.stats(),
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
        if (catalog.modes[room.mode].rule === 'laststand') return reply({ ok: false, error: 'Last Stand matches cannot be joined' });
        if (userRoom.has(me)) return reply({ ok: false, error: 'You are already in a match' });
        if (lobbyOf(me)) return reply({ ok: false, error: 'Leave your lobby first' });
        if (isQueued(socket.id)) return reply({ ok: false, error: 'Leave the queue first' });
        const now = Date.now();
        const crew = activePlayers(room);
        let team = 0;
        if (isSolo(catalog.modes[room.mode])) {
            team = crew.reduce((n, o) => Math.max(n, o.team + 1), 0);
            while (room.scores.length <= team) room.scores.push(0);
        } else if (room.category === 'normal') {
            const onTeam0 = crew.filter(p => p.team === 0).length;
            team = onTeam0 <= crew.length - onTeam0 ? 0 : 1;
        }
        const slot = crew.filter(p => p.team === team).length;
        const p = makePlayer(room, users[me], socket.id, team, slot, now);
        p.invUntil = now + SPAWN_PROTECTION_MS;
        room.players.set(me, p);
        const joinKit = hasOwn(modeRules, catalog.modes[room.mode].rule) ? modeRules[catalog.modes[room.mode].rule] : null;
        if (joinKit && joinKit.initPlayer) joinKit.initPlayer(room, p);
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

    on('leaderboard:get', 3, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        const d = plain(data);
        const board = typeof d.board === 'string' && hasOwn(LB_BOARDS, d.board) ? d.board : 'global';
        const sort = board === 'zombie' && d.sort === 'total' ? 'total' : 'best';
        reply(lbQuery(board, sort, pl.username));
    });

    on('news:list', 5, (data, reply) => {
        reply({ ok: true, news: news.slice(-20).reverse() });
    });

    on('tournament:list', 5, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        refreshTourneys(Date.now());
        const list = tournaments.filter(t => t.status !== 'finished').map(t => tourneyView(t, pl.username));
        reply({ ok: true, tournaments: list });
    });

    on('tournament:register', 3, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        const d = plain(data);
        const t = typeof d.id === 'string' ? findTournament(d.id) : null;
        if (!t) return reply({ ok: false, error: 'Tournament not found' });
        const mates = Array.isArray(d.team) ? d.team.slice(0, 3) : [];
        const res = registerForTourney(t, users[pl.username], mates);
        if (!res.ok) return reply(res);
        reply({ ok: true, tournament: tourneyView(t, pl.username) });
    });

    on('tournament:leave', 3, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        const d = plain(data);
        const t = typeof d.id === 'string' ? findTournament(d.id) : null;
        if (!t) return reply({ ok: false, error: 'Tournament not found' });
        const res = leaveTourney(t, pl.username);
        if (!res.ok) return reply(res);
        reply({ ok: true, tournament: tourneyView(t, pl.username) });
    });

    on('tournament:bracket', 5, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        const d = plain(data);
        const t = typeof d.id === 'string' ? findTournament(d.id) : null;
        if (!t) return reply({ ok: false, error: 'Tournament not found' });
        reply({
            ok: true,
            id: t.id,
            status: t.status,
            entrants: t.entrants.map(e => ({ id: e.id, name: e.name, members: e.members })),
            bracket: bracketView(t)
        });
    });

    on('tournament:dbgnew', 2, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        if (!hasRole(pl.username, 'admin')) return reply({ ok: false, error: 'No permission' });
        const key = plain(data).mode;
        const mode = hasOwn(TOURNEY_MODES, key) ? key : 'solo';
        const template = {
            kind: 'test', name: 'Test Cup', mode: mode,
            registrationMs: 10 * T_MIN, maxEntrants: 8,
            rewards: { first: { credits: 10 }, second: { credits: 5 }, semifinalist: { credits: 0 }, participation: { credits: 0 } }
        };
        const t = makeTournament(template, Date.now() + 3 * T_MIN);
        tournaments.push(t);
        saveTournaments();
        reply({ ok: true, id: t.id });
    });

    on('history:get', 2, (data, reply) => {
        const pl = players[socket.id];
        if (!pl || !hasUser(pl.username)) return reply(NOT_AUTH);
        reply({ ok: true, history: users[pl.username].history || [] });
    })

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
        const verdict = C.check(ctx.p.username, plain(data).text);
        if (!verdict.ok) return reply({ ok: false, error: verdict.error });
        const msg = addChatMessage(ctx.room, ctx.p, verdict.text);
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
    clearInterval(cpuTimer);
    clearInterval(queueMatchTimer);
    clearInterval(tourneyTimer);
    if (saveTimer) clearTimeout(saveTimer);
    if (lbTimer) clearTimeout(lbTimer);
    saveUsersSync();
    saveTournaments();
    lbSaveSync();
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
DB.startBackups([usersFile, bansFile, newsFile, lbFile, tourneyFile], 30 * 60 * 1000);

AC.attach({
    exempt: (name) => !!getRole(name),
    report: (name, text) => logAdmin('AntiCheat', 'flag', name, text),
    kick: (name, message) => kickOnline(name, message),
    ban: (name, reason) => {
        if (findBan(name)) return;
        bans.push({ username: name, reason, by: 'AntiCheat', time: Date.now(), active: true });
        saveBans();
        const code = userRoom.get(name);
        const room = code ? rooms[code] : null;
        const inRoom = room ? room.players.get(name) : null;
        if (inRoom) forfeit(room, inRoom);
        kickOnline(name, banMessage({ reason }));
        logAdmin('AntiCheat', 'ban', name, reason);
    }
});

http.listen(PORT, '0.0.0.0', () => {
    console.log(`NEON SURVIVAL OVERDRIVE SERVER RUNNING ON PORT ${PORT}`);
});
