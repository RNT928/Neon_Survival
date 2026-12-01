const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

let L = null;
try {
    L = require('./11-logging');
} catch (err) {
    L = null;
}

const BACKUP_DIR = path.join(__dirname, '..', 'backups');
const KEEP_BACKUPS = 48;
const MAX_CREDITS = 1000000000;
const MAX_STAT = 1000000000;
const RETRY_CODES = new Set(['EPERM', 'EBUSY', 'EACCES']);

function log(level, event, data) {
    try {
        if (L && typeof L[level] === 'function') {
            L[level](event, data || {});
            return;
        }
    } catch (err) {
    }
    console.log(`[DB ${level}] ${event}`, data || '');
}

function ensureBackupDir() {
    fs.mkdirSync(BACKUP_DIR, { recursive: true, mode: 0o700 });
}

function stamp() {
    return new Date().toISOString().replace(/[:.]/g, '-');
}

function baseOf(file) {
    return path.basename(file, path.extname(file));
}

function digest(text) {
    return crypto.createHash('sha256').update(text).digest('hex');
}

function sleep(ms) {
    return new Promise((resolve) => setTimeout(resolve, ms));
}

function listBackups(file) {
    const base = baseOf(file);
    let names = [];
    try {
        names = fs.readdirSync(BACKUP_DIR);
    } catch (err) {
        return [];
    }
    return names
        .filter(n => n.startsWith(base + '-') && n.endsWith('.json') && /^\d{4}-/.test(n.slice(base.length + 1)))
        .sort()
        .reverse()
        .map(n => path.join(BACKUP_DIR, n));
}

function prune(file) {
    for (const old of listBackups(file).slice(KEEP_BACKUPS)) {
        try {
            fs.unlinkSync(old);
        } catch (err) {
            log('warn', 'backup_prune_failed', { file: path.basename(old) });
        }
    }
}

function snapshot(file) {
    if (!fs.existsSync(file)) return null;
    let text;
    try {
        text = fs.readFileSync(file, 'utf8');
        JSON.parse(text);
    } catch (err) {
        log('warn', 'backup_skipped_invalid', { file: path.basename(file) });
        return null;
    }
    try {
        ensureBackupDir();
        const newest = listBackups(file)[0];
        if (newest && digest(fs.readFileSync(newest, 'utf8')) === digest(text)) return null;
        const target = path.join(BACKUP_DIR, `${baseOf(file)}-${stamp()}.json`);
        fs.writeFileSync(target, text, { mode: 0o600 });
        prune(file);
        return target;
    } catch (err) {
        log('warn', 'backup_failed', { file: path.basename(file), message: err.message });
        return null;
    }
}

function lockDown(files) {
    for (const file of files) {
        try {
            if (fs.existsSync(file)) fs.chmodSync(file, 0o600);
        } catch (err) {
        }
    }
}

function startBackups(files, intervalMs) {
    lockDown(files);
    const run = () => {
        for (const file of files) snapshot(file);
    };
    run();
    const timer = setInterval(run, intervalMs || 30 * 60 * 1000);
    if (timer.unref) timer.unref();
    return () => clearInterval(timer);
}

function quarantine(file) {
    try {
        ensureBackupDir();
        const target = path.join(BACKUP_DIR, `${baseOf(file)}.corrupt-${Date.now()}.bak`);
        fs.copyFileSync(file, target);
        return target;
    } catch (err) {
        log('warn', 'quarantine_failed', { file: path.basename(file), message: err.message });
        return null;
    }
}

function restoreLatest(file, validate) {
    for (const candidate of listBackups(file)) {
        try {
            const data = JSON.parse(fs.readFileSync(candidate, 'utf8'));
            if (!validate || validate(data)) return { data, from: path.basename(candidate) };
        } catch (err) {
        }
    }
    return null;
}

async function renameWithRetry(from, to) {
    for (let attempt = 0; ; attempt++) {
        try {
            await fs.promises.rename(from, to);
            return;
        } catch (err) {
            if (attempt >= 5 || !RETRY_CODES.has(err.code)) throw err;
            await sleep(60 * (attempt + 1));
        }
    }
}

async function writeAtomic(file, text) {
    const tmp = `${file}.tmp`;
    const handle = await fs.promises.open(tmp, 'w', 0o600);
    try {
        await handle.writeFile(text, 'utf8');
        await handle.sync();
    } finally {
        await handle.close();
    }
    await renameWithRetry(tmp, file);
}

function writeAtomicSync(file, text) {
    const tmp = `${file}.tmp`;
    const fd = fs.openSync(tmp, 'w', 0o600);
    try {
        fs.writeFileSync(fd, text, 'utf8');
        fs.fsyncSync(fd);
    } finally {
        fs.closeSync(fd);
    }
    fs.renameSync(tmp, file);
}

function loadJson(file, validate) {
    if (!fs.existsSync(file)) return { status: 'missing', data: null };
    let raw;
    try {
        raw = fs.readFileSync(file, 'utf8');
    } catch (err) {
        log('warn', 'db_unreadable', { file: path.basename(file), message: err.message });
        return { status: 'unreadable', data: null, error: err };
    }
    let failure = null;
    if (!raw.trim()) {
        failure = new Error('File is empty');
    } else {
        try {
            const data = JSON.parse(raw);
            if (!validate || validate(data)) return { status: 'ok', data };
            failure = new Error('File failed validation');
        } catch (err) {
            failure = err;
        }
    }
    const restored = restoreLatest(file, validate);
    if (!restored) {
        if (!raw.trim()) return { status: 'empty', data: null };
        quarantine(file);
        log('warn', 'db_corrupt_no_backup', { file: path.basename(file), message: failure.message });
        return { status: 'corrupt', data: null, error: failure };
    }
    quarantine(file);
    writeAtomicSync(file, JSON.stringify(restored.data, null, 2));
    log('warn', 'db_restored', { file: path.basename(file), from: restored.from });
    return { status: 'restored', data: restored.data, from: restored.from };
}

function clampNumber(value, min, max, fallback) {
    if (typeof value !== 'number' || !Number.isFinite(value)) return fallback === undefined ? min : fallback;
    return Math.min(max, Math.max(min, value));
}

function clampUser(user) {
    user.credits = Math.floor(clampNumber(user.credits, 0, MAX_CREDITS, 0));
    if (user.stats && typeof user.stats === 'object') {
        for (const key of Object.keys(user.stats)) {
            user.stats[key] = Math.floor(clampNumber(user.stats[key], 0, MAX_STAT, 0));
        }
    }
    return user;
}

function isUsersDb(data) {
    if (!data || typeof data !== 'object' || Array.isArray(data)) return false;
    for (const name of Object.keys(data)) {
        const entry = data[name];
        if (!entry || typeof entry !== 'object' || Array.isArray(entry)) return false;
    }
    return true;
}

module.exports = {
    BACKUP_DIR,
    loadJson,
    writeAtomic,
    writeAtomicSync,
    snapshot,
    startBackups,
    restoreLatest,
    lockDown,
    clampNumber,
    clampUser,
    isUsersDb
};