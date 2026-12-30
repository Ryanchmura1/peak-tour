// Peak Tour — game.js (gameplay, UI, audio, camera, modes). Plain script, global THREE r128.
(() => {
'use strict';
if (!window.THREE) { const l = document.getElementById('load'); if (l) l.textContent = 'Could not load 3D engine. Check your connection.'; return; }
const V3 = THREE.Vector3;
const TAU = Math.PI * 2, PI = Math.PI;
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
const damp = (a, b, k, dt) => a + (b - a) * (1 - Math.exp(-k * dt));
const wrapPi = a => { a = (a + PI) % TAU; if (a < 0) a += TAU; return a - PI; };
const dampAngle = (a, b, k, dt) => a + wrapPi(b - a) * (1 - Math.exp(-k * dt));
function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const rnd = mulberry32(20261220);
const fmtTime = t => { t = Math.max(0, t); const m = Math.floor(t / 60), s = t - m * 60; return m + ':' + (s < 10 ? '0' : '') + s.toFixed(2); };
const ordinal = n => n + (n % 10 === 1 && n % 100 !== 11 ? 'st' : n % 10 === 2 && n % 100 !== 12 ? 'nd' : n % 10 === 3 && n % 100 !== 13 ? 'rd' : 'th');
const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

const C = { // palette from the contract
  ink: '#2B1B17', snow: '#F6F0E1', snowShadow: '#A9BCD8', deep: '#7E8FB8', red: '#C8372D', green: '#2F6B4F', pine: '#3F7D5C',
  gold: '#E3A93B', wood: '#8A5A3B', ginger: '#B8743F', mustard: '#D9A933', avocado: '#8E9B4A', salmon: '#E58C76', teal: '#4E8F8C',
  beige: '#D8C6A3', nose: '#E8413C', yellow: '#F2C230', blue: '#3E7CC4', cheek: '#EE8C8C', ice: '#BFE6F2', iceDeep: '#6FB3D9',
  orange: '#E07B39', rust: '#C4532E', sand: '#F0B060', cloud: '#FFF8EC', cloudShade: '#E7D3C0', skyMid: '#B9DDF0',
};
const ART = window.ART || {};
const MAPX = window.MAP || {};

// ---------------------------------------------------------------- save
const SAVE_KEY = 'peakTour.v6', OLD_KEYS = ['clownPeakTour.v1'];
const SET_DEFAULT = { station: 'house', hud: true, tilt: true, sens: 0.58, neutral: 0, cal: false, night: false, music: 0.8, sfx: 0.9, quality: '' };
const save = { medals: {}, best: {}, rider: 0, ride: 'board', muted: false, seenHelp: false, picked: false, total: 0, set: {}, v: 6 };
try {
  let raw = localStorage.getItem(SAVE_KEY), old = false;
  if (!raw) for (const k of OLD_KEYS) { raw = localStorage.getItem(k); if (raw) { old = true; break; } }
  const s = JSON.parse(raw || 'null');
  if (s && typeof s === 'object') {
    Object.assign(save, s);
    if (old || !(s.v >= 6)) { // v5 -> v6: tilt is the default now, the bike became skis
      save.v = 6; if (save.set && typeof save.set === 'object') save.set.tilt = true;
    }
  }
} catch (e) { }
if (!save.medals || typeof save.medals !== 'object') save.medals = {};
if (!save.best || typeof save.best !== 'object') save.best = {};
if (!Array.isArray(save.secrets)) save.secrets = [];
const RIDES = ['board', 'ski', 'sled'];
if (save.ride === 'bike') save.ride = 'ski';
if (!RIDES.includes(save.ride)) save.ride = 'board';
save.set = Object.assign({}, SET_DEFAULT, save.set && typeof save.set === 'object' ? save.set : {});
const SET = save.set;
SET.sens = clamp(+SET.sens || SET_DEFAULT.sens, 0.4, 2.2); SET.music = clamp(SET.music == null ? 0.8 : +SET.music, 0, 1); SET.sfx = clamp(SET.sfx == null ? 0.9 : +SET.sfx, 0, 1);
SET.hud = SET.hud !== false; if (!save.tiltV12) { save.tiltV12 = 1; SET.sens = SET_DEFAULT.sens; } // v12: tilt starts at 10% on the slider
if (!save.houseV11) { save.houseV11 = 1; SET.station = 'house'; } // v11: the radio starts on the house station
SET.neutral = clamp(+SET.neutral || 0, -60, 60); SET.night = !!SET.night; SET.tilt = SET.tilt !== false; SET.cal = !!SET.cal;
if (save.muted) { save.muted = false; SET.music = 0; SET.sfx = 0; } // v4 mute -> volumes
function persist() { try { localStorage.setItem(SAVE_KEY, JSON.stringify(save)); } catch (e) { } }

// ---------------------------------------------------------------- world wrapper (degrades gracefully if MAP lacks members)
const W = {};
const _nTmp = new V3();
// ---------------------------------------------------------------- v8 course features: rails (chains, kinks, rainbows, boxes), wall rides, tunnels
// MAP.rails: [{ a:[x,y,z], b:[x,y,z], type? }] segments and/or [{ points:[[x,y,z],...], type?, kind? }] polylines.
// Segments that meet end to end (kinked / rainbow / curved rails built from pieces) are linked so a grind carries on.
function railKindOf(r) {
  const t = String((r && (r.kind || r.railType || r.type || r.style)) || '').toLowerCase();
  return /box|ledge|bench|table|picnic|planter|container|roof/.test(t) ? 'box' : /rainbow|arch/.test(t) ? 'rainbow' : /kink|down|stair/.test(t) ? 'kink' : /pipe/.test(t) ? 'pipe' : 'rail';
}
function buildRails(M) {
  const out = [];
  const arr = v => Array.isArray(v) && v.length >= 3 && v.every(q => isFinite(q)) ? new V3(+v[0], +v[1], +v[2]) : (v && isFinite(v.x) && isFinite(v.y) && isFinite(v.z) ? new V3(+v.x, +v.y, +v.z) : null);
  const seg = (a, b, src, chain) => {
    const d = b.clone().sub(a), len = d.length(); if (!(len > 0.05)) return null;
    const r = { a, b, dir: d.multiplyScalar(1 / len), len, mid: a.clone().add(b).multiplyScalar(0.5), kind: railKindOf(src), name: (src && src.name) || '', width: +(src && (src.width || src.w)) || 0,
      next: null, nextFlip: false, prev: null, prevFlip: false, chain: chain || 0 };
    if (r.kind === 'box' && !r.width) r.width = 0.9;
    out.push(r); return r;
  };
  let chainId = 1;
  for (const r of (Array.isArray(M.rails) ? M.rails : [])) {
    if (!r) continue;
    if (Array.isArray(r.points) && r.points.length >= 2) {
      const pts = r.points.map(arr).filter(Boolean); let prev = null; const cid = chainId++;
      for (let i = 1; i < pts.length; i++) { const s = seg(pts[i - 1], pts[i], r, cid); if (!s) continue; if (prev) { prev.next = s; s.prev = prev; } prev = s; }
    } else { const a = arr(r.a), b = arr(r.b); if (a && b) seg(a, b, r, 0); }
  }
  // link loose segments whose ends meet (within 0.6 m) and carry on roughly the same way (< 70 deg)
  const key = p => Math.round(p.x / 2) + ',' + Math.round(p.z / 2), ends = new Map();
  const addEnd = (p, r, isB) => { for (let i = -1; i <= 1; i++) for (let j = -1; j <= 1; j++) { const k = (Math.round(p.x / 2) + i) + ',' + (Math.round(p.z / 2) + j); if (!ends.has(k)) ends.set(k, []); ends.get(k).push({ r, isB }); } };
  for (const r of out) { addEnd(r.a, r, false); addEnd(r.b, r, true); }
  for (const r of out) {
    for (const isB of [true, false]) {
      if (isB ? r.next : r.prev) continue;
      const p = isB ? r.b : r.a, out1 = isB ? r.dir : r.dir.clone().negate(); let best = null, bd = 0.36;
      for (const e of ends.get(key(p)) || []) {
        if (e.r === r) continue; const q = e.isB ? e.r.b : e.r.a; const d2 = q.distanceToSquared(p); if (d2 > bd) continue;
        const into = e.isB ? e.r.dir.clone().negate() : e.r.dir; // direction you'd travel along e.r leaving that end
        if (into.dot(out1) < 0.34) continue; best = e; bd = d2;
      }
      if (!best) continue;
      // isB: leaving r at b. If we arrive at best's a we travel + along it (no flip); at its b we travel - (flip)
      if (isB) { r.next = best.r; r.nextFlip = best.isB; } else { r.prev = best.r; r.prevFlip = !best.isB; }
    }
  }
  // a rail piece is part of a kinked/rainbow line when a neighbour bends it
  for (const r of out) if (r.kind === 'rail' && r.len < 20) { const o = r.next || r.prev; if (o && o.len < 20) { const dy0 = r.dir.y, dy1 = o.dir.y * ((r.next ? r.nextFlip : r.prevFlip) ? -1 : 1); if (Math.abs(dy0 - dy1) > 0.12) r.kind = 'kink'; } }
  return out.filter(r => r.len > 1 || r.next || r.prev);
}
// MAP.wallRides / MAP.walls: [{ a:[x,(y),z], b:[x,(y),z], h?|height?, y?|base?, normal?:[nx,nz] | side?: 1|-1 | twoSided? }]
// Board walls, concrete walls, billboards, tree stumps... ridden along their face. No data: steep terrain walls still count.
function buildWalls(M) {
  let src = null; try { src = typeof M.wallRides === 'function' ? M.wallRides() : M.wallRides || M.walls; } catch (e) { }
  const out = [];
  for (const w of (Array.isArray(src) ? src : [])) {
    if (!w) continue; const a = w.a || (w.points && w.points[0]), b = w.b || (w.points && w.points[w.points.length - 1]); if (!a || !b) continue;
    const ax = +a[0], az = +(a.length > 2 ? a[2] : a[1]), bx = +b[0], bz = +(b.length > 2 ? b[2] : b[1]); if (!isFinite(ax + az + bx + bz)) continue;
    const dx = bx - ax, dz = bz - az, len = Math.hypot(dx, dz); if (len < 2) continue;
    const ux = dx / len, uz = dz / len;
    let nx = uz, nz = -ux, two = true; // right-hand normal; a wall is two-sided unless told which way it faces
    const nn = w.normal || w.n; if (nn && isFinite(nn[0])) { const l = Math.hypot(nn[0], nn.length > 2 ? nn[2] : nn[1]) || 1; nx = nn[0] / l; nz = (nn.length > 2 ? nn[2] : nn[1]) / l; two = false; }
    else if (w.side === -1 || w.side === 1) { nx *= w.side; nz *= w.side; two = false; }
    if (w.twoSided === true) two = true;
    const y0a = a.length > 2 && isFinite(+a[1]) ? +a[1] : null, y0b = b.length > 2 && isFinite(+b[1]) ? +b[1] : null, base = isFinite(+w.y) ? +w.y : isFinite(+w.base) ? +w.base : null;
    out.push({ ax, az, ux, uz, nx, nz, len, two, h: +w.h || +w.height || 6, ya: base != null ? base : y0a, yb: base != null ? base : y0b, name: w.name || '', mx: ax + dx / 2, mz: az + dz / 2, t: -9 });
  }
  return out;
}
function wallBase(w, t) { // ground height at the foot of the wall at distance t along it
  if (w.ya != null && w.yb != null) return lerp(w.ya, w.yb, clamp(t / w.len, 0, 1));
  return W.height(w.ax + w.ux * t, w.az + w.uz * t);
}
// MAP.tunnels: [{ a:[x,(y),z], b:[x,(y),z], r?|radius?|w?, h? }] or { points } : camera stays inside, no "big air" pull-back
function buildTunnels(M) {
  let src = null; try { src = typeof M.tunnels === 'function' ? M.tunnels() : M.tunnels; } catch (e) { }
  const out = [];
  for (const t of (Array.isArray(src) ? src : [])) {
    if (!t) continue; const pts = Array.isArray(t.points) && t.points.length >= 2 ? t.points : t.a && t.b ? [t.a, t.b] : null; if (!pts) continue;
    const r = +t.r || +t.radius || (+t.w || +t.width || 10) / 2, h = +t.h || +t.height || r * 1.2;
    for (let i = 1; i < pts.length; i++) {
      const a = pts[i - 1], b = pts[i]; const ax = +a[0], az = +(a.length > 2 ? a[2] : a[1]), bx = +b[0], bz = +(b.length > 2 ? b[2] : b[1]);
      const len = Math.hypot(bx - ax, bz - az); if (!(len > 0.5)) continue;
      out.push({ ax, az, ux: (bx - ax) / len, uz: (bz - az) / len, len, r, h, mx: (ax + bx) / 2, mz: (az + bz) / 2 });
    }
  }
  return out;
}
function tunnelAt(x, z) {
  const T = W.tunnels; if (!T || !T.length) return null;
  for (let i = 0; i < T.length; i++) {
    const t = T[i], dx = x - t.ax, dz = z - t.az, u = dx * t.ux + dz * t.uz; if (u < -2 || u > t.len + 2) continue;
    if (Math.abs(dx * t.uz - dz * t.ux) < t.r) return t;
  }
  return null;
}
function setupWorld() {
  const M = MAPX;
  const b = M.bounds && isFinite(M.bounds.minX) ? M.bounds : { minX: -1900, maxX: 1900, minZ: -1900, maxZ: 1900 };
  W.bounds = b;
  // the v5 world is a 360-degree cone: summit at the centre, downhill radially outward
  W.center = M.center && isFinite(M.center.x) && isFinite(M.center.z) ? { x: +M.center.x, z: +M.center.z } : { x: (b.minX + b.maxX) / 2, z: (b.minZ + b.maxZ) / 2 };
  W.edgeR = Math.min(W.center.x - b.minX, b.maxX - W.center.x, W.center.z - b.minZ, b.maxZ - W.center.z) - 25; // soft circular boundary
  const asp = (b.maxX - b.minX) / (b.maxZ - b.minZ); W.round = !!(M.center || M.baseRadius) || (asp > 0.77 && asp < 1.3);
  W.baseR = isFinite(M.baseRadius) && M.baseRadius > 100 ? +M.baseRadius : W.edgeR * 0.84;
  const hf = typeof M.height === 'function' ? M.height.bind(M) : (x, z) => Math.max(20, 1100 * (b.maxX - b.minX) / 3800 * (1 - Math.hypot(x - W.center.x, z - W.center.z) / ((b.maxX - b.minX) * 0.42)));
  W.height = (x, z) => {
    x = x < b.minX ? b.minX : x > b.maxX ? b.maxX : x; z = z < b.minZ ? b.minZ : z > b.maxZ ? b.maxZ : z;
    const h = hf(x, z); return h === h ? h : 0;
  };
  const fdNormal = (x, z, o) => { const e = 1.2; return o.set(W.height(x - e, z) - W.height(x + e, z), 2 * e, W.height(x, z - e) - W.height(x, z + e)).normalize(); };
  if (typeof M.normal === 'function') {
    W.normal = (x, z, o) => { const r = M.normal(x, z, o); if (r && r !== o && r.isVector3) o.copy(r); if (!(o.y > 0.05) || o.x !== o.x) fdNormal(x, z, o); return o; };
  } else W.normal = fdNormal;
  W.surface = typeof M.surface === 'function' ? (x, z) => { const s = M.surface(x, z) | 0; return s >= 0 && s <= 6 ? s : 0; } : () => 0;
  W.districts = Array.isArray(M.districts) ? M.districts : [];
  W.districtAt = typeof M.districtAt === 'function' ? (x, z) => { try { return M.districtAt(x, z); } catch (e) { return null; } } : (x, z) => {
    let best = null, bd = 1e18; for (const d of W.districts) { const dd = (d.x - x) ** 2 + (d.z - z) ** 2; if (dd < bd) { bd = dd; best = d; } } return best;
  };
  W.spawns = (Array.isArray(M.spawns) && M.spawns.length ? M.spawns : []).filter(s => s && isFinite(s.x) && isFinite(s.z));
  if (!W.spawns.length) W.spawns = [{ id: 'top', name: 'Summit', x: W.center.x, z: W.center.z + 30 }];
  for (const s of W.spawns) if (!isFinite(s.heading)) s.heading = W.outward(s.x, s.z);
  W.trails = (Array.isArray(M.trails) ? M.trails : []).filter(t => t && Array.isArray(t.points) && t.points.length >= 2);
  W.events = (Array.isArray(M.events) ? M.events : []).filter(e => e && e.start && isFinite(e.start.x) && isFinite(e.start.z) && ['race', 'trick', 'bigair', 'slalom'].includes(e.type));
  W.colliders = Array.isArray(M.colliders) ? M.colliders : [];
  if (typeof M.nearColliders === 'function') W.near = (x, z, r) => M.nearColliders(x, z, r) || [];
  else { // own spatial hash
    const cell = 32, grid = new Map();
    for (const c of W.colliders) { const k = Math.floor(c.x / cell) + ',' + Math.floor(c.z / cell); if (!grid.has(k)) grid.set(k, []); grid.get(k).push(c); }
    const out = [];
    W.near = (x, z, r) => {
      out.length = 0; const x0 = Math.floor((x - r - 4) / cell), x1 = Math.floor((x + r + 4) / cell), z0 = Math.floor((z - r - 4) / cell), z1 = Math.floor((z + r + 4) / cell);
      for (let i = x0; i <= x1; i++) for (let j = z0; j <= z1; j++) { const a = grid.get(i + ',' + j); if (a) for (const c of a) out.push(c); }
      return out;
    };
  }
  W.rails = buildRails(M);
  W.walls = buildWalls(M); W.spines = []; W.banks = []; W.wallBanks = [];
  W.tunnels = buildTunnels(M);
  W.rings = (Array.isArray(M.rings) ? M.rings : []).filter(r => isFinite(r.x) && isFinite(r.z)).map(r => ({ x: r.x, y: isFinite(r.y) ? r.y : W.height(r.x, r.z) + 4, z: r.z, t: -99, name: r.name || '', big: !!(r.big || r.mega), heading: isFinite(r.heading) ? r.heading : null }));
  W.boostPads = (Array.isArray(M.boostPads) ? M.boostPads : []).filter(p => isFinite(p.x) && isFinite(p.z)).map(p => ({ x: p.x, z: p.z, heading: p.heading || 0, t: -99 }));
  const span = Math.max(b.maxX - b.minX, b.maxZ - b.minZ);
  W.toMinimap = typeof M.toMinimap === 'function' ? (x, z, w, h) => M.toMinimap(x, z, w, h) : (x, z, w, h) => { const S = Math.min(w, h) / span; return [w / 2 + (x - (b.minX + b.maxX) / 2) * S, h / 2 + (z - (b.minZ + b.maxZ) / 2) * S]; };
  W.minimap = (ctx, w, h) => {
    if (typeof M.minimap === 'function') { try { M.minimap(ctx, w, h); return; } catch (e) { console.warn('MAP.minimap failed', e); } }
    ctx.fillStyle = '#DCE9F4'; ctx.fillRect(0, 0, w, h);
    const c = W.toMinimap(W.center.x, W.center.z, w, h), S = Math.min(w, h) / span;
    for (let i = 6; i >= 1; i--) { ctx.beginPath(); ctx.arc(c[0], c[1], W.baseR * S * i / 6, 0, TAU); ctx.fillStyle = i % 2 ? '#FFFFFF' : '#EEF4FA'; ctx.fill(); }
    ctx.strokeStyle = C.deep; ctx.lineWidth = Math.max(2, w / 120);
    for (const t of W.trails) { ctx.beginPath(); t.points.forEach((q, i) => { const p = W.toMinimap(q[0], q[1], w, h); i ? ctx.lineTo(p[0], p[1]) : ctx.moveTo(p[0], p[1]); }); ctx.stroke(); }
  };
  W.lights = Array.isArray(M.lights) ? M.lights : [];
  // mega kickers (optional MAP extra): used to aim big launches into the landing's sweet spot
  let mk = null; try { mk = typeof M.megaKickers === 'function' ? M.megaKickers() : M.megaKickers; } catch (e) { }
  W.megas = (Array.isArray(mk) ? mk : []).filter(m => m && isFinite(m.x) && isFinite(m.z) && isFinite(m.heading)).map(m => ({
    name: m.name || 'Mega', x: +m.x, z: +m.z, hx: Math.sin(m.heading), hz: Math.cos(m.heading), lipY: isFinite(m.lipY) ? +m.lipY : null,
    table: +m.table || +m.gap || 45, landLength: +m.landLength || 110, width: +m.width || 28,
    lipAngle: isFinite(+m.lipAngle) ? +m.lipAngle : 24, lipHeight: +m.lipHeight || +m.lipH || 8, designSpeed: +m.designSpeed || 0 }));
  // kicker lips (optional MAP extra): the only places besides cliffs, drops and pipe walls where you leave the snow
  let sp = null; try { sp = typeof M.setPieces === 'function' ? M.setPieces() : M.setPieces; } catch (e) { }
  // v8: SSX-style features. Hips, spines, step-ups and gap jumps are launch lips too (the type is kept for trick names)
  const LIP_TYPES = ['kicker', 'mega', 'hip', 'step', 'stepup', 'gap', 'table', 'launch', 'drop'];
  const spl = (Array.isArray(sp) ? sp : []).filter(f => f && isFinite(f.x) && isFinite(f.z));
  W.lips = spl.filter(f => LIP_TYPES.includes(f.type) && isFinite(f.heading))
    .map(f => ({ x: +f.x, z: +f.z, hx: Math.sin(f.heading), hz: Math.cos(f.heading), hw: (+f.width || +f.w || (f.type === 'mega' ? 30 : 22)) * 0.5 + 3, mega: f.type === 'mega', type: f.hip || /\bhip\b/i.test(f.name || '') ? 'hip' : f.type, name: f.name || '' }));
  // spines (a ridge down the middle of a run: hop it from one lane to the other) and banks (wall rides, berms, tunnel walls)
  W.spines = spl.filter(f => f.type === 'spine' && isFinite(f.heading)).map(f => ({ x: +f.x, z: +f.z, hx: Math.sin(f.heading), hz: Math.cos(f.heading), len: +f.length || +f.len || 60, name: f.name || 'Spine' }));
  W.banks = spl.filter(f => f.type === 'bank').map(f => ({ x: +f.x, z: +f.z, name: f.name || '', berm: /berm/i.test(f.name || '') || f.berm, tunnel: !!f.tunnel }));
  W.wallBanks = W.banks.filter(b => !b.berm);
  if (!W.tunnels.length) for (const f of spl) if (f.type === 'bank' && f.tunnel && isFinite(f.heading)) { // snow-shed tunnels: a covered stretch of trail
    const L = +f.length || +f.len || 95, hx = Math.sin(f.heading), hz = Math.cos(f.heading);
    W.tunnels.push({ ax: f.x - hx * L / 2, az: f.z - hz * L / 2, ux: hx, uz: hz, len: L, r: (+f.width || 18) / 2 + 1, h: +f.H || 8, mx: f.x, mz: f.z });
  }
  for (const m of W.megas) if (!W.lips.some(l => Math.abs(l.x - m.x) < 3 && Math.abs(l.z - m.z) < 3)) W.lips.push({ x: m.x, z: m.z, hx: m.hx, hz: m.hz, hw: m.width * 0.5 + 3, mega: true });
  // height of the base ring (for "near the bottom" checks)
  let sum = 0; for (let i = 0; i < 16; i++) { const a = i / 16 * TAU; sum += W.height(W.center.x + Math.sin(a) * W.baseR, W.center.z + Math.cos(a) * W.baseR); }
  W.baseY = sum / 16;
  W.topY = W.height(W.center.x, W.center.z);
  W.scale = clamp(W.baseR / 1600, 0.5, 4); // 1 = the v5 cone, 2 = the v6 double-size mountain
  W.span = Math.max(b.maxX - b.minX, b.maxZ - b.minZ);
  try { megaPrep(); } catch (e) { console.warn('megaPrep', e); }
}
const _edge = { d: 0, nx: 0, nz: 0 };
W.edge = (x, z) => { // distance inside the play area + inward unit normal
  const b = W.bounds, c = W.center;
  if (W.round) { const dx = x - c.x, dz = z - c.z, r = Math.hypot(dx, dz) || 1; _edge.d = W.edgeR - r; _edge.nx = -dx / r; _edge.nz = -dz / r; return _edge; }
  const m = 25, dl = x - b.minX - m, dr = b.maxX - m - x, dt = z - b.minZ - m, db = b.maxZ - m - z; let d = dl; _edge.nx = 1; _edge.nz = 0;
  if (dr < d) { d = dr; _edge.nx = -1; _edge.nz = 0; } if (dt < d) { d = dt; _edge.nx = 0; _edge.nz = 1; } if (db < d) { d = db; _edge.nx = 0; _edge.nz = -1; }
  _edge.d = d; return _edge;
};
W.radius = (x, z) => Math.hypot(x - (W.center ? W.center.x : 0), z - (W.center ? W.center.z : 0));
W.outward = (x, z) => { const dx = x - (W.center ? W.center.x : 0), dz = z - (W.center ? W.center.z : 0); return dx * dx + dz * dz > 1 ? Math.atan2(dx, dz) : 0; };

// ---------------------------------------------------------------- characters
const DEFAULT_CHARS = [
  { name: 'Kit', blurb: 'Fast and fearless.', stats: { speed: 4, tricks: 3, air: 3 } },
  { name: 'Juno', blurb: 'Park rat. Spins for days.', stats: { speed: 3, tricks: 5, air: 3 } },
  { name: 'Moss', blurb: 'Big mountain, big lines.', stats: { speed: 3, tricks: 2, air: 5 } },
  { name: 'Rival 1', stats: { speed: 3, tricks: 3, air: 3 } }, { name: 'Rival 2', stats: { speed: 3, tricks: 3, air: 3 } }, { name: 'Rival 3', stats: { speed: 3, tricks: 3, air: 3 } },
  { name: 'Rival 4', stats: { speed: 3, tricks: 3, air: 3 } }, { name: 'Rival 5', stats: { speed: 3, tricks: 3, air: 3 } }, { name: 'Rival 6', stats: { speed: 3, tricks: 3, air: 3 } },
];
let CHARS = DEFAULT_CHARS, PLAYER_IDX = [0, 1, 2], RIVAL_IDX = [3, 4, 5, 6, 7, 8];
function setupChars() {
  CHARS = Array.isArray(ART.characters) && ART.characters.length ? ART.characters : DEFAULT_CHARS;
  const isRival = c => !!(c && (c.rival || c.isRival || c.role === 'rival' || c.type === 'rival'));
  if (CHARS.some(c => c && typeof c.player === 'boolean')) {
    PLAYER_IDX = []; RIVAL_IDX = [];
    CHARS.forEach((c, i) => (c && c.player ? PLAYER_IDX : RIVAL_IDX).push(i));
  } else if (isFinite(+ART.playerCount) && +ART.playerCount > 0 && +ART.playerCount < CHARS.length) {
    const nP = +ART.playerCount | 0; PLAYER_IDX = []; RIVAL_IDX = [];
    CHARS.forEach((c, i) => (i < nP ? PLAYER_IDX : RIVAL_IDX).push(i));
  } else if (CHARS.some(isRival)) {
    PLAYER_IDX = []; RIVAL_IDX = [];
    CHARS.forEach((c, i) => (isRival(c) ? RIVAL_IDX : PLAYER_IDX).push(i));
  } else {
    const nP = Math.max(Math.min(3, CHARS.length), CHARS.length - 6);
    PLAYER_IDX = []; RIVAL_IDX = [];
    CHARS.forEach((c, i) => (i < nP ? PLAYER_IDX : RIVAL_IDX).push(i));
  }
  if (!PLAYER_IDX.length) PLAYER_IDX = [0];
  if (!RIVAL_IDX.length) RIVAL_IDX = PLAYER_IDX.slice();
  if (!PLAYER_IDX.includes(save.rider)) save.rider = PLAYER_IDX[0];
}
const stat = (ci, k) => { const s = CHARS[ci] && CHARS[ci].stats; const v = s && +s[k]; return v >= 1 && v <= 5 ? v : 3; };

// ---------------------------------------------------------------- routes (resampled polylines for AI / progress)
function catmull(p0, p1, p2, p3, t) {
  const t2 = t * t, t3 = t2 * t;
  return 0.5 * ((2 * p1) + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t2 + (-p0 + 3 * p1 - 3 * p2 + p3) * t3);
}
function makeRoute(points, width, step = 3) {
  // points: [[x,z],...]; returns uniformly-resampled route
  const pts = [];
  for (const p of points) { const last = pts[pts.length - 1]; if (!last || Math.hypot(p[0] - last[0], p[1] - last[1]) > 0.5) pts.push([p[0], p[1]]); }
  if (pts.length < 2) pts.push([pts[0][0], pts[0][1] + 50]);
  const dense = [];
  for (let i = 0; i < pts.length - 1; i++) {
    const p0 = pts[Math.max(0, i - 1)], p1 = pts[i], p2 = pts[i + 1], p3 = pts[Math.min(pts.length - 1, i + 2)];
    const segLen = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]); const n = Math.max(2, Math.ceil(segLen / 1.5));
    for (let k = 0; k < n; k++) { const t = k / n; dense.push(catmull(p0[0], p1[0], p2[0], p3[0], t), catmull(p0[1], p1[1], p2[1], p3[1], t)); }
  }
  dense.push(pts[pts.length - 1][0], pts[pts.length - 1][1]);
  const out = [dense[0], dense[1]]; let acc = 0;
  for (let i = 2; i < dense.length; i += 2) {
    let ax = dense[i - 2], az = dense[i - 1]; const bx = dense[i], bz = dense[i + 1];
    let d = Math.hypot(bx - ax, bz - az);
    while (acc + d >= step) { const t = (step - acc) / d; ax = ax + (bx - ax) * t; az = az + (bz - az) * t; out.push(ax, az); d = Math.hypot(bx - ax, bz - az); acc = 0; }
    acc += d;
  }
  const n = out.length / 2;
  const xs = new Float32Array(n), zs = new Float32Array(n), tx = new Float32Array(n), tz = new Float32Array(n);
  for (let i = 0; i < n; i++) { xs[i] = out[i * 2]; zs[i] = out[i * 2 + 1]; }
  for (let i = 0; i < n; i++) {
    const a = Math.max(0, i - 2), bI = Math.min(n - 1, i + 2); let dx = xs[bI] - xs[a], dz = zs[bI] - zs[a]; const l = Math.hypot(dx, dz) || 1; tx[i] = dx / l; tz[i] = dz / l;
  }
  return { xs, zs, tx, tz, n, step, length: (n - 1) * step, width: width || 30 };
}
function routeAt(r, s, out) { // out = {x,z,tx,tz}
  const f = clamp(s / r.step, 0, r.n - 1.001); const i = f | 0, t = f - i;
  out.x = r.xs[i] + (r.xs[i + 1] - r.xs[i]) * t; out.z = r.zs[i] + (r.zs[i + 1] - r.zs[i]) * t;
  let tx = r.tx[i] + (r.tx[i + 1] - r.tx[i]) * t, tz = r.tz[i] + (r.tz[i + 1] - r.tz[i]) * t; const l = Math.hypot(tx, tz) || 1;
  out.tx = tx / l; out.tz = tz / l; return out;
}
function routeProject(r, x, z, hint, win) { // returns s (distance along) and sets r._lat (signed lateral) r._d
  let best = -1, bd = 1e18;
  const i0 = hint == null ? 0 : Math.max(0, Math.floor(hint / r.step) - win), i1 = hint == null ? r.n - 1 : Math.min(r.n - 1, Math.floor(hint / r.step) + win);
  for (let i = i0; i <= i1; i++) { const dx = x - r.xs[i], dz = z - r.zs[i]; const d = dx * dx + dz * dz; if (d < bd) { bd = d; best = i; } }
  const dx = x - r.xs[best], dz = z - r.zs[best];
  const along = dx * r.tx[best] + dz * r.tz[best];
  r._lat = dx * r.tz[best] - dz * r.tx[best];
  r._d = Math.sqrt(bd);
  return clamp(best * r.step + along, 0, r.length);
}
function trailById(id) { return W.trails.find(t => t.id === id) || null; }
function nearestIdx(points, x, z) { let bi = 0, bd = 1e18; points.forEach((p, i) => { const d = (p[0] - x) ** 2 + (p[1] - z) ** 2; if (d < bd) { bd = d; bi = i; } }); return [bi, Math.sqrt(bd)]; }
function longestTrail() { let best = null, bl = 0; for (const t of W.trails) { let l = 0; for (let i = 1; i < t.points.length; i++) l += Math.hypot(t.points[i][0] - t.points[i - 1][0], t.points[i][1] - t.points[i - 1][1]); if (l > bl) { bl = l; best = t; } } return best; }
function eventRoutePoints(ev) {
  const s = ev.start, f = ev.finish;
  const t = trailById(ev.trail) || (() => { let best = null, bd = 1e18; for (const tr of W.trails) { const [, d] = nearestIdx(tr.points, s.x, s.z); if (d < bd) { bd = d; best = tr; } } return bd < 200 ? best : null; })();
  const pts = [[s.x, s.z]];
  if (t) {
    let [i0] = nearestIdx(t.points, s.x, s.z);
    let i1 = t.points.length - 1; if (f) i1 = nearestIdx(t.points, f.x, f.z)[0];
    if (i1 < i0) i1 = t.points.length - 1;
    // skip a first point that is behind the start
    const hx = Math.sin(s.heading || 0), hz = Math.cos(s.heading || 0);
    for (let i = i0; i <= i1; i++) {
      const p = t.points[i]; const dx = p[0] - s.x, dz = p[1] - s.z;
      if (i === i0 && dx * hx + dz * hz < 3 && i0 < i1) continue;
      pts.push([p[0], p[1]]);
    }
  }
  if (f) { const l = pts[pts.length - 1]; if (Math.hypot(l[0] - f.x, l[1] - f.z) > 4) pts.push([f.x, f.z]); }
  if (pts.length < 2) { const h = s.heading || 0; pts.push([s.x + Math.sin(h) * 600, s.z + Math.cos(h) * 600]); }
  return { pts, width: t ? t.width || 30 : 30 };
}
function chainPeakToBase() {
  // cone world: chain trails that keep dropping (by height) from the summit spawn to the base ring
  const sp = W.spawns[0];
  const used = new Set(); const pts = [[sp.x, sp.z]]; let width = 40;
  let cur = [sp.x, sp.z];
  const hAt = p => W.height(p[0], p[1]);
  for (let guard = 0; guard < 20; guard++) {
    let best = null, bi = 0, bd = 1e18;
    const curH = hAt(cur);
    for (const t of W.trails) {
      if (used.has(t)) continue; const [i, d] = nearestIdx(t.points, cur[0], cur[1]);
      if (i >= t.points.length - 2) continue;
      const remain = curH - hAt(t.points[t.points.length - 1]);
      if (remain < 60 * W.scale) continue;
      const score = d - remain * 0.25; if (d < 260 * W.scale && score < bd) { bd = score; best = t; bi = i; }
    }
    if (!best) break; used.add(best); width = Math.min(width, best.width || 40);
    let lastH = curH;
    for (let i = bi + 1; i < best.points.length; i++) { const p = best.points[i]; const h = hAt(p); if (h < lastH + 25) { pts.push([p[0], p[1]]); lastH = Math.min(lastH, h); } }
    cur = pts[pts.length - 1];
    if (W.radius(cur[0], cur[1]) > W.baseR * 0.9) break;
  }
  if (pts.length < 3) { // no trails: run straight out along the fall line
    const a = W.outward(sp.x, sp.z) || sp.heading || 0;
    for (let r = W.radius(sp.x, sp.z) + 60; r < W.baseR; r += 60) pts.push([W.center.x + Math.sin(a) * r, W.center.z + Math.cos(a) * r]);
    cur = pts[pts.length - 1];
  }
  const baseD = W.districts.find(d => d.id === 'base');
  if (baseD && hAt([baseD.x, baseD.z]) < hAt(cur) - 10 && Math.hypot(cur[0] - baseD.x, cur[1] - baseD.z) < 500 * W.scale && Math.hypot(cur[0] - baseD.x, cur[1] - baseD.z) > 60) pts.push([baseD.x, baseD.z]);
  else if (W.radius(cur[0], cur[1]) < W.baseR * 0.85) { const a = W.outward(cur[0], cur[1]); pts.push([W.center.x + Math.sin(a) * W.baseR * 0.95, W.center.z + Math.cos(a) * W.baseR * 0.95]); }
  return { pts, width: Math.max(20, width), finish: { x: pts[pts.length - 1][0], z: pts[pts.length - 1][1], r: 30 } };
}

// ---------------------------------------------------------------- AUDIO: SFX (WebAudio) + bridge to window.MUSIC (music.js)
// v6: the soundtrack lives in music.js (window.MUSIC). The game keeps only its own SFX bus and ride loops.
const Music = (() => {
  const M = () => { const m = window.MUSIC; return m && typeof m === 'object' ? m : null; };
  const warned = {};
  let inited = false, cur = null, want = 'menu', air = false, lastI = -1, iT = 0, hiddenPause = false, announces = false, lastToast = '';
  // v9 RADIO: music.js plays stations (rock / house / rap / country...) song after song. Everything here is
  // feature-detected: an older music.js without stations still works (district songs, plain toast).
  function stationInfo(id) { const m = M(); const list = m && Array.isArray(m.stations) ? m.stations : []; return list.find(s => s && s.id === (id == null ? m.station : id)) || null; }
  function nowPlaying(tr) {
    if (!tr || !tr.title) return;
    const st = stationInfo(tr.station != null ? tr.station : undefined);
    const key = tr.title + '|' + (tr.artist || '') + '|' + (st ? st.id : ''); if (key === lastToast) return; lastToast = key;
    try { UI.nowPlaying({ title: tr.title, artist: tr.artist || '', station: st ? stationName(st) : (tr.stationName || ''), freq: st ? st.freq : (tr.freq || '') }); } catch (e) { }
  }
  function stations() { const m = M(); return m && Array.isArray(m.stations) ? m.stations.filter(s => s && s.id) : []; }
  function station() { const m = M(); return m && m.station != null ? m.station : (SET.station || null); }
  function setStation(id) { SET.station = id; persist(); if (!inited) return; const m = M(); if (m && m.station === id) return; call('setStation', id); }
  function next() { if (inited) call('next'); }
  function cycleStation(d) { const l = stations(); if (!l.length) return null; const i = l.findIndex(s => s.id === station()); const n = l[((i < 0 ? 0 : i) + (d || 1) + l.length) % l.length]; setStation(n.id); return n; }
  const radio = () => stations().length > 0;
  function call(fn, ...a) {
    const m = M(); if (!m || typeof m[fn] !== 'function') return undefined;
    try { return m[fn](...a); } catch (e) { if (!warned[fn]) { warned[fn] = 1; console.warn('MUSIC.' + fn + ' failed', e); } }
    return undefined;
  }
  function init() { // from a user gesture
    if (inited) { const m = M(); if (m && m.ctx && m.ctx.state === 'suspended') { try { m.ctx.resume(); } catch (e) { } } return; }
    if (!M()) return;
    inited = true;
    const m = M();
    if ('onTrack' in m) { announces = true; try { m.onTrack = nowPlaying; } catch (e) { announces = false; } } // music.js says when a song really starts
    call('init'); call('setVolume', SET.music); call('setNight', !!SET.night);
    if (SET.station && stations().some(s => s.id === SET.station) && m.station !== SET.station) call('setStation', SET.station); // the saved station
    const w = want; cur = null; play(w);
  }
  function trackInfo(id, res) {
    if (res && typeof res === 'object' && res.title) return res;
    const m = M(); const list = m && Array.isArray(m.tracks) ? m.tracks : [];
    return list.find(t => t && t.id === id) || null;
  }
  function play(id, quiet) {
    id = id || 'menu'; want = id;
    if (!inited || id === cur) return;
    cur = id;
    const res = call('play', id);
    if (!quiet && !announces && id !== 'results') nowPlaying(trackInfo(id, res));
  }
  function setIntensity(k, dt) {
    iT -= dt; if (!inited || iT > 0) return; iT = 0.12;
    if (Math.abs(k - lastI) < 0.025) return; lastI = k; call('setIntensity', k);
  }
  function setAir(on) { on = !!on; if (on === air || !inited) return; air = on; call('setAir', on); }
  function hit(kind, amt) { if (inited) call('hit', kind, amt); }
  function setNight(on) { if (inited) call('setNight', !!on); }
  function setVolume(v) { if (inited) call('setVolume', v); }
  function onHidden(h) {
    if (!inited) return;
    if (h) { hiddenPause = true; call('pause'); } else if (hiddenPause) { hiddenPause = false; call('resume'); }
  }
  return { init, play, setIntensity, setAir, hit, setNight, setVolume, onHidden, stations, station, setStation, next, cycleStation, stationInfo, get radio() { return radio(); }, get ctx() { const m = M(); return inited && m && m.ctx ? m.ctx : null; }, get present() { return !!M(); }, get inited() { return inited; }, get cur() { return cur; } };
})();

const Sound = (() => {
  let ctx = null, master, comp, sfxBus, noiseBuf, started = false;
  let muted = false, errs = 0, lastErr = '';
  const mtof = m => 440 * Math.pow(2, (m - 69) / 12);
  function start() {
    Music.init(); // music.js needs the same user gesture
    if (started) { if (ctx && ctx.state === 'suspended') { try { ctx.resume(); } catch (e) { } } return; }
    // share the music AudioContext when there is one (one context is kinder to iOS)
    let shared = Music.ctx;
    if (shared && typeof shared.createGain !== 'function') shared = null;
    if (shared) ctx = shared;
    else {
      const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
      try { ctx = new AC(); } catch (e) { return; }
    }
    started = true;
    try {
      comp = ctx.createDynamicsCompressor(); comp.threshold.value = -14; comp.ratio.value = 4; comp.attack.value = 0.004; comp.release.value = 0.2;
      master = ctx.createGain(); master.gain.value = muted ? 0 : 0.9;
      master.connect(comp); comp.connect(ctx.destination);
      sfxBus = ctx.createGain(); sfxBus.gain.value = 0.7 * SET.sfx * SET.sfx; sfxBus.connect(master);
      noiseBuf = ctx.createBuffer(1, ctx.sampleRate * 2, ctx.sampleRate);
      const nd = noiseBuf.getChannelData(0); const nr = mulberry32(99); for (let i = 0; i < nd.length; i++) nd[i] = nr() * 2 - 1;
      makeLoops();
    } catch (e) { errs++; lastErr = String(e && e.stack || e); }
    if (ctx.state === 'suspended') { try { ctx.resume(); } catch (e) { } }
  }
  function setMuted(m) { muted = !!m; if (master) master.gain.setTargetAtTime(muted ? 0 : 0.9, ctx.currentTime, 0.05); }
  function setVolumes() {
    Music.setVolume(SET.music);
    if (!ctx || !sfxBus) return; sfxBus.gain.setTargetAtTime(0.7 * SET.sfx * SET.sfx, ctx.currentTime, 0.05);
  }
  // ---- primitives
  function gainEnv(t, a, peak, d, dest) { const g = ctx.createGain(); g.gain.setValueAtTime(0.0001, t); g.gain.linearRampToValueAtTime(peak, t + a); g.gain.exponentialRampToValueAtTime(0.0001, t + a + d); g.connect(dest); return g; }
  function tone(type, f, t, a, d, vol, dest, detune) { const o = ctx.createOscillator(); o.type = type; o.frequency.setValueAtTime(f, t); if (detune) o.detune.value = detune; const g = gainEnv(t, a, vol, d, dest); o.connect(g); o.start(t); o.stop(t + a + d + 0.05); return o; }
  function noise(t, a, d, vol, ftype, freq, q, dest) { const s = ctx.createBufferSource(); s.buffer = noiseBuf; const f = ctx.createBiquadFilter(); f.type = ftype; f.frequency.value = freq; f.Q.value = q || 0.7; const g = gainEnv(t, a, vol, d, dest); s.connect(f); f.connect(g); s.start(t, Math.random() * 1.5); s.stop(t + a + d + 0.05); return f; }
  // ---- continuous ride sounds
  let L = null;
  function makeLoops() {
    const mk = (type, freq, q) => { const s = ctx.createBufferSource(); s.buffer = noiseBuf; s.loop = true; const f = ctx.createBiquadFilter(); f.type = type; f.frequency.value = freq; f.Q.value = q; const g = ctx.createGain(); g.gain.value = 0; s.connect(f); f.connect(g); g.connect(sfxBus); s.start(); return { f, g }; };
    L = { carve: mk('bandpass', 1200, 0.9), wind: mk('lowpass', 500, 0.5), roll: mk('lowpass', 250, 1) };
    const gg = ctx.createGain(); gg.gain.value = 0; const bp = ctx.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 2200; bp.Q.value = 5; bp.connect(gg); gg.connect(sfxBus);
    for (const fq of [230, 347, 811]) { const o = ctx.createOscillator(); o.type = 'sawtooth'; o.frequency.value = fq; o.connect(bp); o.start(); }
    L.grind = { g: gg, f: bp };
  }
  function setRide(speed, carve, grounded, surface, grinding, active, kind, burn) { // burn: boosting, so the world drops away to wind
    if (!ctx || !L) return; const t = ctx.currentTime, k = 0.06;
    const sp = clamp(speed / 42, 0, 1.3);
    const on = active ? 1 : 0, sled = kind === 'sled', ski = kind === 'ski';
    L.carve.g.gain.setTargetAtTime(on * (grounded && !grinding ? (0.05 + sp * 0.22) * (sled ? 0.7 + carve * 0.5 : 0.5 + carve * 0.9) * (burn ? 0.45 : 1) : 0), t, k);
    L.carve.f.frequency.setTargetAtTime((surface === 1 ? 700 : surface === 2 ? 3200 : surface === 3 ? 500 : surface === 4 ? 300 : 1500 + carve * 900) * (ski ? 1.25 : sled ? 0.7 : 1), t, k);
    L.carve.f.Q.value = surface === 2 ? 3 : 0.9;
    L.roll.g.gain.setTargetAtTime(on * (grounded ? sp * (surface === 3 || surface === 4 || surface === 5 ? 0.5 : sled ? 0.25 : 0.12) : 0), t, k);
    L.wind.g.gain.setTargetAtTime(on * (sp * sp * (grounded ? 0.18 : 0.3) * (burn ? 1.7 : 1)), t, 0.15);
    L.wind.f.frequency.setTargetAtTime(300 + sp * 1400, t, 0.15);
    L.grind.g.gain.setTargetAtTime(on * (grinding ? 0.16 : 0), t, 0.03);
    L.grind.f.frequency.setTargetAtTime(1800 + speed * 30, t, 0.05);
  }
  // ---- one-shots
  const ok = () => !!(ctx && sfxBus);
  function whoosh(t, up, vol) { const f = noise(t, 0.04, 0.45, vol || 0.3, 'bandpass', up ? 500 : 2600, 1.4, sfxBus); f.frequency.exponentialRampToValueAtTime(up ? 3200 : 300, t + 0.4); }
  function stab(t, notes, vol, len) { // short power-chord stab (distorted-ish saws through a lowpass)
    const fl = ctx.createBiquadFilter(); fl.type = 'lowpass'; fl.frequency.value = 2400; fl.Q.value = 1.5; fl.connect(sfxBus);
    for (const m of notes) { tone('sawtooth', mtof(m), t, 0.004, len, vol, fl, -9); tone('square', mtof(m), t, 0.004, len, vol * 0.7, fl, 8); }
  }
  const sfx = {
    clank(box) { if (!ok()) return; const t = ctx.currentTime; if (box) { noise(t, 0.001, 0.12, 0.35, 'bandpass', 900, 2, sfxBus); tone('triangle', 140, t, 0.001, 0.12, 0.3, sfxBus); } else { [1250, 1870, 2630].forEach((f, i) => tone('triangle', f, t, 0.001, 0.25 - i * 0.05, 0.08, sfxBus)); noise(t, 0.001, 0.05, 0.3, 'highpass', 3000, 0.7, sfxBus); } },
    whoosh(up) { if (!ok()) return; whoosh(ctx.currentTime, up !== false, 0.14); },
    tick() { if (!ok()) return; const t = ctx.currentTime; tone('square', 1900, t, 0.001, 0.025, 0.06, sfxBus); noise(t, 0.001, 0.02, 0.12, 'highpass', 4000, 0.7, sfxBus); },
    spray() { if (!ok()) return; const t = ctx.currentTime; noise(t, 0.01, 0.22, 0.18, 'highpass', 2500, 0.8, sfxBus); noise(t + 0.08, 0.01, 0.16, 0.12, 'highpass', 3200, 0.8, sfxBus); },
    click() { if (!ok()) return; const t = ctx.currentTime; tone('sine', 880, t, 0.001, 0.07, 0.35, sfxBus); tone('triangle', 1760, t, 0.001, 0.03, 0.15, sfxBus); },
    back() { if (!ok()) return; const t = ctx.currentTime; tone('sine', 620, t, 0.001, 0.07, 0.3, sfxBus); tone('sine', 440, t + 0.06, 0.001, 0.08, 0.3, sfxBus); },
    pop(power) { if (!ok()) return; const t = ctx.currentTime; const o = tone('sine', 240, t, 0.002, 0.14, 0.4, sfxBus); o.frequency.exponentialRampToValueAtTime(520 + power * 400, t + 0.1); noise(t, 0.001, 0.08, 0.25, 'bandpass', 2400, 1, sfxBus); if (power > 0.8) whoosh(t + 0.03, true, 0.22); },
    land(q) { if (!ok()) return; const t = ctx.currentTime; const o = tone('sine', 120, t, 0.002, 0.2, 0.6, sfxBus); o.frequency.exponentialRampToValueAtTime(50, t + 0.15); noise(t, 0.002, q === 2 ? 0.35 : 0.18, q === 2 ? 0.5 : 0.3, 'lowpass', q === 2 ? 1800 : 1200, 0.7, sfxBus); if (q === 0) { tone('sine', 1320, t + 0.03, 0.001, 0.25, 0.12, sfxBus); tone('sine', 1760, t + 0.09, 0.001, 0.3, 0.1, sfxBus); } },
    trick(level) { if (!ok()) return; const t = ctx.currentTime; const base = 52 + Math.min(level, 6) * 2; stab(t, [base, base + 7, base + 12], 0.05, 0.16); stab(t + 0.11, [base + 5, base + 12, base + 17], 0.05, 0.22); },
    ring() { if (!ok()) return; const t = ctx.currentTime; [84, 88, 91, 96].forEach((m, i) => { tone('sine', mtof(m), t + i * 0.05, 0.001, 0.35, 0.16, sfxBus); tone('sine', mtof(m) * 2.76, t + i * 0.05, 0.001, 0.12, 0.04, sfxBus); }); },
    boost() { if (!ok()) return; const t = ctx.currentTime; const f = noise(t, 0.05, 0.7, 0.4, 'bandpass', 400, 2, sfxBus); f.frequency.exponentialRampToValueAtTime(4000, t + 0.5); [48, 55, 60].forEach((m, i) => tone('sawtooth', mtof(m), t + i * 0.03, 0.01, 0.4, 0.05, sfxBus)); },
    pad() { if (!ok()) return; const t = ctx.currentTime; const o = tone('square', 300, t, 0.005, 0.25, 0.12, sfxBus); o.frequency.exponentialRampToValueAtTime(1200, t + 0.25); },
    thud() { if (!ok()) return; const t = ctx.currentTime; noise(t, 0.001, 0.12, 0.7, 'lowpass', 1800, 0.7, sfxBus); const o = tone('sine', 150, t, 0.001, 0.22, 0.6, sfxBus); o.frequency.exponentialRampToValueAtTime(45, t + 0.2); },
    smack() { if (!ok()) return; const t = ctx.currentTime; sfx.thud(); noise(t, 0.001, 0.05, 0.5, 'highpass', 3000, 0.7, sfxBus); whoosh(t + 0.02, false, 0.25); },
    bonk() { if (!ok()) return; const t = ctx.currentTime; const o = tone('square', 180, t, 0.001, 0.15, 0.25, sfxBus); o.frequency.exponentialRampToValueAtTime(90, t + 0.12); noise(t, 0.001, 0.08, 0.3, 'lowpass', 1200, 1, sfxBus); },
    wipe() { if (!ok()) return; const t = ctx.currentTime; whoosh(t, false, 0.3); noise(t, 0.01, 0.6, 0.5, 'lowpass', 900, 0.7, sfxBus); const o = tone('sine', 300, t + 0.05, 0.002, 0.3, 0.3, sfxBus); o.frequency.exponentialRampToValueAtTime(60, t + 0.32); },
    huge() { if (!ok()) return; const t = ctx.currentTime; const f = noise(t, 0.08, 0.9, 0.3, 'bandpass', 600, 1.5, sfxBus); f.frequency.exponentialRampToValueAtTime(3200, t + 0.8); stab(t + 0.05, [52, 59, 64], 0.06, 0.6); },
    count(final) { if (!ok()) return; const t = ctx.currentTime; tone('square', final ? 1046 : 523, t, 0.002, final ? 0.5 : 0.18, 0.18, sfxBus); if (final) tone('square', 1568, t, 0.002, 0.5, 0.1, sfxBus); },
    gate(good) { if (!ok()) return; const t = ctx.currentTime; if (good) { tone('triangle', 1175, t, 0.001, 0.12, 0.25, sfxBus); tone('triangle', 1568, t + 0.07, 0.001, 0.2, 0.25, sfxBus); } else { tone('sawtooth', 160, t, 0.005, 0.35, 0.2, sfxBus); } },
    banner() { if (!ok()) return; const t = ctx.currentTime; whoosh(t, true, 0.18); stab(t + 0.06, [50, 57, 62], 0.045, 0.2); },
    cheer(big) {
      if (!ok()) return; const t = ctx.currentTime;
      const f = noise(t, 0.4, big ? 3 : 1.6, big ? 0.35 : 0.22, 'bandpass', 1100, 0.6, sfxBus); f.frequency.linearRampToValueAtTime(1600, t + 1);
      const r = mulberry32((t * 1000) | 0);
      for (let i = 0; i < (big ? 40 : 18); i++) noise(t + r() * (big ? 2.4 : 1.2), 0.001, 0.03, 0.18, 'bandpass', 1500 + r() * 1500, 1.5, sfxBus);
      for (let i = 0; i < (big ? 4 : 2); i++) { const s = t + 0.2 + r() * 1.2, o = tone('sine', 900 + r() * 300, s, 0.05, 0.5, 0.05, sfxBus); o.frequency.linearRampToValueAtTime(1500 + r() * 400, s + 0.4); }
    },
    fanfare(medal) {
      if (!ok()) return; const t = ctx.currentTime + 0.05;
      if (Music.inited) return; // music.js plays its own win/lose stinger
      const seq = medal ? [[52, 59, 64], [55, 62, 67], [57, 64, 69], [64, 71, 76]] : [[52, 59, 64], [50, 57, 62], [47, 54, 59]];
      seq.forEach((c, i) => stab(t + i * 0.16, c, 0.05, i === seq.length - 1 ? 0.8 : 0.14));
    },
  };
  return { get errs() { return errs; }, get lastErr() { return lastErr; }, get ctxState() { return ctx ? ctx.state : 'none'; }, get sharedCtx() { return !!(ctx && ctx === Music.ctx); }, start, setMuted, setVolumes, get muted() { return muted; }, setRide, sfx, get started() { return started; } };
})();

// ---------------------------------------------------------------- game state
const G = {
  state: 'boot', mode: 'free', time: 0, sim: 0, loopPaused: false, ride: save.ride, charIdx: save.rider | 0,
  testMode: false, frame: 0, slowT: 0, slowEase: 0,
};
let renderer, scene, camera;

// ---------------------------------------------------------------- TILT STEERING (DeviceOrientationEvent)
// v6: tilt is the default. SET.tilt is the player's preference; Tilt.active is whether the phone is really steering.
// Permission is asked on the PLAY tap (iOS needs requestPermission() inside the tap, before anything async).
// If it's refused or no sensor data arrives (e.g. the sandboxed artifact viewer frame), touch steering just stays on and
// Settings shows a calm note. No toasts mid-ride.
const FRAMED = (() => { try { return window.top !== window.self; } catch (e) { return true; } })();
const Tilt = (() => {
  const T = { on: false, raw: 0, val: 0, steer: 0, got: false, lastEvt: 0, listening: false, sim: null, needCal: false, watch: 0, status: '', pending: false, asked: false };
  function screenAngle() {
    let a = 0;
    try { if (screen.orientation && typeof screen.orientation.angle === 'number') a = screen.orientation.angle; else if (typeof window.orientation === 'number') a = window.orientation; } catch (e) { }
    return ((a % 360) + 360) % 360;
  }
  function onEvt(e) {
    if (e.gamma == null && e.beta == null) return;
    const g = +e.gamma || 0, b = +e.beta || 0, a = screenAngle();
    // left/right tilt relative to the screen as the player holds it
    T.raw = a === 90 ? b : a === 270 ? -b : a === 180 ? -g : g;
    const now = performance.now();
    if (T.got && T.sim == null) T.val = euro(T.raw, Math.max(0.001, (now - (T.lastEvt || now - 16)) / 1000));
    if (!T.got) {
      T.got = true; T.val = T.raw; eu.x = T.raw; eu.dx = 0; T.status = ''; T.pending = false; clearTimeout(T.watch);
      if (T.needCal) { T.needCal = false; if (Math.abs(T.raw) < 30) SET.neutral = T.raw; SET.cal = true; persist(); }
      if (T.onOk) { const f = T.onOk; T.onOk = null; try { f(); } catch (er) { } }
    }
    T.lastEvt = performance.now();
  }
  // v7 low-lag filter: a one-euro filter (Casiez et al.). Holding still it smooths hand tremor (~2.5 Hz cut-off);
  // as soon as the phone moves the cut-off opens right up, so a real tilt lands in 1-2 frames.
  const eu = { x: 0, dx: 0, minCut: 4, beta: 0.7, dCut: 6 };
  const alpha = (cut, dt) => { const tau = 1 / (2 * PI * cut); return 1 / (1 + tau / dt); };
  function euro(x, dt) {
    const dx = (x - eu.x) / dt;
    eu.dx += (dx - eu.dx) * alpha(eu.dCut, dt);
    eu.x += (x - eu.x) * alpha(eu.minCut + eu.beta * Math.abs(eu.dx), dt);
    return eu.x;
  }
  function listen() { if (T.listening) return; T.listening = true; window.addEventListener('deviceorientation', onEvt, true); }
  function unlisten() { if (!T.listening) return; T.listening = false; window.removeEventListener('deviceorientation', onEvt, true); }
  function fail(why, cb) {
    T.on = false; T.got = false; T.pending = false; unlisten(); clearTimeout(T.watch); T.steer = 0;
    T.status = why; // SET.tilt (the preference) stays as it is: on a normal web page it will just work next time
    if (cb) { try { cb(T.status); } catch (e) { } }
  }
  // MUST be called synchronously from inside a tap handler (iOS permission prompt)
  T.enable = (onFail, calibrate, onOk) => {
    T.asked = true; T.onOk = onOk || null;
    T.got = T.sim != null; T.needCal = calibrate === true || (calibrate !== false && !SET.cal);
    const go = () => {
      listen(); T.on = true; T.pending = !T.got;
      clearTimeout(T.watch);
      if (T.got) { T.status = ''; if (T.onOk) { const f = T.onOk; T.onOk = null; f(); } return; }
      T.watch = setTimeout(() => { if (!T.got && T.sim == null && T.on) fail(FRAMED ? 'blocked' : 'nosensor', onFail); }, 1600);
    };
    if (T.sim != null) { go(); return; } // simulated tilt (tests)
    const DOE = window.DeviceOrientationEvent;
    if (!DOE) { fail(FRAMED ? 'blocked' : 'nosensor', onFail); return; }
    if (typeof DOE.requestPermission === 'function') {
      let p; T.pending = true;
      try { p = DOE.requestPermission(); } catch (e) { p = Promise.reject(e); }
      Promise.resolve(p).then(r => { if (r === 'granted') go(); else fail(FRAMED ? 'blocked' : 'denied', onFail); })
        .catch(() => fail(FRAMED ? 'blocked' : 'denied', onFail));
    } else go();
  };
  T.disable = () => { T.on = false; T.pending = false; T.status = ''; unlisten(); clearTimeout(T.watch); T.steer = 0; T.got = T.sim != null; };
  T.calibrate = () => { SET.neutral = T.sim != null ? T.sim : T.val; SET.cal = true; persist(); };
  T.setSim = g => { if (g == null) { T.sim = null; T.got = false; return; } if (T.sim == null) { eu.x = T.val = +g || 0; eu.dx = 0; } T.sim = +g || 0; T.got = true; T.lastEvt = performance.now(); if (T.needCal) { T.needCal = false; SET.neutral = 0; persist(); } };
  T.rate = () => performance.now() - T.lastEvt < 120 || T.sim != null ? eu.dx : 0; // degrees per second, smoothed
  // the phone is really steering (sensor data is flowing)
  Object.defineProperty(T, 'active', { get: () => T.on && T.got });
  T.note = () => {
    if (!SET.tilt) return '';
    if (T.status === 'blocked') return "Tilt isn't allowed in this viewer, so touch steering is on. It works when the game is opened on its own web page.";
    if (T.status === 'denied') return 'Motion access was not allowed, so touch steering is on. Turn the switch off and on to ask again.';
    if (T.status === 'nosensor') return 'No tilt sensor found here, so touch steering is on.';
    if (T.pending) return 'Waiting for the tilt sensor…';
    if (!T.on && !T.asked) return 'Tilt starts when you tap PLAY.';
    return '';
  };
  T.update = dt => {
    if (!T.active) { T.steer = 0; return 0; }
    // the newest sample, already filtered as it arrived (sim: filter once per frame). No second smoothing stage.
    if (T.sim != null) T.val = euro(T.sim, Math.max(0.001, dt));
    let d = T.val - SET.neutral; if (d > 180) d -= 360; if (d < -180) d += 360;
    // v13: quicker. The turn rate of the phone is fed forward (~55 ms), which cancels the sensor + filter + frame delay, so
    // the board answers while you are still tipping. The dead zone is tiny and small tilts count for much more; the
    // slider keeps its meaning, but its low end now asks for about 28 degrees at full lock instead of 41.
    d += clamp(T.rate() * 0.055, -7, 7);
    const dz = 0.7, full = 21.5 / Math.sqrt(SET.sens);
    const ad = Math.max(0, Math.abs(d) - dz);
    let v = clamp(ad / (full - dz), 0, 1); v = v * (0.86 + 0.14 * v);
    T.steer = Math.sign(d) * v;
    return T.steer;
  };
  return T;
})();

// ---------------------------------------------------------------- INPUT (one thumb + keyboard)
const IN = { down: false, pid: null, sx: 0, sy: 0, x: 0, y: 0, ax0: 0, ay0: 0, stillX: 0, stillY: 0, stillT: 0, downT: 0, press: false, release: false, boost: false, boostHeld: false,
  flick: 0, fx: 0, ft: 0, kb: Object.create(null), kSteer: 0, override: null,
  f2: null, duo: null, duoOn: false, kDuo: '' }; // v10: second finger + the two-finger gesture it makes
const ctl = { hold: false, steer: 0, ax: 0, ay: 0, still: false, press: false, release: false, boost: false, boostHeld: false, flick: 0, holdTime: 0, grabKey: false, duo: null };
function reAnchor() { IN.sx = IN.x; IN.sy = IN.y; IN.stillX = IN.x; IN.stillY = IN.y; }
function readInput(dt) {
  const o = IN.override;
  const prevHold = ctl.hold;
  if (o) {
    const ts = Tilt.update(dt);
    ctl.hold = !!o.hold; ctl.steer = o.steer == null && Tilt.active ? ts : clamp(+o.steer || 0, -1, 1); ctl.ax = o.ax != null ? clamp(+o.ax, -1, 1) : ctl.steer; ctl.ay = clamp(+o.ay || 0, -1, 1);
    ctl.still = o.still != null ? !!o.still : (ctl.ax === 0 && ctl.ay === 0); ctl.boost = !!o.boost; o.boost = false; ctl.boostHeld = !!o.boostHeld; ctl.flick = o.flick | 0; o.flick = 0; ctl.grabKey = !!o.grab; ctl.duo = o.duo || null; o.duo = null;
  } else {
    const range = Math.max(50, Math.min(window.innerWidth * 0.2, 95));
    let dragX = 0, ay = 0;
    if (IN.down && !IN.duoOn) {
      let dx = IN.x - IN.sx, dy = IN.y - IN.sy;
      if (dx > range) { IN.sx = IN.x - range; dx = range; } else if (dx < -range) { IN.sx = IN.x + range; dx = -range; }
      if (dy > range) { IN.sy = IN.y - range; dy = range; } else if (dy < -range) { IN.sy = IN.y + range; dy = -range; }
      dragX = dx / range; ay = dy / range;
      dragX = Math.abs(dragX) < 0.06 ? 0 : (dragX - Math.sign(dragX) * 0.06) / 0.94;
      IN.stillT += dt;
    }
    const tiltSteer = Tilt.update(dt);
    // tilt mode: the phone steers; a touch drag only spins/flips in the air
    let steer = Tilt.active ? tiltSteer : dragX;
    const k = IN.kb;
    const kl = k.ArrowLeft || k.KeyA, kr = k.ArrowRight || k.KeyD;
    const kTarget = (kr ? 1 : 0) - (kl ? 1 : 0);
    IN.kSteer = damp(IN.kSteer, kTarget, kTarget ? 7 : 14, dt);
    if (Math.abs(IN.kSteer) > 0.01) steer = IN.kSteer;
    // keyboard two-finger tricks: WASD is the left finger, the arrows are the right one
    const kL = k.KeyW ? 'U' : k.KeyS ? 'D' : k.KeyA ? 'L' : k.KeyD ? 'R' : '', kR = k.ArrowUp ? 'U' : k.ArrowDown ? 'D' : k.ArrowLeft ? 'L' : k.ArrowRight ? 'R' : '';
    const kd = kL && kR ? kL + kR : ''; if (kd && kd !== IN.kDuo) IN.duo = kd; IN.kDuo = kd;
    const kUp = k.ArrowUp || k.KeyW, kDn = k.ArrowDown || k.KeyS;
    if (kUp || kDn) ay = (kDn ? 1 : 0) - (kUp ? 1 : 0);
    ctl.duo = IN.duo; IN.duo = null;
    ctl.hold = IN.down || !!k.Space;
    ctl.steer = steer; ctl.ax = Tilt.active ? (Math.abs(IN.kSteer) > 0.01 ? IN.kSteer : dragX) : steer; ctl.ay = ay;
    if (kd) { ctl.ax = 0; ctl.ay = 0; }
    ctl.still = IN.duoOn || kd ? false : IN.down ? (IN.stillT > 0.14 && Math.abs(ctl.ax) < 0.3 && Math.abs(ay) < 0.3) : (!!k.Space && !kl && !kr && !kUp && !kDn);
    ctl.grabKey = !!(k.KeyG);
    ctl.boost = IN.boost; IN.boost = false; ctl.boostHeld = IN.boostHeld || !!k.ShiftLeft || !!k.ShiftRight || !!k.KeyB;
    ctl.flick = IN.flick; IN.flick = 0;
  }
  ctl.press = ctl.hold && !prevHold; ctl.release = !ctl.hold && prevHold;
  if (ctl.hold) ctl.holdTime += dt; else if (!ctl.release) ctl.holdTime = 0;
}
// v10 two-finger tricks: each finger's swipe is read as up / down / left / right; when both have moved, the pair fires.
// The finger that started further left is the left hand, so left-up + right-down is not the same trick as the reverse.
const dirOf = (dx, dy) => Math.abs(dx) > Math.abs(dy) ? (dx > 0 ? 'R' : 'L') : (dy > 0 ? 'D' : 'U');
function duoArm(f) { f.ax = f.x; f.ay = f.y; f.dir = ''; }
function duoMove(f, x, y) {
  f.x = x; f.y = y; const d = IN.f2; if (!d || f.dir) return;
  const dx = x - f.ax, dy = y - f.ay;
  if (Math.hypot(dx, dy) < clamp(window.innerWidth * 0.07, 22, 40)) return;
  f.dir = dirOf(dx, dy);
  const a = d.a, b = d.b; if (!a.dir || !b.dir) return;
  IN.duo = a.x0 <= b.x0 ? a.dir + b.dir : b.dir + a.dir;
  duoArm(a); duoArm(b); // still down: swipe again for the next trick
}
function duoEnd() { IN.f2 = null; IN.duoOn = false; IN.flick = 0; IN.stillT = 0; reAnchor(); }
function bindInput(el) {
  el.addEventListener('pointerdown', e => {
    Sound.start();
    e.preventDefault();
    if (IN.pid !== null) {
      if (IN.f2 || e.pointerId === IN.pid) return;
      try { el.setPointerCapture(e.pointerId); } catch (er) { }
      const mk = (id, x, y) => ({ id, x, y, x0: x, ax: x, ay: y, dir: '' });
      IN.f2 = { a: mk(IN.pid, IN.x, IN.y), b: mk(e.pointerId, e.clientX, e.clientY) }; IN.duoOn = true;
      return;
    }
    IN.pid = e.pointerId; try { el.setPointerCapture(e.pointerId); } catch (er) { }
    IN.down = true; IN.x = e.clientX; IN.y = e.clientY; reAnchor(); IN.stillT = 0; IN.fx = e.clientX; IN.ft = performance.now();
  });
  el.addEventListener('pointermove', e => {
    if (IN.f2) { const f = e.pointerId === IN.f2.a.id ? IN.f2.a : e.pointerId === IN.f2.b.id ? IN.f2.b : null; if (f) duoMove(f, e.clientX, e.clientY); }
    if (e.pointerId !== IN.pid) return;
    IN.x = e.clientX; IN.y = e.clientY;
    if (Math.hypot(IN.x - IN.stillX, IN.y - IN.stillY) > 7) { IN.stillX = IN.x; IN.stillY = IN.y; IN.stillT = 0; }
    const now = performance.now();
    if (now - IN.ft > 90 || IN.duoOn) { IN.fx = IN.x; IN.ft = now; }
    else if (Math.abs(IN.x - IN.fx) > Math.max(45, window.innerWidth * 0.12)) { IN.flick = Math.sign(IN.x - IN.fx); IN.fx = IN.x; IN.ft = now; }
    e.preventDefault();
  });
  const up = e => {
    if (IN.f2 && (e.pointerId === IN.f2.a.id || e.pointerId === IN.f2.b.id)) { // one finger left: it carries on as the steering finger
      const o = e.pointerId === IN.f2.a.id ? IN.f2.b : IN.f2.a;
      IN.pid = o.id; IN.x = o.x; IN.y = o.y; duoEnd(); e.preventDefault(); return;
    }
    if (e.pointerId !== IN.pid) return; IN.pid = null; IN.down = false; e.preventDefault();
  };
  el.addEventListener('pointerup', up); el.addEventListener('pointercancel', up);
}
window.addEventListener('keydown', e => {
  if (e.repeat) { if (e.code === 'Space' || e.code.startsWith('Arrow')) e.preventDefault(); return; }
  Sound.start();
  IN.kb[e.code] = true;
  if (e.code === 'Space' || e.code.startsWith('Arrow')) e.preventDefault();
  if (G.state === 'ride') {
    if (e.code === 'ShiftLeft' || e.code === 'ShiftRight' || e.code === 'KeyB') IN.boost = true;
    if (e.code === 'KeyZ') IN.flick = -1; if (e.code === 'KeyX') IN.flick = 1;
    if (e.code === 'Escape' || e.code === 'KeyP') UI.togglePause();
    if (e.code === 'KeyM' && G.mode === 'free') UI.openMap(true);
  }
});
window.addEventListener('keyup', e => { IN.kb[e.code] = false; });
window.addEventListener('blur', () => { IN.kb = Object.create(null); IN.down = false; IN.pid = null; duoEnd(); });

// ---------------------------------------------------------------- PLAYER PHYSICS
// v6: grounded, readable air. In the air it is plain gravity: no float, no hang extension, no aimed sends.
// v10: the snow no longer holds you down. Crest a bump faster than gravity can bend your path and you fly off it, hard
// landings bounce, and crouching soaks bumps up. Jumping (hold, then let go) is a separate, bigger, deliberate move.
// Normal kickers give ~1-2 s of air, the mega kickers ~2.5-3 s and ~10-15 m over the landing.
// ================================================================================================================
// v9 HANDLING — tuned to play like SSX On Tour on a phone. Every feel number lives here.
//   On Tour's feel, as reviews and guides describe it: fast and floaty-free, strong speed sensation; hold the jump button
//   to crouch (it also tightens your carve), release to pop; spin/flip with the stick, grab, tweak; tricks, grinds and
//   close calls fill a 3-tier boost meter (green -> yellow -> magenta); yellow+ unlocks MONSTER tricks; a full meter
//   goes magenta = unlimited boost until you wipe; bumping rivals (Shred) knocks them down.
// Measured (headless, board, summit run, 60 Hz) before -> after are in the report next to each block.
// ================================================================================================================
const TUNE = {
  // -- carving: turn rates come from KIND[].turn [slow, fast]; these shape how the board bites
  carryLat: 0.9,        // share of the speed scrubbed off a sideways slide that is fed forward again (v8: 0.82)
  weightK: 0.35,        // at top speed the edge needs this much longer to bite (weight / momentum), 0 = instant
  hardSteer: 0.8,       // |steer| above this while holding = HARD CARVE / powerslide (tilt / keys)
  hardSteerTouch: 0.97, // touch steering (finger is always down): only a pinned full-lock drag
  hardTurn: 1.35,       // ...turns this much tighter
  hardScrub: 7.5,       // ...and scrubs this much speed (m/s^2 at full lock)
  tuckSteer: 0.4,       // holding with less steer than this = TUCK
  tuckGrav: 1.3,        // tucking makes the slope pull harder (dive into dips)
  // -- jump charge (hold = crouch, release = pop)
  chargeT: 0.5,         // s of crouch for a full charge
  // v10: jumping is a deliberate move (bumps throw you on their own now), so it hits harder and needs a real crouch first
  popBase: 5.4, popCharge: 7.2,  // pop speed (m/s) = base + charge * this (x ride pop x rider air stat)
  chargeMin: 0.2,       // letting go below this much charge does nothing (no accidental jumps)
  chargeCarve: 0.45,    // touch steering: dragging further than this is carving, not crouching, so the charge drains
  // -- v10 contact with the snow: you are only held down by gravity plus a little leg. Anything sharper throws you.
  glue: 11,             // m/s^2 of leg absorption when riding relaxed: only a proper bump at speed throws you
  glueTuck: 30,         // ...when crouched and straight: soak bumps up on purpose
  glueWall: 70,         // ...on wall rides, in tunnels and on the run-in to a mega kicker
  spring: 0.12, springMax: 1, // share of the load squeezed into your legs on the way up that kicks back off the top (m/s cap)
  bounce: 0.2, bounceMin: 6, bounceMax: 1.7, // hard landings rebound (share of the impact over the minimum, m/s cap)
  hopSteer: 0.9,        // rad/s of steering while skipping over bumps
  airSteer: 0.5, airSteerSpin: 0.35, // ...in proper airs, and while a touch drag is also spinning you (or on a mega send)
  lipPop: 2.6,          // a well-timed pop on a kicker lip adds up to this much climb (scaled by charge)
  lipWindow: 0.14,      // s around the lip that counts as a PERFECT POP
  // -- air
  spinAcc: 12,          // how fast the spin answers the stick (1/s): higher = snappier
  commitRate: 3.2,      // spinning faster than this (rad/s) when you let go carries on round to the NEXT half turn...
  commitMin: 0.6,       // ...if there is this much air time left (s) per remaining half turn; else nearest one
  prewind: 0.8,         // tilt mode: a sideways drag while crouching pre-loads this share of a full spin at take-off
  // -- v14 presses (SSX manuals): drag up / down while crouched on the snow to ride the nose / tail. The combo timer all but stops
  pressAt: 0.55, pressDrain: 0.3, pressPts: 260, comboT: 3,
  // -- landings (remaining rotation in rad, impact = share of speed into the slope)
  perfect: { rot: 0.32, impact: 0.36, boost: 0.06, speed: 2.5 },
  good: { boost: 0.025 },
  trickFill: 7500,      // trick points per full meter (v8: 4200, v9: 11000)
  // -- boost (meter 0..1; >= yellow unlocks MONSTER tricks; full = HYPE: free boost until you wipe or it times out)
  boostPush: 27, boostKick: 3.5, surgeT: 2.2,        // m/s^2 while boosting
  boostTap: 1.1, boostCost: 0.2, boostMin: 0.1, boostDrain: 0.3,   // tap = 1.1 s burst for 0.2; holding drains 0.3/s
  yellow: 0.5,          // monster tricks from here
  hypeT: 12,            // s of HYPE when the meter fills
  hypeAfter: 0.3,       // meter left when HYPE runs out
  monsterCost: 0.3, monsterPts: 2500,
  nearMiss: { d: 1.4, v: 20, boost: 0.035, pts: 50 },
};
const G_ACC = 15.5, G_AIR = 12, G_LIP = 12, G_HOP = 15; // G_LIP: rolling off a kicker without jumping. G_AIR: jumps and mega kickers (v12: back to the v10 value). G_HOP: airs you didn't ask for come straight back down
// v14 (SSX On Tour pass): cruising used to sit right at the cap, so tucking and boosting hardly changed anything. Now you
// cruise at ~125-135, a tuck runs up to 160 and a boost surges to 205.
const VMAX = 160 / 3.6, VBOOST = 205 / 3.6;
const LIP_VY = 2.0;   // leaving the ground while rising faster than this = a real lip
const KICK_VY = 8.6;  // normal kickers: take-off vertical speed cap
const PIPE_VY = 12;   // near-vertical walls (pipe, quarterpipe): you come back down where you left
const MEGA_VY = 13;   // mega kickers
//            snow  powder ice   dirt  road  wood  groomed
const SPRAY = ['snow', 'snow', 'snow', 'dirt', 'dirt', 'dirt', 'snow'];
const SURF_NAME = ['Snow', 'Powder', 'Ice', 'Dirt', 'Road', 'Boards', 'Groomed'];
// per ride kind handling. mu = rolling friction, grip = edge hold, turn = rate [slow, fast], edge = how fast you swap edges
const KIND = {
  board: { mu: [0.030, 0.052, 0.010, 0.10, 0.075, 0.035, 0.020], grip: [9, 7, 3.2, 8, 9, 9, 10.5], turn: [2.6, 1.45], edge: 10, tiltEdge: 60, iceTurn: 0.85,
    cd: 0.0061, tuck: 0.0024, pop: 1, spin: 12.5, flip: 8.6, period: PI, carveCost: 0.5, tip: 0.85, land: 1.4, spinPts: 1, powder: 1.1 },
  ski: { mu: [0.028, 0.066, 0.007, 0.11, 0.08, 0.034, 0.013], grip: [11.5, 8, 5.5, 8, 9, 10, 13], turn: [3.0, 1.75], edge: 20, tiltEdge: 70, iceTurn: 0.97,
    cd: 0.0059, tuck: 0.0021, pop: 0.92, spin: 10.6, flip: 8.2, period: PI, carveCost: 0.32, tip: 0.95, land: 1.35, spinPts: 1.05, powder: 1 },
  sled: { mu: [0.024, 0.078, 0.008, 0.13, 0.09, 0.03, 0.015], grip: [6, 5, 2.2, 6, 6, 6, 7], turn: [1.55, 0.92], edge: 5, tiltEdge: 30, iceTurn: 0.8,
    cd: 0.0051, tuck: 0.0029, pop: 0.6, spin: 8.2, flip: 0, period: PI, carveCost: 1.3, tip: 0.75, land: 1.2, spinPts: 1.6, powder: 1 },
};
const GRABS = {
  board: ['Indy', 'Melon', 'Method', 'Stalefish'],
  ski: ['Safety', 'Mute', 'Japan', 'Tail Grab'],
  sled: ['No Hands', 'Superman', 'Kick Out', 'Sled Tweak'],
};
const SPIN_PTS = [0, 150, 320, 520, 760, 1020, 1320, 1650, 2000, 2400];

const P = {
  mega: null, pos: new V3(), vel: new V3(), n: new V3(0, 1, 0), up: new V3(0, 1, 0), heading: 0, grounded: true, state: 'ride',
  airT: 0, spin: 0, flip: 0, spinRate: 0, flipRate: 0, grab: 0, grabT: 0, grabStyle: 0, grabbing: false, grabNames: [], maxAbove: 0,
  wipeT: 0, invuln: 0, boost: 0.35, boostT: 0, grind: null, gt: 0, gs: 0, gdir: 1, grindT: 0,
  combo: { pts: 0, mult: 0, n: 0, t: 0, last: '' }, score: 0, sessionBest: 0, yawVis: 0, carve: 0, surface: 0, assist: 0, steerF: 0,
  popCD: 0, speed: 0, smackCD: 0, above: 0, kick: 0, kickT: -9, slowmoDone: false, apexDone: false, compress: 0, landFlash: 0, lastQuality: -1, jumps: 0, rings: 0, trickLog: [], ground: 0, pre: 0, wobble: 0,
  poleSide: 0, poleT: 0, poleCD: 0, poleL: 0, poleR: 0, lipVy: 0, takeoffY: 0, maxY: 0,
  // v7 switch: sw = riding backwards (fakie/switch); swOff = the model's extra yaw (PI when switch, eases on a sled);
  // swTake = stance at take-off; swT = time riding switch
  sw: false, swOff: 0, swTake: false, swT: 0,
  // v8 course features: wall ride state, grind style/chain bookkeeping, take-off info for hip/spine transfers
  // v9 SSX handling: hard carve / tuck flags, pre-wind, committed spin goals, monster trick, hype (magenta meter)
  hard: false, tuck: false, prewind: 0, spinGoal: null, flipGoal: null, spinKeep: 0, flipKeep: 0, monster: null, monsterDone: null, hypeT: 0, nearT: 0,
  // v10: jump charge, natural hops (thrown by a bump / bounce, not a jump), leg load, two-finger tricks
  surge: 0, press: 0, pressT: 0, pressV: 0, charge: 0, hop: false, load: 0, bounceN: 0, groundT: 0, roll: 0, duo: null, duoLog: [], duoBuf: '', duoBufT: 0, carveIn: false, g: G_AIR, duoHalves: 0, duoFlips: 0,
  wall: null, wallCD: 0, gStyle: 0, gYaw: 0, gSwapT: 0, grindLen: 0, grindSegs: 1, grindBend: 0, grindKind: 'rail', grindRainbow: false, grindUp: false, takeDir: null, takeLip: null, takeLipSlope: 0, twT: 0,
};
function clearSwitch() { P.sw = false; P.swOff = 0; P.swT = 0; P.swTake = false; }
const _f = new V3(), _t = new V3(), _l = new V3(), _n2 = new V3(), _fall = new V3(), _q = new THREE.Quaternion(), _m4 = new THREE.Matrix4();
const RP = { kind: 'board', k: KIND.board, spd: 1, trk: 1, air: 1 };
function updateRideParams() {
  const c = G.charIdx; RP.kind = KIND[G.ride] ? G.ride : 'board'; RP.k = KIND[RP.kind];
  RP.spd = 1 + (stat(c, 'speed') - 3) * 0.035; RP.trk = 1 + (stat(c, 'tricks') - 3) * 0.09; RP.air = 1 + (stat(c, 'air') - 3) * 0.05;
}
function projectPreserve(v, n, loss) {
  const s = v.length(); const d = v.dot(n); v.addScaledVector(n, -d); const l = v.length();
  if (l > 1e-4) v.multiplyScalar(s * (loss || 1) / l);
}
function placePlayer(x, z, heading, speed) {
  if (typeof MAPX.prepareAt === 'function' && (Math.abs(x - P.pos.x) > 60 || Math.abs(z - P.pos.z) > 60)) { try { MAPX.prepareAt(x, z); } catch (e) { } }
  P.pos.set(x, W.height(x, z), z); P.heading = heading || 0;
  W.normal(x, z, P.n); P.up.copy(P.n);
  _f.set(Math.sin(P.heading), 0, Math.cos(P.heading)); _f.addScaledVector(P.n, -_f.dot(P.n)).normalize();
  P.vel.copy(_f).multiplyScalar(speed || 0);
  P.grounded = true; P.state = 'ride'; P.grind = null; P.wall = null; P.twT = 0; P.takeDir = null; P.airT = 0; P.spin = P.flip = P.spinRate = P.flipRate = 0; P.grab = 0; P.wipeT = 0; P.boostT = 0;
  P.invuln = 1; P.yawVis = 0; clearSwitch(); P.combo.pts = 0; P.combo.mult = 0; P.combo.n = 0; P.combo.t = 0; P.carve = 0; P.popCD = 0.3; P.steerF = 0; P.poleT = 0; P.poleSide = 0;
  P.charge = 0; P.press = 0; P.pressT = 0; P.hop = false; P.load = 0; P.bounceN = 0; clearDuo();
  cam.reset = true;
}
function forwardOf(out) { out.set(Math.sin(P.heading), 0, Math.cos(P.heading)); return out; }

let railCand = [], colCand = [];
function refreshCandidates() {
  const p = P.pos, sp = P.vel.length();
  railCand.length = 0;
  for (const r of W.rails) { const dx = r.mid.x - p.x, dz = r.mid.z - p.z; if (dx * dx + dz * dz < (r.len * 0.5 + 25 + sp * 0.2) ** 2) railCand.push(r); }
  wallCand.length = 0;
  for (const w of W.walls) { const dx = w.mx - p.x, dz = w.mz - p.z; if (dx * dx + dz * dz < (w.len * 0.5 + 12 + sp * 0.2) ** 2) wallCand.push(w); }
  const near = W.near(p.x, p.z, 6 + sp * 0.05);
  colCand.length = 0; for (let i = 0; i < near.length; i++) colCand.push(near[i]);
}

function tryBoost() {
  if (P.state !== 'ride') return;
  if (!P.grounded && !P.grind && !P.wall && !P.hop) { tryMonster(); return; } // in the air the button is MONSTER TRICK
  const hype = P.hypeT > 0;
  if (hype || (P.boost >= TUNE.boostMin && P.boostT < 0.4)) {
    const fresh = P.boostT <= 0;
    P.boostT = Math.max(P.boostT, TUNE.boostTap); if (!hype) P.boost = Math.max(0, P.boost - TUNE.boostCost);
    if (fresh) { const v0 = P.vel.length(); if (v0 > 1) P.vel.setLength(Math.min(VBOOST, v0 + TUNE.boostKick)); if (P.grind) P.gs += TUNE.boostKick; Sound.sfx.boost(); Music.hit('boost'); FX.shake(0.15); FX.kick(1.6); }
  } else if (P.boost < TUNE.boostMin) Sound.sfx.back();
}
// HYPE (SSX's magenta meter): fill the meter and boost is free until you wipe out or it runs down
function updateHype(dt) {
  if (P.hypeT > 0) {
    P.hypeT -= dt; P.boost = 1;
    if (P.hypeT <= 0) { P.hypeT = 0; P.boost = TUNE.hypeAfter; UI.trick('', 'HYPE OVER', 1, 0); }
  } else if (P.boost >= 0.999 && P.state === 'ride') {
    P.hypeT = TUNE.hypeT; UI.banner('HYPE!', 'FREE BOOST · MONSTER TRICKS · x1.25 POINTS'); Music.hit('boost', 1); Sound.sfx.huge(); UI.flash(); FX.shake(0.3);
  }
}
function megaAt(x, z, ahead) { // a mega kicker whose lip is near (x,z); ahead = metres before the lip to look
  for (const m of W.megas) {
    const dx = x - m.x, dz = z - m.z, u = dx * m.hx + dz * m.hz, v = Math.abs(dx * m.hz - dz * m.hx);
    if (u > -ahead && u < 6 && v < m.width * 0.5 + 4) return m;
  }
  return null;
}
// fly a launch with the same rules as stepAir (plain gravity + air drag) and report where it comes down
const _sim = { u: 0, t: 0, apex: 0, apexOverLand: 0, landY: 0 };
function simLaunch(m, x0, y0, z0, vh, vy, pts) {
  let x = x0, y = y0, z = z0, t = 0, apex = y0; const dt = 1 / 60;
  let vx = m.hx * vh, vz = m.hz * vh;
  for (let i = 0; i < 600; i++) {
    vy -= G_AIR * dt;
    const sp = Math.sqrt(vx * vx + vy * vy + vz * vz), k = 1 - 0.0005 * sp * dt; vx *= k; vy *= k; vz *= k;
    x += vx * dt; z += vz * dt; y += vy * dt; t += dt; if (y > apex) apex = y;
    if (pts) pts.push({ x, y, z, t });
    if (i > 3 && y <= W.height(x, z)) break;
  }
  _sim.u = (x - m.x) * m.hx + (z - m.z) * m.hz; _sim.t = t; _sim.apex = apex - y0; _sim.landY = y; _sim.apexOverLand = apex - y;
  return _sim;
}
function megaTarget(m) { return m.table + 8; } // a touch past the sweet spot: never the knuckle
function megaSolve(m, x, y, z, vy, tgt) { // horizontal speed that lands the target with this take-off vertical speed
  let lo = 6, hi = 60; tgt = tgt || megaTarget(m);
  for (let k = 0; k < 13; k++) { const mid = (lo + hi) / 2; if (simLaunch(m, x, y, z, mid, vy, null).u < tgt) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}
const MEGA_TMAX = 2.8;
function megaChoose(m, x, y, z, vy0) { // the gentlest send that still lands on the landing: <= ~3 s when the terrain allows
  let best = null;
  for (const f of [1, 0.9]) {
    const tgt = megaTarget(m) * f;
    for (let vy = Math.min(vy0, MEGA_VY); vy >= 2.5; vy -= 1.5) {
      const vh = megaSolve(m, x, y, z, vy, tgt); const r = simLaunch(m, x, y, z, vh, vy, null);
      const c = { vh, vy, t: r.t, apex: r.apexOverLand, u: r.u };
      if (!best || c.t < best.t) best = c;
      if (r.t <= MEGA_TMAX) return c;
    }
  }
  return best;
}
function megaPrep() { // per mega: the lip speed that makes a natural send land well (used by the run-in speed check and the rings)
  for (const m of W.megas) {
    const y0 = isFinite(m.lipY) ? m.lipY : W.height(m.x, m.z);
    const ang = clamp((isFinite(m.lipAngle) ? m.lipAngle : 24) * PI / 180, 0.2, 0.9);
    const c = megaChoose(m, m.x, y0 + 0.05, m.z, Math.min(MEGA_VY, (m.designSpeed || 20) * Math.sin(ang) * 1.1)), vh = c.vh, vy = c.vy;
    m.plan = { vh, vy }; m.planT = c.t; m.planApex = c.apex; m.planU = c.u;
    // ground speed on the run-in that arrives at the lip with ~vh horizontal (the kicker face costs some speed)
    m.vIdeal = Math.min(150 / 3.6, Math.max(vh / Math.cos(ang), Math.hypot(vh, vy), (m.designSpeed || 0) * 1.1) * 1.12);
  }
}
// hang the mega rings on the flight path a good send actually flies
function alignMegaRings() {
  for (const m of W.megas) {
    const rs = W.rings.filter(r => r.big && r.name && r.name.indexOf(m.name) === 0); if (!rs.length || !m.plan) continue;
    const y0 = isFinite(m.lipY) ? m.lipY : W.height(m.x, m.z);
    const pts = []; simLaunch(m, m.x, y0 + 0.05, m.z, m.plan.vh, m.plan.vy, pts);
    if (pts.length < 10) continue;
    let apexI = 0; for (let i = 0; i < pts.length; i++) if (pts[i].y > pts[apexI].y) apexI = i;
    const picks = [pts[Math.round(apexI * 0.55)], pts[apexI], pts[Math.min(pts.length - 1, Math.round(apexI + (pts.length - apexI) * 0.45))]];
    rs.forEach((r, i) => { const q = picks[Math.min(i, picks.length - 1)]; r.x = q.x; r.y = q.y - 0.9; r.z = q.z; r.heading = Math.atan2(m.hx, m.hz); });
  }
}
function megaSend(m) {
  // gentle landing assist on the megas: take-off capped, horizontal speed nudged (at most ±25 %) toward the steep part of
  // the landing. No extra height, no float.
  const hs = P.vel.x * m.hx + P.vel.z * m.hz; if (hs < 8) return false;
  const c = megaChoose(m, P.pos.x, P.pos.y, P.pos.z, P.vel.y);
  const vy = Math.min(P.vel.y, c.vy), vh = clamp(c.vh, hs * 0.65, hs * 1.25);
  const lat = P.vel.x * m.hz - P.vel.z * m.hx; // keep a little sideways drift
  P.vel.set(m.hx * vh + m.hz * lat * 0.5, vy, m.hz * vh - m.hx * lat * 0.5);
  P.kick = 1; P.kickT = G.sim; P.mega = m; P.g = G_AIR;
  Sound.sfx.pop(1); FX.puffBurst(P.pos, SPRAY[P.surface], 14); FX.shake(0.2);
  UI.trick('', 'SEND IT!', 0, 0);
  return true;
}
function setPitch(pitch) { // keep speed and heading of travel, change the climb angle
  const v = P.vel.length(), hs = Math.hypot(P.vel.x, P.vel.z) || 1, c = Math.cos(pitch);
  P.vel.set(P.vel.x / hs * v * c, Math.sin(pitch) * v, P.vel.z / hs * v * c);
}
function takeoff() { // just left the ground: classify the lip and shape the launch
  const hs = Math.hypot(P.vel.x, P.vel.z), x = P.pos.x, z = P.pos.z;
  P.takeoffY = P.pos.y; P.maxY = P.pos.y;
  const wall = P.vel.y > hs * 0.9;
  const lip = wall ? null : nearLip(x, z);
  P.takeDir = hs > 2 ? { x: P.vel.x / hs, z: P.vel.z / hs } : null; P.takeLip = lip && lip !== _anyLip ? lip : null; P.runFall = null;
  P.takeSpine = null; for (const sp of W.spines) { const dx = x - sp.x, dz = z - sp.z, u = dx * sp.hx + dz * sp.hz; if (Math.abs(u) < sp.len * 0.5 + 25) { const v = dx * sp.hz - dz * sp.hx; if (Math.abs(v) < 14) { P.takeSpine = sp; P.takeSide = Math.sign(v) || 1; break; } } }
  if (P.takeLip && P.takeDir) { W.normal(x - P.takeDir.x * 32, z - P.takeDir.z * 32, _n2); const l = Math.hypot(_n2.x, _n2.z); if (l > 0.12) P.runFall = { x: _n2.x / l, z: _n2.z / l }; } // the run-in's fall line
  if (lip && hs > 2) {
    // leave along the real ramp face (the smoothed terrain normal lags a short kicker face)
    const ux = P.vel.x / hs, uz = P.vel.z / hs, h0 = W.height(x, z);
    const face = (h0 - W.height(x - ux * 2.5, z - uz * 2.5)) / 2.5;
    const pf = Math.atan(face), p0 = Math.atan2(P.vel.y, hs);
    if (pf > p0) setPitch(lerp(p0, pf, 0.85));
  }
  P.lipVy = P.vel.y;
  const m = W.megas.length && P.vel.y > 0 ? megaAt(x, z, 14) : null;
  if (m && megaSend(m)) return;
  if (wall) { if (P.vel.y > PIPE_VY) P.vel.y = PIPE_VY; return; }
  if (P.hop && P.leaveWhy === 'crest') { // legs follow the slope away: keep only part of the angle between your path and the snow ahead
    const u = P.vel.x / (hs || 1), w = P.vel.z / (hs || 1), a = Math.atan2(W.height(x + u * 9, z + w * 9) - W.height(x, z), 9), p = Math.atan2(P.vel.y, hs);
    if (p > a) setPitch(lerp(a, p, 0.6));
  }
  if (!lip && P.vel.y < LIP_VY) return; // rolled off a drop or cliff: you just fall
  // a normal kicker: about 1-2 s of air. Cap the climb, and the angle over the landing so steep landings don't turn
  // a small kicker into a flight across the mountain
  const sp = P.vel.length(), H2 = Math.hypot(P.vel.x, P.vel.z) || 1, ux = P.vel.x / H2, uz = P.vel.z / H2;
  const sl = (W.height(x + ux * 22, z + uz * 22) - W.height(x, z)) / 22; // landing slope (negative = downhill)
  const beta = Math.atan(-sl), pitch = Math.atan2(P.vel.y, H2);
  const maxRel = Math.asin(clamp((P.hop ? 1 : P.popped ? 1.9 + 1.35 * P.pre : 1.6) * P.g * Math.cos(beta) / (2 * Math.max(sp, 1)), 0.03, P.popped ? 0.68 : 0.5)) * (P.popped ? 1.18 : 1) * RP.air;
  if (pitch + beta > maxRel) setPitch(maxRel - beta);
  // v9: a charged pop right on the lip sends you higher (SSX jump charge). Still capped: normal kickers stay ~1-2 s.
  const lipBonus = P.popped && lip ? TUNE.lipPop * (0.35 + 0.65 * P.pre) : 0;
  const cap = KICK_VY * RP.air * (P.popped ? 1 + 0.45 * P.pre : 1) + lipBonus;
  if (P.vel.y > cap) P.vel.y = cap;
  if (lipBonus && P.pre > 0.6 && P.vel.y > 5) { UI.trick('', 'PERFECT POP!', 0, 0); P.boost = clamp(P.boost + 0.03, 0, 1); }
  if (P.vel.y > 3 && hs > 12) {
    P.kick = clamp((P.vel.y - 2) / 6, 0, 1); P.kickT = G.sim;
    if (P.kick > 0.5 && !P.popped) { Sound.sfx.pop(0.7); FX.puffBurst(P.pos, SPRAY[P.surface], 8); }
  }
}
function launch(hop) { // hop: thrown by the terrain (bump, bounce), not a jump. Steering carries on and no spin starts by accident
  P.hop = !!hop; P.g = hop ? G_HOP : G_LIP; P.carveIn = false; clearDuo(); P.load = 0; 
  P.kick = 0; P.mega = null; P.slowmoDone = false; P.apexDone = false;
  P.grounded = false; P.airT = 0; P.spin = 0; P.flip = 0; P.spinRate = 0; P.flipRate = 0; P.grabT = 0; P.grabNames.length = 0; P.grabbing = false;
  P.maxAbove = 0; if (!hop) reAnchor(); P.airPress = !ctl.hold; P.popped = false; P.poleT = 0;
  if (P.press) endPress(); P.monster = null; P.monsterDone = null; P.spinGoal = null; P.flipGoal = null; P.spinKeep = 0; P.flipKeep = 0; P.hard = false; P.tuck = false;
  // v7: fold any visual yaw left over (landing residual, a sled half way round) into the air spin; stance = nearest 180
  const yo = wrapPi(P.swOff + P.yawVis), back = Math.abs(yo) > PI / 2;
  P.sw = back; P.swOff = back ? PI : 0; P.spin = wrapPi(yo - P.swOff); P.yawVis = 0; P.swTake = P.sw;
}
function stepPlayer(dt) {
  if (P.popCD > 0) P.popCD -= dt;
  if (P.invuln > 0) P.invuln -= dt;
  if (P.boostT > 0) { P.boostT -= dt; }
  if (P.poleT > 0) P.poleT -= dt; if (P.poleCD > 0) P.poleCD -= dt;
  if (ctl.boostHeld && P.boostT > 0 && P.boostT < 0.15 && (P.boost > 0.02 || P.hypeT > 0) && P.state === 'ride' && (P.grounded || P.grind || P.wall)) { P.boostT = 0.15; if (!(P.hypeT > 0)) P.boost = Math.max(0, P.boost - dt * TUNE.boostDrain); }
  if (P.state === 'wipe') return stepWipe(dt);
  if (P.wallCD > 0) P.wallCD -= dt;
  if (P.grind) return stepGrind(dt);
  if (P.wall) return stepWall(dt);
  if (P.grounded) stepGround(dt); else stepAir(dt);
  if (P.state === 'ride' && wallCand.length && tryWall()) return;
  collide();
}
// should a grounded rider leave the snow here? (drop = how far the terrain fell below the straight-line move)
const _anyLip = { mega: false };
function nearLip(x, z) { // the kicker lip under (x,z), or null
  const L = W.lips; if (!L || !L.length) return P.vel.y > LIP_VY ? _anyLip : null; // no lip data: rising off a ramp counts as a lip
  return lipAt(x, z);
}
function lipAt(x, z) {
  const L = W.lips; if (!L) return null;
  for (let i = 0; i < L.length; i++) {
    const l = L[i], dx = x - l.x, dz = z - l.z; if (dx * dx + dz * dz > 400) continue;
    const u = dx * l.hx + dz * l.hz, v = dx * l.hz - dz * l.hx;
    if (u > -5 && u < 4 && Math.abs(v) < l.hw) return l;
  }
  return null;
}
function shouldLeave(drop, ns, h, dt) {
  P.leaveInfo = null;
  if (drop > 1.6) { P.leaveWhy = 'drop'; return true; } // cliff / gap: the ground is simply gone
  const n = P.n, hs0 = Math.hypot(P.vel.x, P.vel.z);
  if (P.vel.y > hs0 * 0.9 || nearLip(P.pos.x, P.pos.z)) { // a kicker lip or a pipe wall: plain physics
    const d = ns * dt, kappa = 2 * drop / (d * d + 1e-6);
    P.leaveWhy = 'lip';
    return drop > 0.006 && ns * ns * kappa > G_ACC * n.y + (ctl.hold ? 12 : 0);
  }
  P.leaveWhy = 'crest';
  // rolling over a crest: curvature over a speed-scaled baseline (so grid kinks don't count)
  const hs = Math.hypot(P.vel.x, P.vel.z); if (hs < 1) return false;
  const ux = P.vel.x / hs, uz = P.vel.z / hs, Lb = clamp(hs * 0.12, 2, 5);
  const hb = W.height(P.pos.x - ux * Lb, P.pos.z - uz * Lb), hf = W.height(P.pos.x + ux * Lb, P.pos.z + uz * Lb);
  const ypp = -(hf - 2 * h + hb) / (Lb * Lb); // > 0: convex
  if (ypp <= 0) return false;
  const yp = (hf - hb) / (2 * Lb);
  const need = hs * hs * ypp / Math.sqrt(1 + yp * yp); // centripetal accel needed to follow the surface
  P.leaveInfo = { need: Math.round(need), ang0: Math.round(Math.atan((h - hb) / Lb) * 57.3), ang1: Math.round(Math.atan((hf - h) / Lb) * 57.3), v: Math.round(hs), Lb: +Lb.toFixed(1) };
  const T = TUNE, held = P.onWall || P.twT > 0.1 || tunnelAt(P.pos.x, P.pos.z) || (W.megas.length && megaAt(P.pos.x, P.pos.z, 60));
  return need > G_HOP * n.y + (held ? T.glueWall : P.tuck ? T.glueTuck : T.glue); // v10: gravity (and your legs) are all that hold you down
}
function endPress(jumped) { // a press counts as one more trick in the chain, but never twice in a row
  const T = P.pressT, dir = P.press; P.press = 0; P.pressT = 0; if (!dir || T < 0.35 || P.state !== 'ride') return;
  const nm = RP.kind === 'sled' ? (dir > 0 ? 'Wheelie' : 'Nose Dig') : RP.kind === 'ski' ? (dir > 0 ? 'Tail Manual' : 'Nose Manual') : (dir > 0 ? 'Tail Press' : 'Nose Press');
  const pts = Math.round((60 + Math.min(T, 4) * TUNE.pressPts) / 10) * 10, c = P.combo;
  if (c.press && c.n > 0) { c.pts += Math.round(pts * 0.3 / 10) * 10; return; } // back to back: points only, the timer keeps running
  addCombo(nm, pts); c.press = true; P.boost = clamp(P.boost + pts / TUNE.trickFill, 0, 1); UI.trick(nm, '+' + pts, 1, 0); Events.onTrick(pts, nm, 0);
}
function stepGround(dt) {
  const n = P.n, K = RP.k;
  W.normal(P.pos.x, P.pos.z, n);
  P.surface = W.surface(P.pos.x, P.pos.z);
  const sf = P.surface;
  let spd = P.vel.length();
  // pop: release after holding
  // pre-wind (tilt mode, where a touch drag is free): drag sideways while crouched to load a spin for take-off
  if (ctl.hold && Tilt.active && RP.kind !== 'sled') { if (Math.abs(ctl.ax) > 0.5) P.prewind = Math.sign(ctl.ax); }
  else if (!ctl.release) P.prewind = 0;
  // v10: only a real crouch charges a jump. With touch steering the finger is always down, so carving drains it again
  if (ctl.hold) {
    const carving = !Tilt.active && IN.down && Math.abs(ctl.steer) > TUNE.chargeCarve;
    P.charge = carving ? Math.max(Math.min(P.charge, 0), P.charge - dt * 4) : Math.min(1, P.charge + dt / TUNE.chargeT);
  } else if (!ctl.release) P.charge = 0;
  { const d = ctl.hold && spd > 7 && P.groundT > 0.12 && Math.abs(ctl.ay) > (P.press ? TUNE.pressAt * 0.6 : TUNE.pressAt) && Math.abs(ctl.steer) < 0.75 ? Math.sign(ctl.ay) : 0;
    if (ctl.release) { /* the pop below takes the press with it */ } else if (d !== P.press) { if (P.press) endPress(); P.press = d; P.pressT = 0; } else if (d) P.pressT += dt; }
  if (ctl.release && P.popCD <= 0 && P.charge >= TUNE.chargeMin) {
    const pre = P.charge; P.charge = 0;
    const pv = (TUNE.popBase + TUNE.popCharge * pre) * RP.air * K.pop * (sf === 1 ? K.powder : 1), pf = K.flip > 0 ? P.press : 0;
    P.vel.addScaledVector(n, pv * 0.75); P.vel.y += pv * 0.3;
    const pw = P.prewind;
    launch(); P.pos.y += 0.05; P.popCD = 0.25; P.pre = pre; P.popped = true; P.g = G_AIR; P.leaveWhy = 'pop';
    takeoff();
    if (pf && !P.mega && timeToGround() > TAU / (K.flip * RP.trk) + 0.45) { P.flipRate = pf * K.flip * RP.trk * 0.9; P.flipKeep = Math.abs(P.flipRate); P.flipGoal = pf * TAU; } // SSX pre-wind: jump out of a press and the flip is already loaded
    if (pw) { P.spinRate = -pw * K.spin * RP.trk * TUNE.prewind; P.spinKeep = Math.abs(P.spinRate); P.spinGoal = -pw * TAU; P.prewind = 0; }
    Sound.sfx.pop(pre); FX.puffBurst(P.pos, SPRAY[sf], 5 + pre * 6);
    return;
  }
  // steering (skis swap edges fast, the sled is slow to change direction)
  const steerIn = clamp(ctl.steer + P.assist, -1, 1);
  // v7: tilt is already a smooth analogue input, so it gets a near-instant edge. v9: weight - at speed the edge takes a
  // touch longer to bite, so fast carves feel heavy and planted rather than twitchy
  const weight = 1 + (Tilt.active ? 0.12 : TUNE.weightK) * clamp((spd - 12) / 30, 0, 1);
  P.steerF = damp(P.steerF, steerIn, (Tilt.active ? K.tiltEdge : K.edge) / weight, dt);
  const st = P.steerF;
  // SSX: crouching tightens your carve. Hold + steer hard = HARD CARVE (powerslide, scrubs speed); hold + straight = TUCK
  // (touch steering is always 'holding', so there only a pinned full-lock drag counts as a hard carve)
  const hardAt = Tilt.active || IN.override ? TUNE.hardSteer : TUNE.hardSteerTouch;
  P.hard = ctl.hold && Math.abs(st) > hardAt && spd > 10;
  P.tuck = ctl.hold && !P.press && Math.abs(st) < TUNE.tuckSteer;
  const tr = lerp(K.turn[0], K.turn[1], clamp(spd / 40, 0, 1)) * (Tilt.active ? 1.12 : 1) * (sf === 2 ? K.iceTurn : 1) * (P.hard ? TUNE.hardTurn : 1);
  P.heading -= st * tr * dt;
  P.carve = damp(P.carve, Math.abs(st) * clamp(spd / 14, 0, 1) * (P.hard ? 1.35 : 1), 8, dt);
  // skis: plant the inside pole when a hard turn starts
  if (RP.kind === 'ski') {
    const hard = Math.abs(st) > 0.5 && spd > 7, side = st > 0 ? 1 : -1;
    if (hard && P.poleSide !== side && P.poleCD <= 0) { P.poleSide = side; P.poleT = 0.4; P.poleCD = 0.4; }
    else if (Math.abs(st) < 0.18) P.poleSide = 0;
  }
  _f.set(Math.sin(P.heading), 0, Math.cos(P.heading)); _f.addScaledVector(n, -_f.dot(n)).normalize();
  // gravity along the slope; tucking makes you heavier going down (Tiny Wings dive)
  _t.set(0, -G_ACC, 0); _t.addScaledVector(n, G_ACC * n.y);
  const downAcc = _t.dot(_f);
  P.vel.addScaledVector(_t, dt * (P.tuck && downAcc > 0 ? TUNE.tuckGrav : 1) * (P.onWall ? 0.5 : 1)); // v8: a wall ride holds you up the bank
  if (P.onWall && Math.abs(ctl.steer) < 0.5) { // ...and lines you up along it (steer hard to peel off)
    const fl = Math.hypot(n.x, n.z); if (fl > 0.05) { let cx = -n.z / fl, cz = n.x / fl; if (cx * P.vel.x + cz * P.vel.z < 0) { cx = -cx; cz = -cz; } P.heading = dampAngle(P.heading, Math.atan2(cx, cz), 2.2, dt); }
  }
  // edge grip: scrub lateral slide, keep most of the energy
  const sp0 = P.vel.length();
  let vf = P.vel.dot(_f);
  if (vf < -0.5 && sp0 > 2) { P.heading = dampAngle(P.heading, Math.atan2(P.vel.x, P.vel.z), 5, dt); }
  _l.copy(P.vel).addScaledVector(_f, -vf); _l.addScaledVector(n, -_l.dot(n));
  P.vel.copy(_f).multiplyScalar(vf).addScaledVector(_l, Math.exp(-K.grip[sf] * dt));
  const sp1 = P.vel.length(); if (sp1 > 0.01) P.vel.multiplyScalar(lerp(sp1, sp0, P.hard ? 0.6 : TUNE.carryLat) / sp1);
  // drag + friction
  spd = P.vel.length();
  const cd = (P.tuck ? K.tuck : K.cd) / RP.spd;
  const mu = K.mu[sf] * (1 + P.carve * K.carveCost);
  let ns = Math.max(0, spd - (cd * spd * spd + mu * G_ACC * n.y) * dt);
  let push = 0;
  if (ns < 9) push += (9 - ns) * 2.4;                     // auto-assist: never stall
  if (P.boostT > 0) push += TUNE.boostPush;
  ns += push * dt;
  if (P.hard && ns > 12) ns -= TUNE.hardScrub * clamp((Math.abs(st) - hardAt) / (1 - hardAt + 1e-3) * 0.6 + 0.4, 0, 1) * dt;
  P.surge = P.boostT > 0 ? 1 : Math.max(0, P.surge - dt / TUNE.surgeT); // a boost's speed bleeds off over a couple of seconds
  const cap = lerp(VMAX, VBOOST, P.surge) * Math.min(1, RP.spd + 0.03);
  if (ns > cap) ns = Math.min(lerp(ns, cap, 1 - Math.exp(-4 * dt)), cap * 1.1);
  // mega run-in: ease toward the speed that makes a natural send land on the steep part of the landing
  if (W.megas.length) {
    const m = megaAt(P.pos.x, P.pos.z, 170);
    if (m && m.vIdeal && spd > 1 && (P.vel.x * m.hx + P.vel.z * m.hz) / spd > 0.7) {
      if (ns > m.vIdeal + 1) ns = lerp(ns, m.vIdeal, 1 - Math.exp(-1.3 * dt)); else if (ns < m.vIdeal - 2) ns += 3 * dt;
    }
  }
  if (spd > 0.05) P.vel.multiplyScalar(ns / spd); else P.vel.copy(_f).multiplyScalar(ns);
  // never ride uphill into a stall: swing toward the fall line when slow
  _fall.set(n.x, 0, n.z); const fl = _fall.length();
  if (fl > 0.04) { _fall.multiplyScalar(1 / fl); if (_fall.x * _f.x + _fall.z * _f.z < -0.15 && ns < 14) P.heading = dampAngle(P.heading, Math.atan2(_fall.x, _fall.z), 1.6, dt); }
  // move & follow terrain
  P.pos.addScaledVector(P.vel, dt);
  const h = W.height(P.pos.x, P.pos.z);
  P.groundT += dt; if (P.groundT > 0.35) P.bounceN = 0;
  P.load *= Math.exp(-7 * dt);
  if (P.pos.y <= h + 0.001) {
    W.normal(P.pos.x, P.pos.z, _n2);
    P.load += Math.max(0, -_n2.dot(P.vel)); // the slope coming up at you squeezes your legs
    const c = 1 - _n2.dot(n);
    if (c > 0.1 && _n2.dot(P.vel) > 0.5 && P.pos.y > h - 0.6 && (P.vel.y > Math.hypot(P.vel.x, P.vel.z) * 0.9 || nearLip(P.pos.x, P.pos.z))) { P.pos.y = h; P.leaveWhy = 'lip'; launch(); takeoff(); P.airT = 0; } // sharp lip edge: fly off, don't bend into the back face
    else { P.compress = Math.min(1, P.compress + c * 40); projectPreserve(P.vel, _n2, c > 0.05 ? 0.97 : 1); P.pos.y = h; }
  } else {
    const drop = P.pos.y - h;
    if (shouldLeave(drop, ns, h, dt)) {
      const crest = P.leaveWhy === 'crest', kick = crest && !P.tuck ? Math.min(TUNE.springMax, P.load * TUNE.spring) : 0;
      if (crest) P.vel.addScaledVector(n, kick);
      launch(P.leaveWhy !== 'lip'); takeoff();
    }
    else { W.normal(P.pos.x, P.pos.z, _n2); projectPreserve(P.vel, _n2); P.pos.y = h; }
  }
  P.compress = damp(P.compress, 0, 6, dt);
  P.airT = 0; P.above = 0;
}
function timeToGround() { // seconds until we meet the snow again: flies the arc ahead against the real slope (v10; it used to
  // assume flat ground under you, which on a steep run called a 2 s air "too low")
  const vx = P.vel.x, vy = P.vel.y, vz = P.vel.z, H = 0.1; let g0 = P.above;
  for (let t = H; t < 4; t += H) {
    const g = P.pos.y + vy * t - 0.5 * P.g * t * t - W.height(P.pos.x + vx * t, P.pos.z + vz * t);
    if (g <= 0) return t - H + H * clamp(g0 / Math.max(g0 - g, 1e-4), 0, 1);
    g0 = g;
  }
  return 4;
}
function settleRate(a, rate, period, tLeft, snap, which, dt) {
  const goalK = which + 'Goal', keepK = which + 'Keep';
  let goal = P[goalK];
  if (goal == null) {
    const near = Math.round(a / period) * period;
    goal = near;
    if (Math.abs(rate) > TUNE.commitRate) { // carry on round in the direction you were spinning
      const ahead = rate > 0 ? Math.ceil(a / period - 0.02) * period : Math.floor(a / period + 0.02) * period;
      const rem = Math.abs(ahead - a), t = rem / Math.max(Math.abs(rate), 4);
      if (t + 0.12 < tLeft && rem / period * TUNE.commitMin < tLeft) goal = ahead;
    }
    P[goalK] = goal; P[keepK] = Math.max(Math.abs(rate), 4);
  } else if (Math.abs(goal - a) / Math.max(P[keepK], 4) > tLeft + 0.05 && P.vel.y < 0) { // ran out of air: nearest instead
    goal = P[goalK] = Math.round(a / period) * period;
  }
  const d = goal - a;
  const want = Math.sign(d) * Math.min(Math.max(P[keepK] * 0.95, tLeft < 0.4 ? 9 : 0), Math.abs(d) * snap); // late save near the snow
  return damp(rate, want, 12, dt);
}
// MONSTER tricks (SSX On Tour): with the meter at yellow or better, tap BOOST in the air. A big named move with an
// extra full rotation and a cycling grab. Land it before it's done and you bail.
const MONSTERS = {
  board: ['Wild Thing', 'Thunder Fist', 'Kickflip Indy Air', 'Nose Bonk Massacre', 'The Gremlin', 'Rocket Air Lobster', 'Skeleton Key', 'Electric Mosh'],
  ski: ['Superman Daffy', 'Iron Cross Riot', 'Helicopter Hell', 'Spread Eagle Stomp', 'Mule Kick Madness', 'Back Scratcher Blitz'],
  sled: ['Sky Toboggan', 'Flying Squirrel', 'Kamikaze Lean', 'Rocket Pilot', 'Banshee Wail', 'Air Guitar Solo'],
};
function tryMonster() {
  if (P.monster || P.state !== 'ride' || P.grounded || P.grind || P.wall) return false;
  const hype = P.hypeT > 0;
  if (!hype && P.boost < TUNE.yellow) { Sound.sfx.back(); UI.trick('', 'NEED MORE BOOST', 2, 0); return false; }
  const tLeft = timeToGround(); if (tLeft < 0.75) { Sound.sfx.back(); return false; }
  const list = MONSTERS[RP.kind] || MONSTERS.board, name = list[Math.floor(rnd() * list.length)];
  const dur = clamp(tLeft - 0.3, 0.7, 1.25), dir = P.spinRate ? -Math.sign(P.spinRate) : (rnd() < 0.5 ? 1 : -1);
  P.monster = { t: 0, dur, name, rate: -dir * TAU / dur + P.spinRate * 0.3, g0: P.grabStyle };
  P.spinGoal = null; P.flipGoal = null;
  if (!hype) P.boost = Math.max(0, P.boost - TUNE.monsterCost);
  UI.trick(name.toUpperCase(), 'MONSTER TRICK!', 0, 3, false, true); FX.shake(0.25); Sound.sfx.huge(); Music.hit('trick', 1); UI.flash();
  return true;
}
function stepMonster(dt) {
  const m = P.monster; m.t += dt;
  P.grab = 1; P.grabbing = true; P.grabT += dt; P.grabStyle = (m.g0 + Math.floor(m.t / m.dur * 4)) % 4;
  if (m.t >= m.dur) { // done: hand the rotation back to the forgiving settle
    P.monsterDone = m; P.monster = null; P.spinKeep = Math.abs(P.spinRate); P.spinGoal = null; P.grabbing = false;
  }
}
function stepAir(dt) {
  const K = RP.k;
  // coyote time: a release just after leaving the ground still pops (but never stacks onto a kicker send)
  if (ctl.release && !P.popped && P.airT < 0.15 && P.popCD <= 0 && P.charge >= TUNE.chargeMin) {
    const pre = P.charge, pv = (TUNE.popBase + TUNE.popCharge * pre) * RP.air * K.pop;
    const lipLeave = P.leaveWhy === 'lip' && P.vel.y > 2;
    if (lipLeave && !P.mega) { // a late pop off a kicker lip: the SSX charge pop
      const add = TUNE.lipPop * (0.35 + 0.65 * pre) + 0.6;
      P.vel.y = Math.min(P.vel.y + add, KICK_VY * RP.air + TUNE.lipPop);
      if (P.airT < TUNE.lipWindow && pre > 0.6) { UI.trick('', 'PERFECT POP!', 0, 0); P.boost = clamp(P.boost + 0.03, 0, 1); }
    } else if (!P.mega) P.vel.y = Math.max(P.vel.y, Math.min(P.vel.y + pv, KICK_VY + 1.5));
    P.popped = true; P.hop = false; P.g = G_AIR; P.charge = 0; reAnchor(); P.popCD = 0.25; P.airPress = true; P.pre = pre; Sound.sfx.pop(pre);
  }
  P.airT += dt;
  P.vel.y -= P.g * dt; // plain gravity
  const sp = P.vel.length(); P.vel.multiplyScalar(1 - 0.0005 * sp * dt);
  const trk = RP.trk;
  const tGround = timeToGround(); // ballistic time to touchdown (terrain under you)
  if (P.duoBufT > 0) { if (!P.duo && !P.monster && P.airT > 0.05 && startDuo(P.duoBuf, tGround)) P.duoBufT = 0; }
  // a hop turns into a proper air (tricks on) when it gets big, or when you put a finger down for it
  if (P.hop && ((P.airT > 0.3 && tGround > 0.55) || (ctl.press && P.airPress))) { P.hop = false; P.carveIn = Math.abs(ctl.ax) > 0.16 && !ctl.press; reAnchor(); }
  if (P.carveIn && Math.abs(ctl.ax) < 0.16) P.carveIn = false; // you were carving when the bump threw you: straighten up before that input spins you
  const mon = P.monster || P.duo;
  const ax = mon || P.hop || P.carveIn ? 0 : Math.abs(ctl.ax) > 0.16 ? ctl.ax : 0, ay = mon || P.hop ? 0 : K.flip > 0 && Math.abs(ctl.ay) > 0.22 ? ctl.ay : 0;
  const period = K.period;
  const snap = P.vel.y < 0 && tGround < 0.45 ? 11 : 7;
  // v9 spins with momentum: let go of the stick mid-spin and you carry round to the NEXT half turn in that direction when
  // there's air left for it (SSX auto-finish), else settle on the NEAREST one (forwards or switch, never forced forwards)
  if (P.duo) stepDuo(dt, tGround);
  else if (mon) { P.spinRate = mon.rate; }
  else if (ax) { P.spinRate = damp(P.spinRate, -ax * K.spin * trk, TUNE.spinAcc, dt); P.spinGoal = null; P.spinKeep = Math.abs(P.spinRate); }
  else P.spinRate = settleRate(P.spin, P.spinRate, period, tGround, snap, 'spin', dt);
  if (P.duo) { /* driven by the trick */ }
  else if (ay) { P.flipRate = damp(P.flipRate, -ay * K.flip * trk, TUNE.spinAcc, dt); P.flipGoal = null; P.flipKeep = Math.abs(P.flipRate); }
  else P.flipRate = settleRate(P.flip, P.flipRate, TAU, tGround, snap - 1, 'flip', dt);
  if (!P.duo) { P.spin += P.spinRate * dt; P.flip += P.flipRate * dt; }
  if (P.monster) stepMonster(dt);
  // grab: hold still in the air
  if (!ctl.hold) P.airPress = true;
  const wantGrab = !mon && ((ctl.hold && P.airPress && ctl.still && !ax && !ay && P.airT > 0.12) || ctl.grabKey);
  if (ctl.hold && !P.airPress && P.vel.y < 4) P.vel.y -= P.g * 0.3 * dt; // still holding from the ground: dive (Tiny Wings)
  if (wantGrab && !P.grabbing) { P.grabbing = true; P.grabStyle = (P.grabStyle + 1) % 4; P.grabNames.push(GRABS[RP.kind][P.grabStyle]); }
  if (!wantGrab && !mon) P.grabbing = false;
  P.grab = damp(P.grab, P.grabbing ? 1 : 0, 14, dt);
  if (P.grabbing) P.grabT += dt;
  // v12 air steering: bend the flight path a little with tilt / drag / keys, tricks or not
  if (Math.abs(ctl.steer) > 0.05) { const hs = Math.hypot(P.vel.x, P.vel.z); if (hs > 1) { const ys = ctl.steer * (P.hop ? TUNE.hopSteer : P.mega || (ax && !Tilt.active) ? TUNE.airSteerSpin : TUNE.airSteer) * dt, yaw = Math.atan2(P.vel.x, P.vel.z) - ys; P.vel.x = Math.sin(yaw) * hs; P.vel.z = Math.cos(yaw) * hs; P.heading -= ys; } }
  if (P.hop) P.steerF = damp(P.steerF, ctl.steer, 8, dt);
  if (railCand.length) airRailMagnet(dt);
  P.pos.addScaledVector(P.vel, dt);
  if (P.pos.y > P.maxY) P.maxY = P.pos.y;
  const h = W.height(P.pos.x, P.pos.z);
  P.above = P.pos.y - h;
  P.maxAbove = Math.max(P.maxAbove, P.above);
  // slow-mo: rare. Only a big trick combo at the top of a mega send, at most once every 30 s
  if (!P.slowmoDone && P.mega && P.airT > 0.7 && P.vel.y < 1 && (Math.abs(P.spinRate) > 3 || Math.abs(P.flipRate) > 3) && (P.combo.n >= 2 || Math.abs(P.spin) > TAU || Math.abs(P.flip) > PI) && G.sim - (G.lastSlow || -99) > 30) {
    P.slowmoDone = true; G.lastSlow = G.sim; FX.slowmo(0.45); UI.flash(); Sound.sfx.huge();
  }
  if (!P.apexDone && P.above > 10 && P.vel.y < 0) P.apexDone = true;
  if (P.pos.y <= h) land(h);
}
function land(h) {
  P.pos.y = h; const n = P.n; W.normal(P.pos.x, P.pos.z, n); const K = RP.k; IN.sy = IN.y; // a flip drag still held at touchdown isn't a press: that takes a fresh drag
  const sp = P.vel.length(); const vn = P.vel.dot(n); const impact = Math.max(0, -vn) / (sp + 1e-3) * (P.mega ? 0.6 : 1); // mega landings are extra forgiving
  const period = K.period;
  if (P.duo && P.duo.t > P.duo.dur * 0.78) finishDuo(); // nearly round: you get it
  const tgt = Math.round(P.spin / period) * period; const remS = P.spin - tgt; const remF = wrapPi(P.flip);
  // what you spun by hand, on top of any two-finger tricks (those are scored on their own)
  const flips = Math.abs(Math.round(P.flip / TAU) - P.duoFlips), halves = Math.abs(Math.round(tgt / PI) - P.duoHalves);
  const didTrick = halves > 0 || flips > 0 || P.grabT > 0.2 || !!P.duo || P.duoLog.length > 0;
  P.groundT = 0; P.charge = ctl.hold && P.airPress && !(P.airT < 0.8 && (P.leaveWhy === 'crest' || P.leaveWhy === 'bounce')) ? -0.5 : ctl.hold ? P.charge : 0; // a finger put down in the air isn't a crouch yet
  P.lastAir = { info: P.leaveInfo, why: P.leaveWhy, x: Math.round(P.pos.x), z: Math.round(P.pos.z), t: P.airT, h: P.maxY - P.takeoffY, above: P.maxAbove, mega: P.mega ? P.mega.name : '', u: P.mega ? (P.pos.x - P.mega.x) * P.mega.hx + (P.pos.z - P.mega.z) * P.mega.hz : 0 };
  if (P.hop && !didTrick && P.airT >= 0.22 && P.airT < 0.8) { // v10: came off a bump and back down. No callout, just a thump (and maybe a skip)
    P.vel.addScaledVector(n, -vn); P.vel.setLength(sp * (1 - 0.12 * clamp(impact - 0.15, 0, 1))); P.grounded = true; P.spin = P.flip = 0;
    P.compress = Math.min(1, P.compress + Math.max(0, -vn) * 0.12);
    if (vn < -2.5) { Sound.sfx.land(1); FX.puffBurst(P.pos, SPRAY[W.surface(P.pos.x, P.pos.z)], 4); }
    bounce(-vn); return;
  }
  if (P.airT < 0.22 && !didTrick) { // micro hop: no fuss
    P.vel.addScaledVector(n, -vn); P.vel.setLength(sp * (impact < 0.5 ? 1 : 0.9)); P.grounded = true; P.spin = P.flip = 0; return;
  }
  // short hops: extra forgiving. v10: and an air you didn't ask for never bails you on a half-finished spin
  const tol = P.airT < 1.2 ? 0.35 : !P.popped && P.leaveWhy !== 'lip' && P.leaveWhy !== 'grind' ? 0.3 : 0.1;
  if (P.monster) { const m = P.monster; if (m.t > m.dur * 0.8) { P.monsterDone = m; P.monster = null; } } // nearly done: you get it
  const bad = !!P.monster || !!P.duo || Math.abs(remS) > K.land + tol || Math.abs(remF) > 1.25 + tol || (P.grab > 0.8 && P.airT > 0.6 && impact > 0.75);
  P.grounded = true;
  if (bad) P.lastBad = { remS: +remS.toFixed(2), remF: +remF.toFixed(2), impact: +impact.toFixed(2), grab: +P.grab.toFixed(2), mon: !!P.monster, duo: !!P.duo, air: +P.airT.toFixed(2), rate: +P.spinRate.toFixed(1) };
  if (bad && P.invuln <= 0) { P.spin = P.flip = 0; clearSwitch(); P.wipeWhy = 'land'; wipeout(); return; }
  // v9 landing quality: PERFECT (clean, rotation finished, not grabbing) / GOOD / SLOPPY. Perfect gives a speed kick.
  const PF = TUNE.perfect;
  const q = impact < PF.impact && Math.abs(remS) < PF.rot && Math.abs(remF) < 0.45 && P.grab < 0.5 ? 0 : impact < 0.66 && Math.abs(remS) < 0.9 ? 1 : 2;
  P.vel.addScaledVector(n, -vn);
  let ts = P.vel.length();
  ts = q === 0 ? ts * 1.02 + PF.speed + Math.max(0, -vn) * 0.15 : q === 1 ? ts * 0.98 : ts * 0.82;
  if (ts > 0.1) P.vel.setLength(Math.min(ts, VBOOST));
  if (ts > 2) P.heading = Math.atan2(P.vel.x, P.vel.z);
  // v7: lock to the nearest 180 and KEEP it. An odd number of half turns flips your stance: land a 180 and you ride
  // switch (model turned round, steering unchanged) until another odd spin brings you back.
  const odd = Math.round(Math.abs(tgt) / PI) % 2 === 1;
  if (odd) P.sw = !P.sw;
  P.swOff = P.sw ? PI : 0; P.swT = 0;
  const fakie = odd && P.sw;
  P.yawVis = remS; // only the small residual eases out
  P.spin = 0; P.flip = 0; P.spinRate = 0; P.flipRate = 0; P.compress = 1; P.lastQuality = q; P.landFlash = 1;
  Sound.sfx.land(q); if (q === 0 && P.airT > 0.6) FX.kick(0.7);
  FX.puffBurst(P.pos, SPRAY[W.surface(P.pos.x, P.pos.z)], q === 2 ? 14 : 8);
  if (q === 2) FX.shake(0.35);
  P.jumps++;
  scoreJump(halves, flips, Math.sign(P.flip || remF) || 1, q, P.swTake, impact, fakie, classifyTransfer());
  Events.onLand(q);
  P.duoLog.length = 0; P.duoHalves = P.duoFlips = 0;
  if (q > 0) bounce(-vn);
}
function bounce(vin) { // v10: a hard hit rebounds. Crouch to soak it up
  if (P.state !== 'ride' || P.tuck || (ctl.hold && Math.abs(ctl.steer) < TUNE.tuckSteer) || P.bounceN >= 2) return;
  const up = Math.min(TUNE.bounceMax, (vin - TUNE.bounceMin) * TUNE.bounce); if (up < 0.5) return;
  const c = P.compress, k = P.bounceN; launch(true); P.bounceN = k + 1; P.compress = c;
  P.vel.addScaledVector(P.n, up); P.pos.y += 0.03; P.leaveWhy = 'bounce';
  P.takeoffY = P.maxY = P.pos.y; P.takeDir = null; P.takeLip = null; P.takeSpine = null; P.runFall = null;
}
// ---------------------------------------------------------------- v10 TWO-FINGER TRICKS
// Two fingers down in the air, swipe each one up / down / left / right: 16 pairs (left finger first), 16 tricks.
//   sp = half turns (+ = left), fl = flips (+ = back), ro = barrel rolls (+ = right shoulder down), arm = arm pose, d = seconds
const DUO = {
  UU: { sp: 0, fl: 2, ro: 0, arm: 3, grab: -1, d: 1.0, pts: 1500, n: ['Double Backflip', 'Double Backflip', 'Double Loop'] },
  DD: { sp: 0, fl: -2, ro: 0, arm: 3, grab: -1, d: 1.0, pts: 1500, n: ['Double Frontflip', 'Double Frontflip', 'Double Nosedive'] },
  LL: { sp: 4, fl: 0, ro: 0, arm: 3, grab: 1, d: 0.85, pts: 1200, n: ['Melon 720', 'Mute 720', 'Superman 720'] },
  RR: { sp: -4, fl: 0, ro: 0, arm: 3, grab: 0, d: 0.85, pts: 1200, n: ['Indy 720', 'Safety 720', 'No Hands 720'] },
  UD: { sp: 0, fl: 0, ro: 2, arm: 2, grab: -1, d: 0.95, pts: 1400, n: ['Barrel Roll Right', 'Barrel Roll Right', 'Barrel Roll Right'] },
  DU: { sp: 0, fl: 0, ro: -2, arm: 2, grab: -1, d: 0.95, pts: 1400, n: ['Barrel Roll Left', 'Barrel Roll Left', 'Barrel Roll Left'] },
  LR: { sp: 0, fl: 1, ro: 0, arm: 1, grab: -1, split: 1, d: 0.85, pts: 1100, n: ['Superman Layout', 'Spread Eagle Flip', 'Flying Squirrel Flip'] },
  RL: { sp: 0, fl: 3, ro: 0, arm: 3, grab: -1, ball: 1, d: 1.15, pts: 2100, n: ['Cannonball Triple', 'Cannonball Triple', 'Cannonball Triple'] },
  UL: { sp: 4, fl: 1, ro: 0, arm: 2, grab: -1, d: 0.95, pts: 1600, n: ['Rodeo 720', 'Cork 720', 'Tornado 720'] },
  UR: { sp: -4, fl: 1, ro: 0, arm: 2, grab: -1, d: 0.95, pts: 1600, n: ['Backside Rodeo 720', 'Flatspin 720', 'Twister 720'] },
  DL: { sp: 4, fl: -1, ro: 0, arm: 2, grab: -1, d: 0.95, pts: 1600, n: ['Misty 720', 'Misty 720', 'Corkscrew Dive'] },
  DR: { sp: -4, fl: -1, ro: 0, arm: 2, grab: -1, d: 0.95, pts: 1600, n: ['Underflip 720', 'Bio 720', 'Death Spiral'] },
  LU: { sp: 2, fl: 0, ro: -1, arm: 1, grab: 2, d: 0.8, pts: 1300, n: ['Method Roll 360', 'Japan Roll 360', 'Kick Out Roll 360'] },
  RU: { sp: -2, fl: 0, ro: 1, arm: 1, grab: 3, d: 0.8, pts: 1300, n: ['Stalefish Roll 360', 'Tail Roll 360', 'Tweak Roll 360'] },
  LD: { sp: 0, fl: -1, ro: -1, arm: 0, grab: -1, split: 1, d: 0.9, pts: 1450, n: ['Haakon Roll', 'Iron Cross Roll', 'Kamikaze Roll'] },
  RD: { sp: 0, fl: -1, ro: 1, arm: 0, grab: -1, split: 1, d: 0.9, pts: 1450, n: ['Crippler Roll', 'Daffy Roll', 'Banshee Roll'] },
};
const ARROW = { U: '↑', D: '↓', L: '←', R: '→' };
function clearDuo() { P.duo = null; P.duoLog.length = 0; P.duoHalves = P.duoFlips = 0; P.roll = 0; }
function startDuo(key, tLeft) { // true = the gesture is used up
  const D = DUO[key]; if (!D) return true;
  if (tLeft < D.d * 0.62) { if (P.airT > 0.25 || P.popped) { UI.trick('', 'TOO LOW!', 2, 0); Sound.sfx.back(); return true; } return false; }
  const s0 = P.spin, f0 = P.flip, trk = RP.trk;
  const sB = Math.round(s0 / PI) * PI, fB = Math.round(f0 / TAU) * TAU;
  P.duo = { key, D, t: 0, dur: clamp(Math.min(D.d * 1.2 / trk, tLeft - 0.2), D.d * 0.5, D.d * 1.2), name: D.n[RP.kind === 'ski' ? 1 : RP.kind === 'sled' ? 2 : 0],
    s0, f0, s1: sB + D.sp * PI, f1: fB + D.fl * TAU, r1: D.ro * TAU };
  P.hop = false; P.grabbing = false; if (D.grab >= 0) P.grabStyle = D.grab;
  P.spinGoal = P.flipGoal = null;
  FX.kick(0.6); Sound.sfx.whoosh(true); Music.hit('trick', 0.6);
  return true;
}
function stepDuo(dt, tLeft) {
  const m = P.duo, D = m.D;
  // running out of air: whip round faster (up to half as fast again) rather than case it
  const rem = m.dur - m.t; m.t += dt * clamp(rem / Math.max(tLeft - 0.05, 0.05), 1, 1.5);
  const k = clamp(m.t / m.dur, 0, 1), e = k + Math.sin(k * TAU) * -0.09; // eases in and out, always finishes square
  const s = lerp(m.s0, m.s1, e), f = lerp(m.f0, m.f1, e);
  P.spinRate = (s - P.spin) / dt; P.flipRate = (f - P.flip) / dt; P.spin = s; P.flip = f; P.roll = m.r1 * e;
  if (k >= 1) finishDuo();
}
function finishDuo() {
  const m = P.duo, D = m.D; P.duo = null; P.spin = m.s1; P.flip = m.f1; P.roll = 0; P.spinRate = P.flipRate = 0; P.spinKeep = P.flipKeep = 0; P.spinGoal = m.s1; P.flipGoal = m.f1;
  const again = P.duoLog.some(d => d.key === m.key);
  P.duoLog.push({ key: m.key, name: m.name, pts: D.pts * (again ? 0.4 : 1) }); P.duoHalves += D.sp; P.duoFlips += D.fl;
}
function duoPoints() { // chaining different ones in a single air pays extra
  let s = 0; for (const d of P.duoLog) s += d.pts; return s * (1 + 0.25 * Math.max(0, new Set(P.duoLog.map(d => d.key)).size - 1)) * (0.7 + 0.3 * RP.trk);
}
const duoNames = () => P.duoLog.length > 2 ? P.duoLog.length + ' Trick Chain' : P.duoLog.map(d => d.name).join(' + ');
function trickName(halves, flips, flipDir) {
  const deg = halves * 180, kind = RP.kind;
  let s = '';
  if (flips > 0) {
    const mult = ['', '', 'Double ', 'Triple ', 'Quad '][Math.min(flips, 4)];
    if (halves >= 1) s = mult + (kind === 'ski' ? (flipDir > 0 ? 'Cork ' : 'Misty ') : (flipDir > 0 ? 'Rodeo ' : 'Cork ')) + deg;
    else s = mult + (flipDir > 0 ? 'Backflip' : 'Frontflip');
  } else if (halves > 0) s = kind === 'sled' ? deg + ' Spinner' : String(deg);
  return s;
}
function scoreJump(halves, flips, flipDir, q, sw, impact, fakie, transfer) {
  let pts = 0;
  pts += SPIN_PTS[Math.min(halves, SPIN_PTS.length - 1)] * RP.k.spinPts;
  pts += flips * 650 + Math.max(0, flips - 1) * 450;
  const grabbed = P.grabT > 0.2;
  if (grabbed) pts += 150 + P.grabT * (RP.kind === 'sled' ? 460 : 380);
  if (P.airT > 0.9) pts += (P.airT - 0.7) * 200;
  let name = trickName(halves, flips, flipDir);
  if (grabbed) { const gn = [...new Set(P.grabNames)].slice(0, 2).join(' '); name = (name ? name + ' ' : '') + (P.grabT > 1.1 && RP.kind !== 'sled' ? 'Tweaked ' : '') + gn; }
  if (transfer) { name = transfer + (name ? ' ' + name : ''); pts += 300; }
  if (!name && P.airT > 1.3) name = P.airT > 2.2 ? 'Huge Air' : 'Big Air';
  if (sw && name) { name = 'Switch ' + name; pts *= 1.2; } // taken off switch: harder, +20 %
  if (fakie && name) { name += RP.kind === 'board' ? ' to Fakie' : RP.kind === 'ski' ? ' to Switch' : ' Backwards'; pts += 120; }
  if (P.maxAbove > 5) pts += (P.maxAbove - 5) * 40;
  const bigAir = Events.cur && Events.cur.type === 'bigair' && Events.phase === 'run';
  pts = Math.round(pts * [1.25, 1, 0.6][q] * (bigAir ? 2 : 1) * (P.hypeT > 0 ? 1.25 : 1) / 10) * 10;
  const qText = ['PERFECT!', 'GOOD', 'SLOPPY'][q];
  const mon = P.monsterDone; P.monsterDone = null;
  if (mon) { pts += Math.round(TUNE.monsterPts * (P.hypeT > 0 ? 1.5 : 1) * RP.trk * [1.2, 1, 0.7][q] / 10) * 10; name = mon.name + (name ? ' + ' + name : ''); }
  const duo = P.duoLog.length;
  if (duo) { pts += Math.round(duoPoints() * [1.25, 1, 0.6][q] * (bigAir ? 2 : 1) * (P.hypeT > 0 ? 1.25 : 1) / 10) * 10; name = duoNames() + (name && name !== 'Big Air' && name !== 'Huge Air' ? ' + ' + name : ''); }
  if (pts > 0 && name) {
    addCombo(name, pts);
    const big = pts >= 2500 || (P.mega && P.airT > 2) || !!mon || duo > 1;
    UI.trick(name, '+' + pts + '  ' + qText, q, halves + flips * 2 + duo * 2 + (grabbed ? 1 : 0), false, big);
    if (big) { FX.shake(0.25); FX.puffBurst(P.pos, 'confetti', 14); }
    Sound.sfx.trick(Math.min(6, halves + flips * 2));
    Music.hit(halves + flips + duo + (grabbed ? 1 : 0) > 0 ? 'trick' : 'land', clamp(pts / 3000, 0.2, 1));
    Events.onTrick(pts, name, P.airT);
  } else if (P.airT > 0.6) { UI.trick('', qText, q, 0); if (q === 0 && P.airT > 1) Music.hit('land'); }
  P.boost = clamp(P.boost + pts / TUNE.trickFill * (mon ? 0.4 : 1) + (q === 0 ? TUNE.perfect.boost : q === 1 ? TUNE.good.boost : 0) + P.airT * 0.01, 0, 1);
}
function addCombo(name, pts) {
  const c = P.combo; c.pts += pts; c.n++; c.mult = Math.min(6, c.n); c.t = TUNE.comboT; c.last = name; c.press = false;
}
function bankCombo() {
  const c = P.combo; if (c.pts <= 0) { c.mult = 0; c.n = 0; return; }
  const total = Math.round(c.pts * Math.max(1, c.mult));
  P.score += total; if (c.mult >= 3) { UI.bank(total, c.mult); Sound.sfx.banner(); } else UI.bank(total, c.mult);
  Events.onBank(total);
  c.pts = 0; c.mult = 0; c.n = 0; c.t = 0;
}
const WIPE_WORDS = ['BONK!', 'SPLAT!', 'YARD SALE!', 'OOF!', 'FACE PLANT!', 'EAT SNOW!', 'BAILED!'];
function wipeout() {
  if (P.state === 'wipe') return;
  P.state = 'wipe'; P.press = 0; P.wipeT = 1.15; P.grind = null; P.wall = null; P.grounded = true; P.grab = 0; clearDuo(); P.hop = false; P.charge = 0; P.monster = null; P.monsterDone = null; P.hard = P.tuck = false;
  if (P.hypeT > 0) { P.hypeT = 0; P.boost = 0.35; UI.trick('', 'HYPE LOST', 2, 0); }
  if (P.combo.pts > 0) UI.trick('COMBO LOST', '', 2, 0);
  P.combo.pts = 0; P.combo.mult = 0; P.combo.t = 0; P.combo.n = 0;
  UI.trick(WIPE_WORDS[Math.floor(rnd() * WIPE_WORDS.length)], '', 2, 0, true);
  Sound.sfx.wipe(); FX.shake(0.6); FX.puffBurst(P.pos, SPRAY[P.surface], 16);
  P.boost = Math.max(0, P.boost - 0.08);
  Events.onWipe();
}
function stepWipe(dt) {
  P.wipeT -= dt;
  const n = P.n; W.normal(P.pos.x, P.pos.z, n);
  _t.set(0, -G_ACC, 0); _t.addScaledVector(n, G_ACC * n.y);
  P.vel.addScaledVector(_t, dt * 0.6); P.vel.multiplyScalar(Math.exp(-1.6 * dt));
  P.pos.addScaledVector(P.vel, dt);
  const h = W.height(P.pos.x, P.pos.z); P.pos.y = h; projectPreserve(P.vel, n);
  collide();
  if (P.wipeT <= 0) {
    P.state = 'ride';
    const sp = P.vel.length(); _fall.set(n.x, 0, n.z);
    P.heading = sp > 3 ? Math.atan2(P.vel.x, P.vel.z) : (_fall.lengthSq() > 0.001 ? Math.atan2(_fall.x, _fall.z) : P.heading);
    forwardOf(_f); _f.addScaledVector(n, -_f.dot(n)).normalize(); P.vel.copy(_f).multiplyScalar(Math.max(sp, 12));
    P.invuln = 1.3; P.yawVis = 0; clearSwitch();
  }
}
function tryGrind() {
  if (P.state !== 'ride' || P.grind || P.wall) return false;
  const p = P.pos, v = P.vel; const sp = v.length(); if (sp < 4) return false;
  for (const r of railCand) {
    _t.copy(p).sub(r.a); let t = _t.dot(r.dir);
    if (t < (r.prev ? -0.05 : 0.3) || t > r.len - (r.next ? -0.05 : 0.5)) continue;
    t = clamp(t, 0, r.len);
    const cx = r.a.x + r.dir.x * t, cy = r.a.y + r.dir.y * t, cz = r.a.z + r.dir.z * t;
    const dxz = Math.hypot(p.x - cx, p.z - cz), dy = p.y - cy;
    const wide = r.kind === 'box' ? Math.max(0.9, r.width * 0.5 + 0.45) : 1.0;
    // v8: a little more forgiving from the air (SSX-style magnet), strict when rolling into it on the ground
    if (dxz > (P.grounded ? wide : wide + 0.6) || dy < -0.7 || dy > (P.grounded ? 1.3 : 1.9)) continue;
    const along = v.dot(r.dir); if (Math.abs(along) < 0.5 * sp) continue;
    if (!P.grounded && v.y > 2.5) continue;
    P.grind = r; P.gt = t; P.gdir = Math.sign(along); P.gs = Math.max(8, Math.abs(along) * 0.95 + 1); P.grindT = 0; P.grindLen = 0; P.grindSegs = 1; P.grindBend = 0; P.grindUp = r.dir.y * P.gdir > 0.025; P.grindRainbow = r.kind === 'rainbow';
    P.grindKind = r.kind; P.grindName = r.name;
    if (!P.grounded) { const per = RP.k.period; P.spin = Math.round(P.spin / per) * per; if (Math.round(Math.abs(P.spin) / PI) % 2 === 1) P.sw = !P.sw; P.swOff = P.sw ? PI : 0; }
    // the style you come in with: drag/tilt hard to one side for a boardslide, straight for a 50-50
    P.gStyle = RP.kind === 'sled' ? 0 : Math.abs(ctl.ax) > 0.35 ? Math.sign(ctl.ax) : (r.kind === 'box' && RP.kind !== 'ski' ? 0 : (RP.kind === 'ski' ? 1 : 0));
    P.gYaw = P.gStyle * PI / 2 * (RP.kind === 'ski' ? 1 : 1);
    bankDuo(); P.grounded = false; P.flip = 0; P.yawVis = 0; P.spin = 0;
    Sound.sfx.land(1); Sound.sfx.clank && Sound.sfx.clank(r.kind === 'box');
    return true;
  }
  return false;
}
function bankDuo() { // came down on a rail or a wall: finished two-finger tricks still count
  if (P.duoLog.length) { const pts = Math.round(duoPoints() / 10) * 10, nm = duoNames(); addCombo(nm, pts); P.boost = clamp(P.boost + pts / TUNE.trickFill, 0, 1); Events.onTrick(pts, nm, P.airT); UI.trick(nm, '+' + pts, 1, 2); }
  clearDuo(); P.hop = false;
}
function airRailMagnet(dt) { // SSX-style: a rail or box you're dropping onto pulls you onto its line (sideways only, a little)
  const p = P.pos, hs = Math.hypot(P.vel.x, P.vel.z); if (hs < 5 || P.vel.y > 3) return;
  let best = null, bl = 0, bd = 9;
  for (const r of railCand) {
    const dh = Math.hypot(r.dir.x, r.dir.z); if (dh < 0.3) continue;
    const ux = r.dir.x / dh, uz = r.dir.z / dh; if (Math.abs((P.vel.x * ux + P.vel.z * uz) / hs) < 0.8) continue;
    const t = (p.x - r.a.x) * r.dir.x + (p.y - r.a.y) * r.dir.y + (p.z - r.a.z) * r.dir.z; if (t < 0 || t > r.len) continue;
    const cy = r.a.y + r.dir.y * t, dy = p.y - cy; if (dy < -0.3 || dy > 4.5) continue;
    const lat = (p.x - r.a.x) * uz - (p.z - r.a.z) * ux; if (Math.abs(lat) > 3.2 || Math.abs(lat) > bd) continue;
    best = r; bl = lat; bd = Math.abs(lat);
  }
  if (!best) return;
  const dh = Math.hypot(best.dir.x, best.dir.z), ux = best.dir.x / dh, uz = best.dir.z / dh;
  const vlat = P.vel.x * uz - P.vel.z * ux, want = -bl * 3.2, dv = (want - vlat) * (1 - Math.exp(-6 * dt));
  P.vel.x += uz * dv; P.vel.z -= ux * dv;
}
function grindName() {
  const k = RP.kind, box = P.grindKind === 'box', st = P.gStyle;
  let nm;
  if (k === 'sled') nm = box ? 'Box Ride' : 'Rail Ride';
  else if (k === 'ski') nm = st ? (box ? 'Box Slide' : 'Rail Slide') : (box ? 'Box Ride' : 'Straight Slide');
  else nm = st === 0 ? (box ? 'Box 50-50' : '50-50 Grind') : (st > 0) !== P.sw ? (box ? 'Box Boardslide' : 'Boardslide') : (box ? 'Box Lipslide' : 'Lipslide');
  if (P.grindRainbow) nm = 'Rainbow ' + nm;
  else if (P.grindBend > 0.25 || P.grindKind === 'kink') nm = (P.grindSegs > 2 ? 'Multi-Kink ' : 'Kinked ') + nm;
  if (P.grindLen > 28) nm = 'Long ' + nm;
  if (P.sw) nm = 'Switch ' + nm;
  return nm;
}
function stepGrind(dt) {
  let r = P.grind;
  P.grindT += dt;
  // drag (or tilt flick) mid-grind swaps style: straight 50-50 <-> boardslide
  if (RP.kind !== 'sled') { const want = Math.abs(ctl.ax) > 0.55 ? Math.sign(ctl.ax) : null; if (want != null && want !== P.gStyle && P.grindT > 0.15 && !(P.gSwapT > 0)) { P.gStyle = P.gStyle === 0 ? want : 0; P.gSwapT = 0.35; Sound.sfx.click(); } }
  if (P.gSwapT > 0) P.gSwapT -= dt;
  P.gYaw = damp(P.gYaw || 0, P.gStyle * PI / 2, 16, dt);
  P.gs += (-G_ACC * r.dir.y * P.gdir * 0.9 - 0.6 + (P.boostT > 0 ? 22 : 0)) * dt;
  P.gs = clamp(P.gs, 7, 60);
  const step = P.gs * P.gdir * dt; P.gt += step; P.grindLen += Math.abs(step);
  // carry on round kinks and curves: hop onto the linked piece
  for (let guard = 0; guard < 4 && (P.gt > r.len || P.gt < 0); guard++) {
    const fwd = P.gt > r.len, nx = fwd ? r.next : r.prev; if (!nx) break;
    const over = fwd ? P.gt - r.len : -P.gt, flip = fwd ? r.nextFlip : r.prevFlip;
    const oldDy = r.dir.y * P.gdir;
    if (flip) P.gdir = -P.gdir;
    P.gt = P.gdir > 0 ? over : nx.len - over;
    const newDy = nx.dir.y * P.gdir; P.grindBend += Math.acos(clamp(r.dir.dot(nx.dir) * (flip ? -1 : 1), -1, 1));
    if (newDy > 0.025) P.grindUp = true;
    if (newDy < -0.025 && P.grindUp && P.grindSegs >= 2) P.grindRainbow = true; // up and over: a rainbow
    r = P.grind = nx; P.grindSegs++;
  }
  P.pos.copy(r.a).addScaledVector(r.dir, clamp(P.gt, 0, r.len)); P.pos.y += r.kind === 'box' ? 0.04 : 0.06;
  P.vel.copy(r.dir).multiplyScalar(P.gs * P.gdir);
  P.heading = Math.atan2(P.vel.x, P.vel.z);
  if (G.frame % 3 === 0) FX.puff(P.pos, r.kind === 'box' ? 'snow' : 'spark');
  const off = P.gt < 0 || P.gt > r.len, jump = ctl.release;
  if (off || jump) {
    P.grind = null;
    const pts = Math.round((140 + P.grindT * 300 + P.grindLen * 6 + (P.grindSegs - 1) * 120 + (P.grindRainbow ? 250 : 0)) / 10) * 10;
    const nm = grindName();
    addCombo(nm, pts); UI.trick(nm, '+' + pts, 1, 1 + (P.grindSegs > 1 ? 1 : 0)); P.boost = clamp(P.boost + 0.05 + P.grindT * 0.04, 0, 1);
    Events.onTrick(pts, nm, 0);
    P.leaveWhy = 'grind'; launch(); P.charge = 0; P.vel.y += jump ? 5.5 : 1.2;
    // style yaw carries into the air and eases out (nearest 180 kept: a boardslide pops back to the way you came on)
    P.yawVis = 0; P.spin = wrapPi(P.gYaw || 0); P.gYaw = 0;
    if (jump) { P.vel.x += -Math.cos(P.heading) * ctl.steer * 3; P.vel.z += Math.sin(P.heading) * ctl.steer * 3; Sound.sfx.pop(0.5); }
    P.pos.y += 0.1;
  }
}
// ---- v8 wall rides (MAP.wallRides data). Hit a wall at speed, roughly along it, and you ride the face.
const _wl = { d: 0, t: 0, side: 1 };
function wallNear(w, x, z) { // signed distance from the face (on its riding side), distance along
  const dx = x - w.ax, dz = z - w.az, t = dx * w.ux + dz * w.uz; let d = dx * w.nx + dz * w.nz, side = 1;
  if (d < 0 && w.two) { d = -d; side = -1; }
  _wl.d = d; _wl.t = t; _wl.side = side; return _wl;
}
let wallCand = [];
function tryWall() {
  if (P.state !== 'ride' || P.grind || P.wall || !W.walls.length || P.wallCD > 0) return false;
  const hs = Math.hypot(P.vel.x, P.vel.z); if (hs < 9) return false;
  for (const w of wallCand) {
    const q = wallNear(w, P.pos.x, P.pos.z); if (q.d < -0.2 || q.d > 1.4 || q.t < 0.5 || q.t > w.len - 1) continue;
    const base = wallBase(w, q.t); if (P.pos.y < base - 0.6 || P.pos.y > base + w.h - 0.8) continue;
    const nx = w.nx * q.side, nz = w.nz * q.side;
    const along = P.vel.x * w.ux + P.vel.z * w.uz, into = -(P.vel.x * nx + P.vel.z * nz);
    if (Math.abs(along) < hs * 0.5 || into < -1) continue;
    P.wall = { w, side: q.side, nx, nz, dir: Math.sign(along), t: q.t, y: Math.max(0, P.pos.y - base), vy: Math.max(P.vel.y, 0) + Math.max(0, into) * 0.55 + (P.grounded ? 2.5 : 0.5), v: Math.abs(along), T: 0 };
    bankDuo(); P.grounded = false; P.spin = Math.round(P.spin / PI) * PI; P.flip = 0; P.yawVis = 0; P.spinRate = P.flipRate = 0;
    P.airT = 0; Sound.sfx.land(1); FX.puffBurst(P.pos, 'snow', 6);
    return true;
  }
  return false;
}
function stepWall(dt) {
  const s = P.wall, w = s.w; s.T += dt;
  s.vy -= G_AIR * 0.55 * dt;                       // the wall holds you up a bit (SSX wall rides)
  s.v = Math.max(6, s.v - (0.4 + 0.004 * s.v * s.v) * dt + (P.boostT > 0 ? 14 * dt : 0));
  s.t += s.v * s.dir * dt; s.y += s.vy * dt;
  const base = wallBase(w, clamp(s.t, 0, w.len));
  P.pos.set(w.ax + w.ux * s.t + s.nx * 0.45, base + Math.max(0, s.y), w.az + w.uz * s.t + s.nz * 0.45);
  P.vel.set(w.ux * s.v * s.dir, s.vy, w.uz * s.v * s.dir);
  P.heading = Math.atan2(P.vel.x, P.vel.z);
  if (G.frame % 4 === 0) FX.puff(_lt.set(P.pos.x - s.nx * 0.3, P.pos.y + 0.2, P.pos.z - s.nz * 0.3), 'snow');
  const jump = ctl.release && s.T > 0.08, offEnd = s.t < 0 || s.t > w.len, over = s.y > w.h - 0.3, down = s.y <= 0 && s.vy < 0;
  if (jump || offEnd || over || down) {
    P.wall = null; P.wallCD = 0.5;
    if (s.T > 0.25) {
      const pts = Math.round((180 + s.T * 380 + (jump ? 120 : 0)) / 10) * 10, nm = (P.sw ? 'Switch ' : '') + 'Wall Ride';
      addCombo(nm, pts); UI.trick(nm, '+' + pts, 1, 2); P.boost = clamp(P.boost + 0.06 + s.T * 0.04, 0, 1); Events.onTrick(pts, nm, 0);
    }
    if (down) { P.pos.y = W.height(P.pos.x, P.pos.z); P.vel.x += s.nx * 2; P.vel.z += s.nz * 2; P.grounded = true; P.airT = 0; return; }
    P.leaveWhy = 'wall'; launch();
    if (jump) { P.vel.x += s.nx * 6; P.vel.z += s.nz * 6; P.vel.y = Math.max(P.vel.y, 0) + 5.5; Sound.sfx.pop(0.6); }
    else { P.vel.x += s.nx * 1.5; P.vel.z += s.nz * 1.5; }
    P.takeFall = null;
  }
}
// ---- v8 hip / spine transfers + terrain wall rides (steep natural walls, pipe walls, gully sides)
function classifyTransfer() { // called on landing after real air
  if (P.airT < (P.takeSpine ? 0.3 : 0.55) || !P.takeDir) return '';
  const lip = P.takeLip;
  if (P.takeSpine) { const sp = P.takeSpine, v = (P.pos.x - sp.x) * sp.hz - (P.pos.z - sp.z) * sp.hx; if (Math.sign(v) !== P.takeSide && Math.abs(v) > 1.2 && Math.abs(v) < 16) return 'Spine Transfer'; }
  if (lip && lip.type === 'spine') return 'Spine Transfer';
  if (lip && lip.type === 'hip') return 'Hip Transfer';
  // geometric hip: off a real lip, the landing falls away ~90 deg from the run-in's fall line (not just a traverse hop)
  if (!lip || !P.runFall) return '';
  const n = P.n, fl = Math.hypot(n.x, n.z); if (fl < 0.25) return '';
  const c = (n.x * P.runFall.x + n.z * P.runFall.z) / fl;
  return c < 0.42 && c > -0.42 ? 'Hip Transfer' : '';
}
function terrainWall(dt) { // grounded on a steep bank / wall / pipe wall, moving along it: that's a wall ride too
  if (!P.grounded || P.grind || P.state !== 'ride') { if (P.twT > 0.6) awardTerrainWall(); P.twT = 0; P.onWall = false; return; }
  const n = P.n, hs = Math.hypot(P.vel.x, P.vel.z), fl = Math.hypot(n.x, n.z);
  let ok = false; P.onWall = false;
  if (n.y < 0.8 && hs > 9 && fl > 0.01) {
    const fx = n.x / fl, fz = n.z / fl, across = Math.abs((P.vel.x * fx + P.vel.z * fz) / hs);
    if (across < 0.65) {
      // a wall is a local steep band: flatter above it (the lip) or below it (the floor). A long steep face is just a slope.
      let near = false; for (const b of W.wallBanks) { const dx = b.x - P.pos.x, dz = b.z - P.pos.z; if (dx * dx + dz * dz < 4900) { near = true; break; } } // a built wall-ride bank
      if (near) ok = P.onWall = true; // built bank: the wall-ride assist holds you on it
      else { const tan = fl / n.y, h = P.pos.y, up = W.height(P.pos.x - fx * 7, P.pos.z - fz * 7) - h, dn = h - W.height(P.pos.x + fx * 7, P.pos.z + fz * 7); ok = up < tan * 7 * 0.55 || dn < tan * 7 * 0.45; }
    }
  }
  if (!ok) P.onWall = false;
  if (ok) P.twT = (P.twT || 0) + dt;
  else { if (P.twT > 0.6) awardTerrainWall(); P.twT = 0; }
}
function awardTerrainWall() {
  if (G.sim - (P.twLast || -9) < 1.2) return;
  let bank = null, bd = 160 * 160; for (const b of W.banks) { const d = (b.x - P.pos.x) ** 2 + (b.z - P.pos.z) ** 2; if (d < bd) { bd = d; bank = b; } }
  if (bank && bank.berm && P.twT < 1.4) return; // carving a berm is just good riding
  P.twLast = G.sim;
  const pts = Math.round((120 + P.twT * 300) / 10) * 10, nm = (P.sw ? 'Switch ' : '') + 'Wall Ride';
  addCombo(nm, pts); UI.trick(nm, '+' + pts, 1, 1); P.boost = clamp(P.boost + 0.04, 0, 1); Events.onTrick(pts, nm, 0);
}
function collide() {
  if (P.grind || P.wall) return;
  const p = P.pos, v = P.vel;
  for (let i = 0; i < colCand.length; i++) {
    const c = colCand[i];
    const top = (c.y != null ? c.y : -1e9) + (c.h || 4);
    if (p.y > top + 0.2) continue;
    const dx = p.x - c.x, dz = p.z - c.z; const rr = (c.r || 1) + 0.45; const d2 = dx * dx + dz * dz;
    if (d2 >= rr * rr) { // v9 SSX close call: skim past scenery fast and the meter ticks up
      const NM = TUNE.nearMiss;
      if (d2 < (rr + NM.d) ** 2 && P.state === 'ride' && P.grounded && v.lengthSq() > NM.v * NM.v && G.sim - (c.__nm || -9) > 4 && G.sim - P.nearT > 1.5) {
        c.__nm = G.sim; P.nearT = G.sim; P.boost = clamp(P.boost + NM.boost, 0, 1); P.score += NM.pts; addCombo('Close Call', NM.pts); UI.trick('', 'CLOSE CALL! +' + NM.pts, 0, 0); Sound.sfx.whoosh(false);
      }
      continue;
    }
    if (d2 < 1e-6) continue;
    const d = Math.sqrt(d2), nx = dx / d, nz = dz / d;
    p.x = c.x + nx * rr; p.z = c.z + nz * rr;
    const vn = v.x * nx + v.z * nz;
    if (vn < 0) {
      const hs = Math.hypot(v.x, v.z) || 1; const headOn = -vn / hs;
      v.x -= nx * vn * 1.25; v.z -= nz * vn * 1.25;
      v.multiplyScalar(1 - 0.3 * headOn);
      if (P.grounded) P.heading = dampAngle(P.heading, Math.atan2(v.x, v.z), 30, 0.1);
      if (headOn > 0.35 && P.state === 'ride') {
        FX.shake(0.2 + headOn * 0.3); Sound.sfx.bonk(); FX.puff(p, 'snow');
        if (headOn > 0.93 && hs > 40 && P.invuln <= 0) { P.wipeWhy = 'hit'; wipeout(); }
      }
    }
  }
}
function updateAssist() {
  // gentle auto-steer around obstacles ahead (few bonks) and back from map edges
  let a = 0; const sp = P.vel.length();
  if (P.grounded && sp > 6 && P.state === 'ride' && !P.grind) {
    const hs = Math.hypot(P.vel.x, P.vel.z) || 1; const fx = P.vel.x / hs, fz = P.vel.z / hs; const rx = -fz, rz = fx; // right = (-cos h, sin h)
    const look = clamp(sp * 0.9, 10, 52);
    const list = W.near(P.pos.x + fx * look * 0.5, P.pos.z + fz * look * 0.5, look * 0.6);
    for (let i = 0; i < list.length; i++) {
      const c = list[i]; if (c.y != null && P.pos.y > c.y + (c.h || 4)) continue;
      const dx = c.x - P.pos.x, dz = c.z - P.pos.z; const ahead = dx * fx + dz * fz; if (ahead < 0.5 || ahead > look) continue;
      const side = dx * rx + dz * rz; const clr = (c.r || 1) + 1.6;
      if (Math.abs(side) < clr) a += -Math.sign(side || 1) * ((clr - Math.abs(side)) / clr) * (1 - ahead / look) * 2.2;
    }
    a *= 1 - Math.min(0.6, Math.abs(ctl.steer) * 0.6);
    // v5 polish: mega-kicker run-in magnet. If you're lined up roughly at a mega lip, ease onto its centre line so the
    // big sends actually happen (SSX-style arcade assist); hard steering overrides it.
    for (const m of W.megas) {
      const dx = P.pos.x - m.x, dz = P.pos.z - m.z, u = dx * m.hx + dz * m.hz, v = dx * m.hz - dz * m.hx;
      if (u > -150 && u < -3 && Math.abs(v) < m.width * 0.5 + 16 && fx * m.hx + fz * m.hz > 0.75) {
        const tx = m.x + m.hx * 12 - P.pos.x, tz = m.z + m.hz * 12 - P.pos.z;
        const rel = wrapPi(Math.atan2(tx, tz) - Math.atan2(fx, fz));
        a += clamp(-rel * 2.4, -0.8, 0.8) * (1 - Math.min(1, Math.abs(ctl.steer) * 1.6));
        break;
      }
    }
  }
  // soft boundary (circular around the cone; rectangular if the map is not square): steer back, then a gentle wall
  const e = W.edge(P.pos.x, P.pos.z), soft = 140;
  if (e.d < soft) {
    const k = clamp((soft - e.d) / 120, 0, 1);
    const rel = wrapPi(Math.atan2(e.nx, e.nz) - P.heading);
    a += clamp(-rel * 1.5, -1, 1) * k; // heading increases with negative steer
    if (P.grounded) { const vo = -(P.vel.x * e.nx + P.vel.z * e.nz); if (vo > 0) { P.vel.x += e.nx * vo * k * 0.04; P.vel.z += e.nz * vo * k * 0.04; } }
  }
  P.assist = clamp(a, -0.9, 0.9);
  if (e.d < 0) {
    P.pos.x -= e.nx * e.d; P.pos.z -= e.nz * e.d;
    const vo = -(P.vel.x * e.nx + P.vel.z * e.nz); if (vo > 0) { P.vel.x += e.nx * vo * 1.3; P.vel.z += e.nz * vo * 1.3; }
    if (G.sim - (P.edgeT || -9) > 3) { P.edgeT = G.sim; UI.trick('', 'EDGE OF THE MAP', 1, 0); }
  }
  const b = W.bounds; // rectangular safety net
  P.pos.x = clamp(P.pos.x, b.minX + 3, b.maxX - 3); P.pos.z = clamp(P.pos.z, b.minZ + 3, b.maxZ - 3);
}
// ---- hidden places (v15): ride through the middle of one to log it. 4 = confetti when carving, 8 = double-length boost pads, all = big heads
const Secrets = {
  list: [], vis: null,
  build() {
    this.list = (MAPX.secrets || []).map(s => Object.assign({}, s)); const ids = this.list.map(s => s.id);
    save.secrets = save.secrets.filter(id => ids.includes(id)); if (MAPX.setFound) MAPX.setFound(save.secrets);
    const g = new THREE.TorusGeometry(3, 0.42, 6, 22), m = new THREE.MeshBasicMaterial({ color: '#FFC21A' }), o = new THREE.Mesh(g, m), q = new THREE.Mesh(new THREE.OctahedronGeometry(1.25), new THREE.MeshBasicMaterial({ color: '#FFF1A8' })); o.add(q); q.scale.y = 1.5; o.visible = false; o.name = 'secret_ring'; scene.add(o); this.vis = { o };
  },
  has(id) { return save.secrets.includes(id); },
  get n() { return save.secrets.length; },
  tier() { const n = this.n, N = this.list.length || 12; return n >= N ? 3 : n >= 8 ? 2 : n >= 4 ? 1 : 0; },
  update() {
    let near = null, nd = 1e9;
    for (const s of this.list) { if (this.has(s.id)) continue; const d = Math.hypot(P.pos.x - s.x, P.pos.z - s.z); if (d < nd) { nd = d; near = s; } }
    if (this.vis) { const v = nd < 420 && G.state === 'ride'; this.vis.o.visible = v; if (v) { this.vis.o.position.set(near.x, near.y + 4.2 + Math.sin(G.time * 2) * 0.4, near.z); this.vis.o.rotation.y = G.time * 1.4; } }
    if (near && nd < near.r && P.pos.y - near.y < 14 && P.state === 'ride' && G.state === 'ride') this.find(near);
  },
  find(s) {
    const t0 = this.tier(); save.secrets.push(s.id); if (this.tier() >= 3) SET.bigHead = true; persist(); if (MAPX.setFound) MAPX.setFound(save.secrets);
    P.boost = 1; P.score += 5000; UI.banner(s.name.toUpperCase(), 'SECRET ' + this.n + ' OF ' + this.list.length + ' · +5000'); Sound.sfx.huge(); UI.flash(); FX.puffBurst(P.pos, 'confetti', 26);
    const t = this.tier(); setTimeout(() => { if (G.state === 'ride') UI.trick('', t > t0 ? this.PRIZE[t] : s.note, 0, 0); }, 2600);
  },
  PRIZE: ['', 'UNLOCKED: CONFETTI CARVES', 'UNLOCKED: DOUBLE BOOST PADS', 'UNLOCKED: BIG HEAD MODE'],
};
function updatePickups(dt) {
  Secrets.update();
  const p = P.pos, t = G.sim;
  for (const r of W.rings) {
    if (t - r.t < 12) continue;
    const dx = p.x - r.x, dy = p.y + 0.9 - r.y, dz = p.z - r.z, rr = r.big ? 5.6 : 3.4; if (dx * dx + dy * dy + dz * dz < rr * rr) {
      r.t = t; P.boost = clamp(P.boost + 0.22, 0, 1); P.score += 100; P.rings++; Sound.sfx.ring(); UI.trick('', 'RING +100', 0, 0); FX.puffBurst(p, 'confetti', 10); Events.onRing();
    }
  }
  for (const b of W.boostPads) {
    if (t - b.t < 1.5) continue;
    const dx = p.x - b.x, dz = p.z - b.z; if (dx * dx + dz * dz < 3.6 * 3.6 && p.y - W.height(p.x, p.z) < 2.5) {
      b.t = t; P.boostT = Math.max(P.boostT, Secrets.tier() >= 2 && !Events.cur ? 3.2 : 1.6); Sound.sfx.pad(); Sound.sfx.boost(); Music.hit('boost'); UI.trick('', 'BOOST PAD!', 0, 0); FX.shake(0.15);
    }
  }
}

// ---------------------------------------------------------------- FX helpers
const FX = (() => {
  const tmp = new V3(), tv = new V3();
  let shakeAmp = 0, sprayAcc = 0, kickAmt = 0;
  const puff = (pos, kind, vel) => { if (typeof ART.puff === 'function') { try { ART.puff(pos, kind, vel); } catch (e) { } } };
  return {
    puff,
    puffBurst(pos, kind, n, still) { n = Math.max(1, Math.round(n / 3)); const c = still ? 0 : 2.4; for (let i = 0; i < n; i++) { tmp.copy(pos); tmp.y += 0.3; tv.set((rnd() - 0.5) * 14 + P.vel.x * c, 2 + rnd() * 5, (rnd() - 0.5) * 14 + P.vel.z * c); puff(tmp, kind, tv); } },
    spray(dt) {
      if (!P.grounded || P.state !== 'ride' || P.grind) { sprayAcc = 0; return; }
      const sp = P.vel.length();
      if (typeof ART.spray === 'function') { // v5 art: continuous board spray
        const amt = clamp((sp - 6) / 30, 0, 1) * (0.2 + P.carve * 1.1) + (P.boostT > 0 ? 0.3 : 0) + (ctl.hold ? 0.08 : 0);
        if (amt > 0.03) { try { ART.spray(P.pos, P.vel, Math.min(1, amt), SPRAY[P.surface]); } catch (e) { } }
        if (P.carve > 0.45 && sp > 14 && Secrets.tier() >= 1 && rnd() < dt * 9) { tmp.copy(P.pos); tmp.y += 0.2; tv.set((rnd() - 0.5) * 6 + P.vel.x * 0.6, 3 + rnd() * 3, (rnd() - 0.5) * 6 + P.vel.z * 0.6); puff(tmp, 'confetti', tv); }
        if (!(P.boostT > 0)) return;
      } const rate = Math.min(9, (sp > 8 ? sp * 0.16 : 0) * (0.15 + P.carve * 1.5)) + (P.boostT > 0 ? 4 : 0);
      sprayAcc += rate * dt;
      while (sprayAcc > 1) {
        sprayAcc -= 1;
        const side = -Math.sign(ctl.steer || 1);
        const rx = -Math.cos(P.heading), rz = Math.sin(P.heading);
        tmp.set(P.pos.x + rx * 0.5 * side, P.pos.y + 0.15, P.pos.z + rz * 0.5 * side);
        tv.set(rx * side * (14 + P.carve * 16) + P.vel.x * 2.6, 3 + rnd() * 5 + P.carve * 4, rz * side * (14 + P.carve * 16) + P.vel.z * 2.6);
        puff(tmp, P.boostT > 0 && rnd() < 0.3 ? 'spark' : SPRAY[P.surface], tv);
      }
    },
    shake(a) { shakeAmp = Math.max(shakeAmp, a); },
    kick(a) { kickAmt = Math.max(kickAmt, a); }, // FOV punch (boost, perfect landings)
    get kickAmt() { return kickAmt; }, decayKick(dt) { kickAmt = Math.max(0, kickAmt - dt * 2.2); },
    // slow-motion: hold time at ~35% for `dur` real seconds, then ease back
    slowmo(dur) { G.slowT = dur; G.slowEase = 0.35; },
    timeScale(rdt) {
      if (G.slowT > 0) { G.slowT -= rdt; return 0.35; }
      if (G.slowEase > 0) { G.slowEase -= rdt; return lerp(1, 0.35, clamp(G.slowEase / 0.35, 0, 1)); }
      if (P.monster) { const m = P.monster, k = m.t / m.dur; return k < 0.55 ? 0.5 : lerp(0.5, 1, clamp((k - 0.55) / 0.25, 0, 1)); } // v14: monster tricks slow time
      return 1;
    },
    get shakeAmp() { return shakeAmp; }, decay(dt) { shakeAmp = Math.max(0, shakeAmp - dt * 1.6); },
  };
})();

// ---------------------------------------------------------------- RIDER VISUALS
const _rb = new V3(), _ru = new V3(), _rf = new V3(), _rr = new V3(), _qa = new THREE.Quaternion(), _qb = new THREE.Quaternion(), _ex = new V3(1, 0, 0), _ey = new V3(0, 1, 0), _ez = new V3(0, 0, 1), _piv = new V3();
function makeRiderSafe(kind, character) {
  let r = null; if (kind === 'bike') kind = 'ski';
  if (typeof ART.makeRider === 'function') { try { r = ART.makeRider({ kind, character }); } catch (e) { console.warn('ART.makeRider failed', e); } }
  if (!r || !r.root) {
    const root = new THREE.Group();
    const m = new THREE.Mesh(new THREE.CapsuleGeometry ? new THREE.CapsuleGeometry(0.35, 1.0, 4, 8) : new THREE.CylinderGeometry(0.35, 0.35, 1.6, 8), new THREE.MeshLambertMaterial({ color: C.red }));
    m.position.y = 0.95; root.add(m); r = { root, setPose() { } };
  }
  if (typeof r.setPose !== 'function') r.setPose = () => { };
  r.root.traverse(o => { o.frustumCulled = false; });
  return r;
}
function orientRider(root, pos, up, heading, yawOff, flip, roll) {
  _ru.copy(up).normalize();
  _rf.set(Math.sin(heading), 0, Math.cos(heading)); _rf.addScaledVector(_ru, -_rf.dot(_ru)).normalize();
  _rr.crossVectors(_ru, _rf).normalize();
  _m4.makeBasis(_rr, _ru, _rf); _q.setFromRotationMatrix(_m4);
  if (yawOff) { _qa.setFromAxisAngle(_ey, yawOff); _q.multiply(_qa); }
  if (flip) { _qa.setFromAxisAngle(_ex, -flip); _q.multiply(_qa); }
  if (roll) { _qa.setFromAxisAngle(_ez, roll); _q.multiply(_qa); }
  root.quaternion.copy(_q);
  // rotate about the body centre rather than the feet
  _piv.set(0, 0.9, 0).applyQuaternion(_q);
  root.position.copy(pos).addScaledVector(_ru, 0.9).sub(_piv);
}
const pose = { crouch: 0, lean: 0, grab: 0, grabStyle: 0, flail: 0, tuck: 0, pedal: 0, wipe: 0, t: 0, poleL: 0, poleR: 0 };
let playerRider = null;
function updatePlayerVisual(dt) {
  if (!playerRider) return;
  if (P.hop) W.normal(P.pos.x, P.pos.z, _hn); // skipping over bumps you stay lined up with the slope
  const upT = P.grounded || P.grind ? P.n : P.hop ? _hn : _ey;
  if (P.wall) { _wu.set(P.wall.nx * 0.85, 0.75, P.wall.nz * 0.85).normalize(); P.up.lerp(_wu, 1 - Math.exp(-12 * dt)); }
  else if (P.grind) P.up.lerp(_ey, 1 - Math.exp(-10 * dt)); else P.up.lerp(upT, 1 - Math.exp(-(P.grounded ? 14 : P.hop ? 6 : 3) * dt));
  P.yawVis = damp(P.yawVis, 0, P.grounded || P.grind ? 9 : 0, dt);
  const sp = P.vel.length();
  // v7 switch: board/skis stay switch. A sled can't really ride backwards: after a moment it slowly swings round.
  if (P.sw && P.grounded && !P.grind && P.state === 'ride') {
    P.swT += dt;
    if (RP.kind === 'sled' && P.swT > 1.2) { P.swOff = damp(P.swOff, 0, 1.4, dt); if (P.swOff < 0.06) { P.swOff = 0; P.sw = false; } }
  } else if (!P.sw && RP.kind === 'sled' && P.grounded) P.swOff = damp(P.swOff, 0, 6, dt);
  const face = Math.cos(P.swOff); // lean mirrors when the model faces backwards
  const lean = (P.grounded || P.hop) && P.state === 'ride' ? clamp(P.steerF * (P.hard ? 1.25 : 1), -1, 1) * clamp(sp / 18, 0.2, 1) * face : 0;
  const roll = -lean * 0.42 + (P.grind ? Math.sin(G.sim * 9) * 0.05 : 0);
  const wipeSpin = P.state === 'wipe' ? (1.15 - P.wipeT) * 9 : 0;
  P.pressV = damp(P.pressV, P.press && P.grounded && P.state === 'ride' ? P.press : 0, 10, dt);
  const prs = P.pressV * (Math.cos(P.swOff) < 0 ? -1 : 1) * (0.24 + 0.03 * Math.sin(G.sim * 7)); // riding the tail (+) or the nose (-), with a balancing wobble
  orientRider(playerRider.root, P.pos, P.up, P.heading, P.spin + P.yawVis + P.swOff + wipeSpin + (P.grind ? P.gYaw || 0 : 0), P.state === 'wipe' ? 0 : P.flip + prs, roll + (P.grounded ? 0 : P.roll));
  if (Math.abs(prs) > 0.01) playerRider.root.position.addScaledVector(P.up, Math.sin(Math.abs(prs)) * RP.k.tip * 0.85); // keep the pressed tip on the snow, not under it
  pose.crouch = clamp((ctl.hold ? 0.55 + Math.min(ctl.holdTime, 0.6) * 0.5 : 0.15) + P.compress * 0.5, 0, 1);
  { // two-finger tricks: arms, tuck and legs take the trick's shape through the middle of the move
    const m = P.duo, on = m ? Math.sin(PI * clamp(m.t / m.dur, 0, 1)) ** 0.5 : 0;
    if (m) { pose.arm = m.D.arm; if (m.D.grab >= 0) P.grab = Math.max(P.grab, on); if (m.D.ball || m.D.fl === 2 || m.D.fl === -2) pose.crouch = Math.max(pose.crouch, on); else if (m.D.split) pose.crouch *= 1 - on; }
    pose.armK = damp(pose.armK || 0, on, 16, dt); pose.split = damp(pose.split || 0, m && m.D.split ? on : 0, 16, dt);
  }
  pose.lean = lean; pose.grab = P.grab; pose.grabStyle = P.grabStyle;
  pose.flail = !P.grounded && !P.grind && !P.wall && !P.duo && P.airT > 0.7 && P.grab < 0.2 && Math.abs(P.spinRate) < 1 && Math.abs(P.flipRate) < 1 ? clamp((P.airT - 0.7) * 1.5, 0, 0.7) : 0;
  if (P.monster) pose.flail = 0.25 + 0.25 * Math.sin(P.monster.t * 18); // monster tricks: all limbs, big style
  pose.tuck = P.grounded && P.tuck ? 1 : 0; pose.pedal = 0;
  // skis: pole plant pulse on the inside of a hard turn (steer > 0 = turning right)
  const pk = RP.kind === 'ski' && P.poleT > 0 && P.grounded ? Math.sin(PI * clamp(1 - P.poleT / 0.4, 0, 1)) : 0;
  P.poleR = damp(P.poleR, P.poleSide > 0 ? pk : 0, 30, dt); P.poleL = damp(P.poleL, P.poleSide < 0 ? pk : 0, 30, dt);
  pose.poleL = P.poleL; pose.poleR = P.poleR;
  pose.wipe = P.state === 'wipe' ? 1 : 0; pose.t = G.sim;
  try { playerRider.setPose(pose); } catch (e) { }
  if (playerRider.head) playerRider.head.scale.setScalar(SET.bigHead && Secrets.tier() >= 3 ? 2 : 1);
  if (typeof ART.track === 'function') { const gr = P.grounded && !P.grind && !P.wall && P.state === 'ride' && (P.surface < 3 || P.surface === 6); try { ART.track(P.pos, P.vel, gr && sp > 2, RP.kind === 'ski' ? 0.42 : RP.kind === 'sled' ? 0.55 : 0.2 + 0.22 * Math.abs(P.steerF), RP.kind !== 'board', 0.55 + 0.45 * P.carve); } catch (e) { } }
  // v5 art: ribbon trails off the board tips for tricks and boost
  if (typeof ART.trail === 'function') {
    const air = !P.grounded && !P.grind && !P.wall && P.state === 'ride';
    const tricking = air && (Math.abs(P.spinRate) > 2.5 || Math.abs(P.flipRate) > 2.5 || P.grabbing || P.above > 8);
    const on = tricking || (P.boostT > 0 && P.state === 'ride');
    const col = P.monster || P.duo || (P.hypeT > 0 && !tricking) ? '#FF3BD4' : P.boostT > 0 && !tricking ? '#5FD3FF' : P.above > 8 ? '#FF5A8A' : '#FFD12A';
    try {
      playerRider.root.updateMatrixWorld();
      _tipA.set(0, 0.1, RP.k.tip); playerRider.root.localToWorld(_tipA);
      _tipB.set(0, 0.1, -RP.k.tip); playerRider.root.localToWorld(_tipB);
      ART.trail('p_a', _tipA, on, col, 0.32); ART.trail('p_b', _tipB, on, col, 0.32);
    } catch (e) { }
  }
  if (typeof ART.setShadowFocus === 'function') { try { ART.setShadowFocus(P.pos); } catch (e) { } }
}
const _hn = new V3(0, 1, 0), _tipA = new V3(), _tipB = new V3(), _wu = new V3();

// ---------------------------------------------------------------- RIVAL AI (trail followers, Downhill Domination combat)
const rivalPool = new Map();
function getRiderModel(kind, ci, slot) {
  const key = kind + ':' + ci + ':' + slot;
  if (!rivalPool.has(key)) rivalPool.set(key, makeRiderSafe(kind, ci));
  return rivalPool.get(key);
}
const _ra = {}, _rn = new V3(), _rpos = new V3();
class Rival {
  constructor(ci, kind, slot) {
    this.ci = ci; this.kind = kind; this.model = getRiderModel(kind, ci, slot); this.name = (CHARS[ci] && CHARS[ci].name) || 'Rival';
    this.route = null; this.s = 0; this.lane = 0; this.laneT = 0; this.laneTimer = 0; this.v = 0; this.y = 0; this.vy = 0; this.air = false; this.airT = 0;
    this.spin = 0; this.spinTarget = 0; this.flip = 0; this.flipTarget = 0; this.stun = 0; this.finished = false; this.finishT = 0; this.skill = 1; this.heading = 0; this.up = new V3(0, 1, 0);
    this.pos = new V3(); this.prevY = 0; this.cd = 0; this.ambient = false; this.label = null; this.boostT = 0; this.wobble = 0;
  }
  place(route, s, lane, v) {
    this.route = route; this.s = s; this.lane = lane; this.laneT = lane; this.v = v; this.air = false; this.finished = false; this.stun = 0; this.spin = this.flip = 0;
    routeAt(route, s, _ra); this.heading = Math.atan2(_ra.tx, _ra.tz);
    this.pos.set(_ra.x + _ra.tz * lane, 0, _ra.z - _ra.tx * lane); this.pos.y = this.y = W.height(this.pos.x, this.pos.z); this.vy = 0;
  }
  step(dt, playerS, rubber) {
    if (this.finished && !this.ambient) { this.v = Math.max(0, this.v - 14 * dt); }
    const r = this.route; if (!r) return;
    if (this.cd > 0) this.cd -= dt;
    if (this.boostT > 0) this.boostT -= dt;
    routeAt(r, this.s, _ra);
    const h0 = W.height(_ra.x, _ra.z); routeAt(r, this.s + 4, _ra); const h1 = W.height(_ra.x, _ra.z);
    const slope = (h1 - h0) / 4; // negative downhill
    let acc = -G_ACC * slope * 1.0 - 0.0040 * this.v * this.v - 0.035 * G_ACC;
    acc += 2.0 * this.skill;
    if (rubber && !this.ambient) {
      const gap = playerS - this.s; // + : rival behind player
      acc += clamp(gap / 110, -1.2, 1.4) * 7;
      if (gap > 40 && this.boostT <= 0 && rnd() < dt * 0.4) this.boostT = 1.5;
    }
    if (this.boostT > 0) acc += 12;
    if (this.stun > 0) { this.stun -= dt; acc = -10; }
    this.v = clamp(this.v + acc * dt, this.stun > 0 ? 4 : 11, Math.min(45, 36 + this.skill * 7) * (rubber && !this.ambient ? 1 + clamp((playerS - this.s - 25) / 350, 0, 0.3) : 1) * (this.boostT > 0 ? 1.16 : 1));
    if (this.ambient && this.slow) this.v = Math.min(this.v, this.slow); // out for a cruise, not racing
    if (this.finished && !this.ambient) this.v = Math.max(0, this.v - 20 * dt);
    this.s += this.v * dt;
    if (this.s >= r.length) { if (this.ambient) { this.s = 0; this.place(r, 0, this.lane, 14); return; } this.s = r.length; }
    // lane choice: wander, dodge obstacles
    this.laneTimer -= dt;
    if (this.laneTimer <= 0) { this.laneTimer = 1.5 + rnd() * 2.5; this.laneT = (rnd() - 0.5) * r.width * 0.55; }
    routeAt(r, this.s, _ra);
    const near = W.near(_ra.x + _ra.tx * 14, _ra.z + _ra.tz * 14, 10);
    for (let i = 0; i < near.length; i++) {
      const c = near[i]; const dx = c.x - _ra.x, dz = c.z - _ra.z; const along = dx * _ra.tx + dz * _ra.tz; if (along < 0 || along > 26) continue;
      const lat = dx * _ra.tz - dz * _ra.tx; if (Math.abs(lat - this.laneT) < (c.r || 1) + 1.8) this.laneT = lat + Math.sign(this.laneT - lat || 1) * ((c.r || 1) + 2.5);
    }
    this.laneT = clamp(this.laneT, -r.width * 0.45, r.width * 0.45);
    this.lane = damp(this.lane, this.laneT, 1.6, dt);
    const nx = _ra.x + _ra.tz * this.lane, nz = _ra.z - _ra.tx * this.lane;
    const g = W.height(nx, nz);
    this.heading = dampAngle(this.heading, Math.atan2(nx - this.pos.x, nz - this.pos.z), 8, dt);
    this.pos.x = nx; this.pos.z = nz;
    if (!this.air) {
      const vyG = (g - this.y) / dt;
      if (this.v > 14 && (g < this.y + this.vy * dt - 1.4 || (g < this.y + this.vy * dt - 0.35 && (W.lips.length ? lipAt(nx, nz) : this.vy > 1)))) { // v6: only lips and real drops
        this.air = true; this.airT = 0; this.vy = Math.max(this.vy, 0) + (rnd() < 0.5 ? 3 : 1);
        const tricky = rnd() < 0.55; this.spinTarget = tricky ? (rnd() < 0.5 ? -1 : 1) * TAU * (rnd() < 0.3 ? 2 : 1) : 0; this.flipTarget = tricky && rnd() < 0.25 ? TAU : 0; this.spin = 0; this.flip = 0;
      } else { this.vy = damp(this.vy, clamp(vyG, -60, 60), 20, dt); this.y = g; }
    }
    if (this.air) {
      this.airT += dt; this.vy -= G_AIR * dt; this.y += this.vy * dt;
      this.spin = damp(this.spin, this.spinTarget, 2.2, dt); this.flip = damp(this.flip, this.flipTarget, 2.0, dt);
      if (this.y <= g) { this.y = g; this.air = false; this.vy = 0; this.spin = 0; this.flip = 0; }
    }
    this.pos.y = this.y;
    if (this.s >= r.length - 1 && !this.finished && !this.ambient) { this.finished = true; this.finishT = G.sim - Events.t0; }
  }
  visual(dt) {
    const m = this.model;
    W.normal(this.pos.x, this.pos.z, _rn);
    this.up.lerp(this.air ? _ey : _rn, 1 - Math.exp(-8 * dt));
    const lean = clamp(wrapPi(this.heading - (this._ph || this.heading)) * -12, -1, 1); this._ph = this.heading;
    this.wobble = damp(this.wobble, lean, 4, dt);
    const stunSpin = this.stun > 0 ? this.stun * 5 : 0;
    orientRider(m.root, this.pos, this.up, this.heading, this.spin + stunSpin, this.flip, -this.wobble * 0.35);
    pose.armK = 0; pose.split = 0; pose.crouch = this.air ? 0.3 : 0.45; pose.lean = this.wobble; pose.grab = this.air && this.airT > 0.3 && this.spinTarget === 0 ? 1 : 0; pose.grabStyle = this.ci % 4;
    pose.flail = 0; pose.tuck = this.v > 28 ? 1 : 0; pose.pedal = 0; pose.poleL = this.kind === 'ski' && this.wobble < -0.45 ? clamp(-this.wobble - 0.45, 0, 0.6) * 1.6 : 0; pose.poleR = this.kind === 'ski' && this.wobble > 0.45 ? clamp(this.wobble - 0.45, 0, 0.6) * 1.6 : 0; pose.wipe = this.stun > 0 ? 1 : 0; pose.t = G.sim + this.ci;
    try { m.setPose(pose); } catch (e) { }
  }
}

// ---------------------------------------------------------------- CAMERA
const cam = { off: new V3(0, 3, -7), look: new V3(), yaw: 0, fov: 68, mode: 'fly', t: 0, reset: true, orbitA: 0, target: new V3(), flyRoute: null, flyS: 0, big: 0 };
const _cd = new V3(), _cl = new V3(), _ct = {};
function camGroundClamp(pos, min) { const h = W.height(pos.x, pos.z) + min; if (pos.y < h) pos.y = h; }
function updateCamera(dt) {
  const shake = FX.shakeAmp; FX.decay(dt);
  if (cam.mode === 'chase') {
    const sp = P.vel.length();
    const hs = Math.hypot(P.vel.x, P.vel.z);
    const travelYaw = hs > 3 ? Math.atan2(P.vel.x, P.vel.z) : P.heading;
    const snap = cam.reset;
    if (cam.reset) { cam.yaw = travelYaw; cam.big = 0; }
    const lead = P.grounded && P.state === 'ride' ? -P.steerF * 0.13 : 0; // v13: look into the turn at once instead of trailing it
    cam.yaw = dampAngle(cam.yaw, travelYaw + lead, P.grounded || P.grind || P.wall ? 5.6 : P.hop ? 2.8 : 1.2, dt);
    const gy = W.height(P.pos.x, P.pos.z);
    const air = P.grounded || P.wall ? 0 : clamp(P.pos.y - gy, 0, 60);
    const tun = tunnelAt(P.pos.x, P.pos.z); cam.tun = damp(cam.tun || 0, tun ? 1 : 0, 5, dt);
    const bigK = P.grounded || P.grind || P.wall || tun ? 0 : clamp((air - 4) / 12, 0, 1); // big air: pull back and up
    cam.big = damp(cam.big || 0, bigK, bigK > (cam.big || 0) ? 2.5 : 1.6, dt);
    let dist = 6.0 + sp * 0.035 + Math.min(air, 10) * 0.1 + cam.big * 1.5;
    cam.surge = damp(cam.surge || 0, P.boostT > 0 && !P.monster ? 1 : 0, P.boostT > 0 ? 5 : 2.2, dt);
    dist += cam.surge * 0.2; // v14: on a boost the camera drops in low behind you
    let hgt = 3.0 + sp * 0.016 - cam.surge * 0.8 - clamp((sp - 26) / 18, 0, 1) * 0.35 + Math.min(air, 10) * 0.25 + cam.big * 2.5;
    if (cam.tun > 0.01) { const th = tun ? tun.h : 6; dist = lerp(dist, 4.6, cam.tun); hgt = lerp(hgt, Math.min(hgt, Math.max(1.4, th * 0.5)), cam.tun); } // inside a tunnel: tuck in under the roof
    // v14 monster tricks: swing round to the side while time slows, and be back behind you well before the landing
    { const m = P.monster, on = m && m.t < m.dur * 0.62 && P.state === 'ride' ? 1 : 0; if (m && !m.side) m.side = m.rate > 0 ? 1 : -1; if (m) cam.monSide = m.side;
      cam.mon = damp(cam.mon || 0, on, on ? 5 : 6.5, dt); if (cam.mon > 0.01) { dist *= 1 - 0.18 * cam.mon; hgt -= 1.6 * cam.mon; } }
    const fx = Math.sin(cam.yaw), fz = Math.cos(cam.yaw), my_ = cam.yaw + (cam.monSide || 1) * 0.85 * (cam.mon || 0);
    _cd.set(-Math.sin(my_) * dist, hgt, -Math.cos(my_) * dist);
    if (cam.reset) { cam.off.copy(_cd); cam.reset = false; }
    cam.off.x = damp(cam.off.x, _cd.x, 11, dt); cam.off.z = damp(cam.off.z, _cd.z, 11, dt); cam.off.y = damp(cam.off.y, _cd.y, 4, dt);
    camera.position.copy(P.pos).add(cam.off);
    // keep the camera out of the terrain (and the line of sight clear)
    camGroundClamp(camera.position, 1.6);
    // polish: keep the camera out of props (houses, trees, cliff towers): pull it in along the rider->camera line
    {
      const px = P.pos.x, py = P.pos.y + 1.2, pz = P.pos.z, cx = camera.position.x - px, cy = camera.position.y - py, cz = camera.position.z - pz;
      const L = Math.hypot(cx, cz) || 1; let tHit = 1;
      const list = W.near(px + cx * 0.5, pz + cz * 0.5, L * 0.5 + 6);
      for (let i = 0; i < list.length; i++) {
        const c = list[i], rr = (c.r || 1) + 1.1, top = (c.y != null ? c.y : W.height(c.x, c.z)) + (c.h || 4) + 0.6;
        // ray (2D) vs circle
        const ox = px - c.x, oz = pz - c.z, a = cx * cx + cz * cz, b = 2 * (ox * cx + oz * cz), q = ox * ox + oz * oz - rr * rr;
        if (q < 0) continue; // rider is inside/against it: nothing sensible to do
        const disc = b * b - 4 * a * q; if (disc < 0) continue;
        const t = (-b - Math.sqrt(disc)) / (2 * a); if (t < 0 || t > tHit) continue;
        if (py + cy * t > top) continue; // passes over it
        tHit = t;
      }
      const want = tHit < 1 ? Math.max(0.3, tHit - 0.1) : 1;
      cam.pull = snap || cam.pull == null ? want : damp(cam.pull, want, want < cam.pull ? 14 : 2.5, dt);
      if (cam.pull < 0.999) { camera.position.set(px + cx * cam.pull, py + cy * cam.pull + (1 - cam.pull) * 1.5, pz + cz * cam.pull); camGroundClamp(camera.position, 1.6); }
    }
    const mx = (camera.position.x + P.pos.x) / 2, mz = (camera.position.z + P.pos.z) / 2, my = (camera.position.y + P.pos.y + 1) / 2;
    const mh = W.height(mx, mz) + 1.0; if (my < mh) camera.position.y += (mh - my) * 2;
    const ahead = (12 + sp * 0.25) * (1 - 0.65 * cam.big) * (1 - (cam.mon || 0)); const ax = P.pos.x + fx * ahead, az = P.pos.z + fz * ahead;
    const ah = W.height(ax, az);
    const lookY = lerp(lerp(P.pos.y, Math.min(ah, P.pos.y), 0.45) + 2.0 - Math.min(air * 0.3, 6), P.pos.y + 0.6, cam.big); // big air: keep the rider framed
    _cl.set(ax, lerp(lookY, P.pos.y + 1.7, cam.mon || 0), az);
    if (shake > 0) { const t = G.time * 40; camera.position.x += Math.sin(t * 1.3) * shake * 0.35; camera.position.y += Math.sin(t * 1.7 + 1) * shake * 0.3; }
    { // v9 speed sensation: a fine snow-chatter rumble that builds with speed (and boost), only on the ground
      const rum = (P.grounded && P.state === 'ride' ? clamp((sp - 22) / 20, 0, 1) * 0.05 : 0) + (P.boostT > 0 && P.grounded ? 0.03 : 0) + (P.hard ? 0.025 : 0);
      if (rum > 0) { const t = G.time; camera.position.y += (Math.sin(t * 61) * 0.6 + Math.sin(t * 97 + 2) * 0.4) * rum; camera.position.x += Math.sin(t * 73 + 1) * rum * 0.6; }
    }
    cam.look.lerp(_cl, snap || cam.look.lengthSq() === 0 ? 1 : 1 - Math.exp(-18 * dt));
    camera.lookAt(cam.look);
    cam.roll = damp(cam.roll || 0, P.state === 'ride' && !P.grind ? P.steerF * (P.grounded ? 0.075 : 0.03) * clamp(sp / 16, 0.2, 1) : 0, 14, dt); camera.rotateZ(-cam.roll); // the horizon tips with the board
    const k = clamp((sp - 14) / 36, 0, 1);
    FX.decayKick(dt);
    cam.fov = damp(cam.fov, 64 + k * 18 * (1 - 0.6 * cam.big) + (P.boostT > 0 ? 11 : 0) + (P.hypeT > 0 ? 3 : 0) + (P.tuck && P.grounded ? 2 : 0) + (P.grounded ? 0 : 2) - (G.slowT > 0 ? 8 : 0), 3, dt);
    if (typeof ART.setSpeedFx === 'function') { try { ART.setSpeedFx(clamp(k * 0.85 + (P.boostT > 0 ? 0.4 : 0) + (P.hypeT > 0 ? 0.15 : 0), 0, 1)); } catch (e) { } }
  } else if (cam.mode === 'orbit') {
    cam.orbitA += dt * 0.35;
    const t = cam.target; const R = 9.5;
    camera.position.set(t.x + Math.sin(cam.orbitA) * R, t.y + 2.8, t.z + Math.cos(cam.orbitA) * R); camGroundClamp(camera.position, 1.5);
    _cl.set(t.x, t.y + 0.9, t.z); camera.lookAt(_cl); cam.fov = damp(cam.fov, 55, 2, dt);
    if (typeof ART.setSpeedFx === 'function') try { ART.setSpeedFx(0); } catch (e) { }
  } else if (cam.mode === 'turntable') { // v8 rider select: fixed camera, the rider spins on the spot
    const t = cam.target, yaw = Turntable.camYaw, R = Turntable.dist;
    camera.position.set(t.x + Math.sin(yaw) * R, t.y + 1.0, t.z + Math.cos(yaw) * R); camGroundClamp(camera.position, 1.2);
    _cl.set(t.x, t.y - 0.1, t.z); camera.lookAt(_cl); cam.fov = damp(cam.fov, 34, 4, dt);
    if (typeof ART.setSpeedFx === 'function') try { ART.setSpeedFx(0); } catch (e) { }
  } else if (cam.mode === 'preview') {
    cam.orbitA += dt * 0.25;
    const t = cam.target; const a = cam.orbitA * 0.6;
    camera.position.set(t.x + Math.sin(a) * 7.4, t.y + 1.0, t.z + Math.cos(a) * 7.4); camGroundClamp(camera.position, 0.8);
    _cl.set(t.x, t.y - 0.2, t.z); camera.lookAt(_cl); cam.fov = damp(cam.fov, 40, 3, dt);
    if (typeof ART.setSpeedFx === 'function') try { ART.setSpeedFx(0); } catch (e) { }
  } else { // flyover: a slow helicopter orbit around the cone, showing every face of the mountain
    cam.flyS += dt;
    const c = W.center, R0 = W.baseR || 1600, top = W.topY != null ? W.topY : 1000;
    const a = cam.flyS * 0.045 + 0.6;
    const rad = R0 * (0.78 + 0.12 * Math.sin(cam.flyS * 0.07));
    const x = c.x + Math.sin(a) * rad, z = c.z + Math.cos(a) * rad;
    const y = Math.max(W.height(x, z) + 70, top * (0.55 + 0.08 * Math.sin(cam.flyS * 0.05)));
    if (cam.reset) { camera.position.set(x, y, z); cam.reset = false; cam.look.set(c.x, top * 0.45, c.z); }
    camera.position.x = damp(camera.position.x, x, 2, dt); camera.position.z = damp(camera.position.z, z, 2, dt); camera.position.y = damp(camera.position.y, y, 2, dt);
    camGroundClamp(camera.position, 40);
    // look a little ahead along the orbit, toward the upper mountain
    const la = a + 0.35; _cl.set(c.x + Math.sin(la) * R0 * 0.25, top * 0.5, c.z + Math.cos(la) * R0 * 0.25);
    cam.look.lerp(_cl, cam.look.lengthSq() === 0 ? 1 : 1 - Math.exp(-2 * dt)); camera.lookAt(cam.look);
    cam.fov = damp(cam.fov, 58, 2, dt);
    if (typeof ART.setSpeedFx === 'function') try { ART.setSpeedFx(0); } catch (e) { }
  }
  // shift the picture up when a menu panel covers the bottom of the screen
  const offT = cam.mode === 'orbit' ? 0.33 : cam.mode === 'preview' ? 0.16 : cam.mode === 'turntable' ? Turntable.viewOff : 0;
  const prevOff = cam.viewOff || 0; cam.viewOff = Math.abs(offT - prevOff) < 0.002 ? offT : damp(prevOff, offT, 5, dt);
  let proj = false;
  if (cam.viewOff !== prevOff) {
    if (cam.viewOff > 0.001) { const w = window.innerWidth, h = window.innerHeight; camera.setViewOffset(w, h, 0, cam.viewOff * h, w, h); } else camera.clearViewOffset();
    proj = true;
  }
  const fovOut = cam.fov + (cam.mode === 'chase' ? FX.kickAmt * 6 : 0);
  if (Math.abs(camera.fov - fovOut) > 0.05) { camera.fov = fovOut; proj = true; }
  if (proj) camera.updateProjectionMatrix();
}

// ---------------------------------------------------------------- EVENT MARKERS (sprites drawn like paper signs)
const TYPE_INFO = {
  race: { label: 'RACE', color: C.red, icon: '🏁', desc: 'Beat the gang to the bottom. Flick sideways to smack rivals!' },
  trick: { label: 'TRICK JAM', color: C.gold, icon: '★', desc: 'Score as many points as you can before the clock runs out.' },
  bigair: { label: 'BIG AIR', color: C.teal, icon: '▲', desc: 'Three tries. One jump. Your best trick counts.' },
  slalom: { label: 'SLALOM', color: C.green, icon: '⚑', desc: 'Thread every gate. Missed gates cost 3 seconds.' },
};
function signTexture(lines, color, w = 256, h = 150) {
  const cv = document.createElement('canvas'); cv.width = w; cv.height = h; const x = cv.getContext('2d');
  const r = mulberry32(lines.join('').length * 31 + 7);
  const wob = (v) => v + (r() - 0.5) * 6;
  x.lineJoin = 'round';
  x.beginPath(); x.moveTo(wob(12), wob(14)); x.lineTo(wob(w - 12), wob(10)); x.lineTo(wob(w - 10), wob(h - 34)); x.lineTo(w / 2 + 16, h - 30); x.lineTo(w / 2, h - 6); x.lineTo(w / 2 - 16, h - 30); x.lineTo(wob(14), wob(h - 32)); x.closePath();
  x.fillStyle = C.snow; x.fill(); x.lineWidth = 7; x.strokeStyle = C.ink; x.stroke();
  x.save(); x.clip(); x.fillStyle = color; x.fillRect(0, 0, w, 46);
  for (let i = 0; i < 9; i++) { x.fillStyle = 'rgba(255,248,236,0.35)'; x.beginPath(); x.arc(20 + i * 30, 23, 6, 0, TAU); x.fill(); }
  x.restore();
  x.beginPath(); x.moveTo(10, 46); x.lineTo(w - 10, 46); x.lineWidth = 5; x.stroke();
  x.textAlign = 'center'; x.textBaseline = 'middle';
  x.font = "34px 'Lilita One', 'Arial Black', sans-serif"; x.lineWidth = 7; x.strokeStyle = C.ink; x.fillStyle = C.cloud;
  x.strokeText(lines[0], w / 2, 26); x.fillText(lines[0], w / 2, 26);
  x.fillStyle = C.ink; let fs = 30; x.font = fs + "px 'Lilita One', 'Arial Black', sans-serif";
  while (x.measureText(lines[1] || '').width > w - 30 && fs > 14) { fs -= 2; x.font = fs + "px 'Lilita One', 'Arial Black', sans-serif"; }
  x.fillText(lines[1] || '', w / 2, 80);
  const tex = new THREE.CanvasTexture(cv); tex.minFilter = THREE.LinearFilter; return tex;
}
const Markers = {
  list: [], group: null, finish: null,
  build() {
    this.group = new THREE.Group(); scene.add(this.group);
    for (const ev of W.events) {
      const info = TYPE_INFO[ev.type];
      const mat = new THREE.SpriteMaterial({ map: signTexture([info.label, ev.name || ev.id], info.color), depthTest: false, transparent: true, fog: false });
      const s = new THREE.Sprite(mat); s.center.set(0.5, 0); s.renderOrder = 10;
      const y = W.height(ev.start.x, ev.start.z);
      s.position.set(ev.start.x, y + 8, ev.start.z); this.group.add(s); s.layers.set(1);
      this.list.push({ ev, s, mat });
    }
    const fm = new THREE.SpriteMaterial({ map: signTexture(['FINISH', '▼ ▼ ▼'], C.red), depthTest: false, transparent: true, fog: false });
    this.finish = new THREE.Sprite(fm); this.finish.center.set(0.5, 0); this.finish.renderOrder = 10; this.finish.visible = false; this.finish.layers.set(1); scene.add(this.finish);
    const gm = new THREE.SpriteMaterial({ map: signTexture(['GATE', '▼'], C.green), depthTest: false, transparent: true, fog: false });
    this.gate = new THREE.Sprite(gm); this.gate.center.set(0.5, 0); this.gate.renderOrder = 10; this.gate.visible = false; this.gate.layers.set(1); scene.add(this.gate);
  },
  update() {
    const free = G.state === 'ride' && !Events.cur && G.mode === 'free';
    const cp = camera.position;
    for (const m of this.list) {
      const d = Math.hypot(m.s.position.x - cp.x, m.s.position.z - cp.z);
      const vis = (free || G.state === 'title' || G.state === 'map') && d < 900 * Math.sqrt(W.scale || 1) && d > 4;
      m.s.visible = vis;
      if (vis) { const sc = clamp(d * 0.11, 6, 70); m.s.scale.set(sc, sc * 150 / 256, 1); m.mat.opacity = clamp((900 * Math.sqrt(W.scale || 1) - d) / 200, 0, 1) * (Tour.locked(m.ev) ? 0.8 : 1); }
    }
    this.finish.visible = !!(Events.cur && Events.finishPos && G.state === 'ride');
    if (this.finish.visible) { const f = Events.finishPos; this.finish.position.set(f.x, W.height(f.x, f.z) + 9, f.z); const d = this.finish.position.distanceTo(cp); const sc = clamp(d * 0.1, 5, 60); this.finish.scale.set(sc, sc * 150 / 256, 1); this.finish.material.opacity = clamp((d - 30) / 40, 0, 1); if (d < 30) this.finish.visible = false; } // polish: fade out before it fills the screen
    const g = Events.cur && Events.gates && Events.gates[Events.gi];
    this.gate.visible = !!(g && G.state === 'ride');
    if (g) { this.gate.position.set(g.x, W.height(g.x, g.z) + 5, g.z); const d = this.gate.position.distanceTo(cp); const sc = clamp(d * 0.07, 3, 30); this.gate.scale.set(sc, sc * 150 / 256, 1); }
  },
};
// polish: rings and boost pads were gameplay data only (nothing drew them). Draw the nearest ones from a small pool
// of ART props (≤ 14 ring + 6 pad draw groups), facing the line of travel, hidden while a collected ring respawns.
const PickupVis = {
  rings: [], pads: [], ok: false, _t: 0,
  build() {
    try { alignMegaRings(); } catch (e) { console.warn('mega rings', e); }
    if (typeof ART.build !== 'function') return;
    for (const r of W.rings) if (r.heading == null) { // face along the fall line (radially outward on the cone)
      W.normal(r.x, r.z, _lt); r.heading = _lt.x * _lt.x + _lt.z * _lt.z > 1e-4 ? Math.atan2(_lt.x, _lt.z) : W.outward(r.x, r.z);
    }
    // wrap each prop in a holder: ART's own animate() moves the prop root (ring bob), so we place the holder
    const make = (type, i) => { const a = ART.build(type, { seed: i }), o = new THREE.Group(); o.add(a); o.visible = false; o.name = 'pickup_' + type; scene.add(o); return { o, anim: a.userData && a.userData.animate, ref: null }; };
    for (let i = 0; i < 14; i++) this.rings.push(make('ring', i));
    for (let i = 0; i < 6; i++) this.pads.push(make('boost_pad', i));
    this.ok = true;
  },
  assign(pool, list, cp, maxD, place) {
    const near = [];
    for (const r of list) { const d = (r.x - cp.x) ** 2 + (r.z - cp.z) ** 2; if (d < maxD * maxD) near.push([d, r]); }
    near.sort((a, b) => a[0] - b[0]);
    for (let i = 0; i < pool.length; i++) { const it = pool[i], r = near[i] && near[i][1]; it.ref = r || null; it.o.visible = !!r; if (r) place(it.o, r); }
  },
  update(dt) {
    if (!this.ok) return;
    const cp = camera.position, t = G.time;
    this._t -= dt;
    if (this._t <= 0) {
      this._t = 0.25;
      this.assign(this.rings, W.rings, cp, 520, (o, r) => { const sc = r.big ? 1.8 : 1; o.scale.set(sc, sc, sc); o.position.set(r.x, r.y, r.z); o.rotation.set(0, r.heading || 0, 0); });
      this.assign(this.pads, W.boostPads, cp, 260, (o, b) => {
        const y = W.height(b.x, b.z); W.normal(b.x, b.z, _lt); o.position.set(b.x, y + 0.08, b.z);
        o.quaternion.setFromUnitVectors(_up, _lt); o.rotateY(b.heading || 0);
      });
    }
    for (const it of this.rings) if (it.ref) {
      const hidden = G.sim - it.ref.t < 12; // collected: respawns later
      it.o.visible = !hidden; if (!hidden && it.anim) try { it.anim(t); } catch (e) { it.anim = null; }
    }
    for (const it of this.pads) if (it.ref && it.anim) try { it.anim(t); } catch (e) { it.anim = null; }
  },
};
const _up = new V3(0, 1, 0);
const _lt = new V3();
function labelSprite(text, color) {
  const CW = 320, cv = document.createElement('canvas'); cv.width = CW; cv.height = 64; const x = cv.getContext('2d');
  x.font = "34px 'Lilita One', 'Arial Black', sans-serif"; const tw = Math.min(CW - 14, x.measureText(text).width + 30);
  const x0 = (CW - tw) / 2; x.beginPath(); x.moveTo(x0 + 14, 6); x.lineTo(x0 + tw - 14, 4); x.quadraticCurveTo(x0 + tw - 2, 6, x0 + tw - 4, 30); x.quadraticCurveTo(x0 + tw - 2, 56, x0 + tw - 16, 56); x.lineTo(x0 + 14, 58); x.quadraticCurveTo(x0 + 2, 56, x0 + 4, 32); x.quadraticCurveTo(x0 + 3, 7, x0 + 14, 6); x.closePath();
  x.fillStyle = color || C.cloud; x.fill(); x.lineWidth = 6; x.strokeStyle = C.ink; x.stroke();
  x.fillStyle = C.ink; x.textAlign = 'center'; x.textBaseline = 'middle'; x.fillText(text, CW / 2, 33, tw - 26);
  const tex = new THREE.CanvasTexture(cv); tex.minFilter = THREE.LinearFilter;
  const mat = new THREE.SpriteMaterial({ map: tex, depthTest: false, transparent: true });
  const s = new THREE.Sprite(mat); s.center.set(0.5, 0); s.renderOrder = 9; s.scale.set(2.6 * CW / 256, 0.65, 1); s.layers.set(1); return s;
}

// ---------------------------------------------------------------- TOUR (career)
const Tour = {
  list() { return W.events; },
  index(ev) { return W.events.indexOf(ev); },
  locked(ev) { let i = W.events.indexOf(ev); if (i <= 0 || ev.open) return false; let prev; do prev = W.events[--i]; while (i > 0 && prev.open); return !(save.medals[prev.id] > 0) && !(save.medals[ev.id] > 0); },
  medals() { let n = 0; for (const e of W.events) if (save.medals[e.id] > 0) n++; return n; },
  golds() { let n = 0; for (const e of W.events) if (save.medals[e.id] === 3) n++; return n; },
  rank() { const g = this.golds(), m = this.medals(); const t = m + g; return t >= W.events.length * 2 ? 'Tour Legend' : t >= W.events.length ? 'Pro Rider' : t >= 3 ? 'Local Hero' : t >= 1 ? 'Rookie' : 'Fresh Tracks'; },
};

// ---------------------------------------------------------------- EVENTS (race / trick / bigair / slalom)
const Events = {
  cur: null, phase: 'none', t0: 0, route: null, rivals: [], gates: null, gi: 0, penalty: 0, score: 0, attempts: 0, best: 0, attemptPts: 0, attemptT: 0, playerS: 0,
  countT: 0, lastCount: 0, offT: 0, finishPos: null, rank: 1, pending: 0, missed: 0, passed: 0, labels: [], doneT: 0,
  start(ev) {
    this.abort(true);
    if (!ev.__route) { const rp = ev.routePts ? { pts: ev.routePts, width: ev.width || 30 } : eventRoutePoints(ev); ev.__route = makeRoute(rp.pts, rp.width); }
    const r = this.route = ev.__route;
    this.cur = ev; this.phase = 'count'; this.countT = 3.2; this.lastCount = 4; this.gi = 0; this.penalty = 0; this.score = 0; this.missed = 0; this.passed = 0;
    this.attempts = ev.type === 'bigair' ? 3 : 0; this.best = 0; this.attemptPts = 0; this.attemptT = 0; this.offT = 0; this.playerS = 0; this.bestS = 0; this.stuckT = 0; this.rank = 1; this.doneT = 0;
    this.finishPos = ev.finish ? { x: ev.finish.x, z: ev.finish.z, r: ev.finish.r || 25 } : { x: r.xs[r.n - 1], z: r.zs[r.n - 1], r: 25 };
    let heading = ev.start.heading != null && ev.routePts == null ? ev.start.heading : Math.atan2(r.tx[0], r.tz[0]);
    if (ev.kicker && isFinite(ev.kicker.x) && isFinite(ev.kicker.z)) heading = Math.atan2(ev.kicker.x - ev.start.x, ev.kicker.z - ev.start.z); // big air: aim at the lip
    this.startHeading = isFinite(heading) ? heading : 0;
    placePlayer(ev.start.x, ev.start.z, this.startHeading, 0);
    P.score = 0; P.boost = 0.35;
    // slalom gates
    this.gates = null;
    if (ev.type === 'slalom') {
      let gates = Array.isArray(ev.gates) && ev.gates.length ? ev.gates.map(g => ({ x: g.x, z: g.z, r: g.r || 7 })) : null;
      if (!gates) { gates = []; for (let s = 70, i = 0; s < r.length - 40; s += 65, i++) { routeAt(r, s, _ct); const lat = (i % 2 ? 1 : -1) * r.width * 0.22; gates.push({ x: _ct.x + _ct.tz * lat, z: _ct.z - _ct.tx * lat, r: 7 }); } }
      for (const g of gates) g.s = routeProject(r, g.x, g.z, null, 0);
      gates.sort((a, b) => a.s - b.s); this.gates = gates;
      this.gateObjs = [];
      for (const g of gates) { const o = buildProp('checkpoint_gate', { seed: 1 }); if (o) { routeAt(r, g.s, _ct); o.position.set(g.x, W.height(g.x, g.z), g.z); o.rotation.y = Math.atan2(_ct.tx, _ct.tz); scene.add(o); this.gateObjs.push(o); } }
    }
    // rivals
    this.rivals.forEach(rv => { rv.model.root.visible = false; if (rv.label) rv.model.root.remove(rv.label); });
    this.rivals = [];
    if (ev.type === 'race') {
      // v8: the field is drawn from the whole rival pool (seeded per event, so each race has its own regulars),
      // never your own rider
      const pool = RIVAL_IDX.filter(ci => ci !== G.charIdx); if (!pool.length) pool.push(...RIVAL_IDX);
      const tourIdx = Math.max(0, W.events.indexOf(ev)); const diff = W.events.length > 1 ? tourIdx / (W.events.length - 1) : 0.5;
      const pr = mulberry32(7919 * (tourIdx + 1) + (ev.id || '').length * 31);
      for (let k = pool.length - 1; k > 0; k--) { const j = Math.floor(pr() * (k + 1)); const t = pool[k]; pool[k] = pool[j]; pool[j] = t; }
      const n = Math.min(5, pool.length);
      const lanes = [-5, 5, -10, 10, -2.5];
      for (let i = 0; i < n; i++) {
        const ci = pool[i];
        const rv = new Rival(ci, G.ride, i);
        rv.skill = 0.8 + diff * 0.35 + i * 0.05 + rnd() * 0.08; rv.ambient = false;
        rv.place(r, Math.max(0, 1 - (i % 3) * 3), clamp(lanes[i], -r.width * 0.4, r.width * 0.4), 0);
        rv.model.root.visible = true; if (!rv.model.root.parent) scene.add(rv.model.root);
        if (!rv.label) { rv.label = labelSprite(rv.name, C.cloud); rv.label.position.set(0, 2.3, 0); }
        rv.model.root.add(rv.label);
        this.rivals.push(rv);
        Portraits.request([ci]); // headshots for the results table
      }
    }
    Ambient.hide();
    G.state = 'ride'; cam.mode = 'chase'; cam.reset = true;
    UI.showHud(); UI.closeScreens(); UI.eventIntro(ev);
    { const did = ev.district || (W.districtAt(ev.start.x, ev.start.z) || {}).id || 'summit'; Music.play(Music.radio ? did : ev.type === 'race' ? 'race' : did); } // radio: never changes the song
    P.hypeT = 0;
  },
  abort(silent) {
    if (this.gateObjs) { for (const o of this.gateObjs) scene.remove(o); this.gateObjs = null; }
    for (const rv of this.rivals) { rv.model.root.visible = false; if (rv.label) { rv.model.root.remove(rv.label); rv.label.material.map.dispose(); rv.label.material.dispose(); rv.label = null; } }
    UI.clearCallouts();
    this.rivals = []; this.cur = null; this.phase = 'none'; this.gates = null; this.finishPos = null;
    if (!silent) UI.eventHud(null);
  },
  restart() { const ev = this.cur; if (ev) this.start(ev); },
  update(dt) {
    const ev = this.cur; if (!ev) return;
    if (this.phase === 'count') {
      this.countT -= dt;
      const c = Math.ceil(this.countT);
      if (c !== this.lastCount && c >= 1 && c <= 3) { this.lastCount = c; UI.count(String(c)); Sound.sfx.count(false); Music.hit('countdown'); }
      placePlayer(ev.start.x, ev.start.z, this.startHeading, 0);
      if (this.countT <= 0) {
        this.phase = 'run'; this.t0 = G.sim; UI.count('GO!'); Sound.sfx.count(true); Music.hit('go');
        forwardOf(_f); P.vel.copy(_f).multiplyScalar(14); P.invuln = 1;
        for (const rv of this.rivals) rv.v = 12 + rnd() * 3;
      }
      return;
    }
    if (this.phase !== 'run') return;
    const r = this.route, el = G.sim - this.t0;
    this.playerS = routeProject(r, P.pos.x, P.pos.z, this.playerS, 25);
    // off course? gently put the rider back
    if (r._d > r.width * 0.5 + 90 && ev.type !== 'trick') { this.offT += dt; UI.warn(this.offT > 0.5 ? 'BACK TO THE COURSE!' : ''); if (this.offT > 4) { routeAt(r, this.playerS, _ct); placePlayer(_ct.x, _ct.z, Math.atan2(_ct.tx, _ct.tz), 16); this.offT = 0; UI.warn(''); } }
    else if (this.offT > 0) { this.offT = 0; UI.warn(''); }
    if (r._d > r.width * 0.5 + 220 && ev.type === 'trick') { routeAt(r, this.playerS, _ct); placePlayer(_ct.x, _ct.z, Math.atan2(_ct.tx, _ct.tz), 16); }
    // stuck? (wedged on scenery) -> pop the rider back onto the course a little ahead
    if (this.playerS > this.bestS + 8) { this.bestS = this.playerS; this.stuckT = 0; } else if (ev.type !== 'trick' && !(ev.type === 'bigair')) { this.stuckT += dt; if (this.stuckT > 5) { this.stuckT = 0; routeAt(r, Math.min(r.length - 5, this.bestS + 15), _ct); placePlayer(_ct.x, _ct.z, Math.atan2(_ct.tx, _ct.tz), 18); UI.trick('', 'BACK ON TRACK', 1, 0); } }
    const atFinish = this.playerS >= r.length - 3 || Math.hypot(P.pos.x - this.finishPos.x, P.pos.z - this.finishPos.z) < this.finishPos.r && this.playerS > r.length * 0.6;
    if (ev.type === 'race') {
      let ahead = 0; for (const rv of this.rivals) { if (rv.finished || rv.s > this.playerS) ahead++; }
      this.rank = ahead + 1;
      if (atFinish) this.finish({ time: el });
    } else if (ev.type === 'slalom') {
      while (this.gates && this.gi < this.gates.length && this.playerS >= this.gates[this.gi].s) {
        const g = this.gates[this.gi]; const d = Math.hypot(P.pos.x - g.x, P.pos.z - g.z);
        if (d <= g.r + 1.5) { this.passed++; Sound.sfx.gate(true); UI.trick('', 'GATE ' + (this.gi + 1) + '/' + this.gates.length, 0, 0); P.boost = clamp(P.boost + 0.06, 0, 1); }
        else { this.missed++; this.penalty += 3; Sound.sfx.gate(false); UI.trick('MISSED!', '+3 SEC', 2, 0); FX.shake(0.15); }
        this.gi++;
      }
      if (atFinish) this.finish({ time: el + this.penalty });
    } else if (ev.type === 'trick') {
      const limit = ev.timeLimit || 60;
      if (el >= limit || atFinish) { bankCombo(); this.finish({ score: P.score }); }
    } else if (ev.type === 'bigair') {
      this.attemptT += dt;
      if (this.pending > 0) { this.pending -= dt; if (this.pending <= 0) this.nextAttempt(); }
      else if (this.attemptT > 22 || (atFinish && (P.grounded || P.airT > 6))) this.endAttempt();
    }
  },
  endAttempt() {
    bankCombo();
    const pts = this.attemptPts; this.best = Math.max(this.best, pts); this.attempts--;
    UI.trick(pts > 0 ? 'ATTEMPT SCORE' : 'NO SCORE', pts > 0 ? pts.toLocaleString() : 'try a bigger trick!', pts > 0 ? 0 : 2, 2);
    if (this.attempts <= 0) this.finish({ score: this.best }); else this.pending = 2.6;
  },
  nextAttempt() { const ev = this.cur; this.attemptPts = 0; this.attemptT = 0; placePlayer(ev.start.x, ev.start.z, this.startHeading, 14); P.combo.pts = 0; P.combo.mult = 0; UI.count('TRY ' + (4 - this.attempts)); },
  finish(res) {
    const ev = this.cur; if (!ev || this.phase === 'done') return;
    this.phase = 'done';
    bankCombo();
    let medal = 0, lines = [], title = '';
    const tgt = ev.targetScore || (ev.type === 'bigair' ? 2500 : 6000);
    if (ev.type === 'race') {
      const el = res.time;
      const standings = [{ name: (CHARS[G.charIdx] || {}).name || 'You', t: el, you: true, ci: G.charIdx }];
      const ps = this.playerS; // fair comparison: where each rival is relative to the player when the player crosses the line
      for (const rv of this.rivals) standings.push({ ci: rv.ci, name: rv.name, t: rv.finished ? Math.min(rv.finishT, el - (rv.s - ps) / Math.max(10, rv.v)) : el + (ps - rv.s) / Math.max(10, rv.v) + 0.05 });
      standings.sort((a, b) => a.t - b.t);
      const pos = standings.findIndex(s => s.you) + 1; this.rank = pos;
      medal = pos === 1 ? 3 : pos === 2 ? 2 : pos === 3 ? 1 : 0;
      title = ordinal(pos) + ' PLACE';
      lines = standings.map((s, i) => [ordinal(i + 1) + '  ' + s.name, fmtTime(s.t), s.you, s.ci]);
      this.storeBest(ev, el, true);
    } else if (ev.type === 'slalom') {
      const par = ev.parTime || Math.min(ev.timeLimit || 1e9, this.route.length / 22);
      const t = res.time;
      medal = t <= par ? 3 : t <= par * 1.15 ? 2 : t <= par * 1.35 ? 1 : 0;
      title = fmtTime(t);
      lines = [['Gates', this.passed + ' / ' + (this.gates ? this.gates.length : 0)], ['Penalty', '+' + this.penalty + ' s'], ['Gold time', fmtTime(par)], ['Silver', fmtTime(par * 1.15)]];
      this.storeBest(ev, t, true);
    } else {
      const s = res.score;
      medal = s >= tgt ? 3 : s >= tgt * 0.6 ? 2 : s >= tgt * 0.3 ? 1 : 0;
      title = s.toLocaleString() + ' PTS';
      lines = [['Gold', tgt.toLocaleString()], ['Silver', Math.round(tgt * 0.6).toLocaleString()], ['Bronze', Math.round(tgt * 0.3).toLocaleString()]];
      if (ev.type === 'trick') lines.unshift(['Jumps', String(P.jumps)]);
      this.storeBest(ev, s, false);
    }
    const prev = save.medals[ev.id] | 0;
    if (!ev.synthetic && medal > prev) save.medals[ev.id] = medal;
    persist();
    G.state = 'results';
    cam.mode = 'orbit'; cam.target.copy(P.pos); cam.orbitA = Math.atan2(camera.position.x - P.pos.x, camera.position.z - P.pos.z);
    P.vel.multiplyScalar(0.3);
    Sound.sfx.cheer(medal > 0); Sound.sfx.fanfare(medal > 0); Music.play('results'); Music.hit(medal > 0 ? 'win' : 'lose');
    for (let i = 0; i < 4; i++) setTimeout(() => FX.puffBurst(_lt.copy(P.pos).setY(P.pos.y + 3), 'confetti', 18), i * 350);
    UI.results({ ev, medal, title, lines, prevMedal: prev, newBest: medal > prev });
  },
  storeBest(ev, v, lowerBetter) { const b = save.best[ev.id]; if (b == null || (lowerBetter ? v < b : v > b)) save.best[ev.id] = v; },
  // hooks from physics
  onLand(q) {
    if (this.cur && this.cur.type === 'bigair' && this.phase === 'run' && this.pending <= 0 && (P.airT > 1.3 || P.maxAbove > 5)) this.endAttemptSoon = true;
  },
  onTrick(pts) { if (this.cur && this.cur.type === 'bigair' && this.phase === 'run') this.attemptPts += pts; },
  onBank() { }, onRing() { },
  onWipe() { if (this.cur && this.cur.type === 'bigair' && this.phase === 'run' && this.pending <= 0 && (P.airT > 1.3 || P.maxAbove > 5)) this.endAttemptSoon = true; },
  post() { if (this.endAttemptSoon) { this.endAttemptSoon = false; if (this.phase === 'run' && this.pending <= 0) this.endAttempt(); } },
  // rival contact + flick smacks
  combat(list) {
    if (P.smackCD > 0) P.smackCD -= 1 / 60;
    const hs = Math.hypot(P.vel.x, P.vel.z) || 1, fx = P.vel.x / hs, fz = P.vel.z / hs, rx = -fz, rz = fx;
    let hint = 0;
    for (const rv of list) {
      if (!rv.model.root.visible) continue;
      const dx = rv.pos.x - P.pos.x, dz = rv.pos.z - P.pos.z, dy = rv.pos.y - P.pos.y;
      const d2 = dx * dx + dz * dz; if (d2 > 64 || Math.abs(dy) > 2.5) continue;
      const side = dx * rx + dz * rz, along = dx * fx + dz * fz;
      { // v14 close call with another rider: skim past at speed and the meter jumps (On Tour borrowed it from Burnout)
        const rel = P.vel.length() - rv.v;
        if (rv.stun <= 0 && !(rv.cd > 0) && P.state === 'ride' && Math.abs(along) < 2.2 && Math.abs(side) >= (rv.ambient ? 1.7 : 2.6) && Math.abs(side) < 4.4 && rel > 7 && G.sim - (rv.near || -9) > 4) {
          rv.near = G.sim; P.nearT = G.sim; P.boost = clamp(P.boost + 0.12, 0, 1); P.score += 150; addCombo('Close Call', 150); UI.trick('', 'CLOSE CALL! +150', 0, 0); Sound.sfx.whoosh(false); FX.kick(0.5);
        }
      }
      if (Math.abs(along) < 4 && Math.abs(side) < 6 && rv.stun <= 0 && !rv.ambient) hint = side > 0 ? 1 : -1;
      if (rv.cd > 0 || rv.stun > 0 || P.state !== 'ride') continue;
      const flickHit = ctl.flick && Math.sign(side) === ctl.flick && Math.abs(side) < 6.5 && Math.abs(along) < 5;
      if (flickHit || d2 < (rv.ambient ? 1.7 * 1.7 : 2.6 * 2.6)) {
        const ps = P.vel.length();
        if (rv.ambient && !flickHit && P.boostT <= 0 && ps > rv.v + 2.5) P.vel.multiplyScalar(Math.abs(side) < 0.8 ? 0.8 : 0.94); // ploughing into someone costs you; a shoulder barge hardly does
        if (flickHit || ps > rv.v + 2.5 || P.boostT > 0) this.smack(rv, flickHit);
        else if (rv.v > ps + 2.5 && P.invuln <= 0) { rv.cd = 1.5; P.vel.x -= rx * Math.sign(side) * 5; P.vel.z -= rz * Math.sign(side) * 5; P.vel.multiplyScalar(0.9); UI.trick('SHOVED!', rv.name, 2, 0); Sound.sfx.thud(); FX.shake(0.4); }
        else { rv.cd = 0.8; rv.laneT += Math.sign(side || 1) * 3; P.vel.x -= rx * Math.sign(side) * 2; P.vel.z -= rz * Math.sign(side) * 2; Sound.sfx.bonk(); }
      }
    }
    UI.smackHint(hint);
  },
  smack(rv, flick) {
    rv.stun = 1.9; rv.v *= 0.5; rv.cd = 2; P.boost = clamp(P.boost + 0.18, 0, 1); P.score += 250; addCombo('Smack', 250);
    UI.trick(flick ? 'SMACK!' : 'BODY CHECK!', rv.name + ' goes down! +250', 0, 3); Sound.sfx.smack(); FX.shake(0.35); FX.puffBurst(rv.pos, 'confetti', 12);
  },
};
function buildProp(type, opts) {
  if (typeof ART.build !== 'function') return null;
  try { return ART.build(type, opts || {}); } catch (e) { return null; }
}

// ---------------------------------------------------------------- AMBIENT RIDERS (free roam life)
const Ambient = {
  list: [], on: false,
  show() {
    if (!W.trails.length || this.on) return; this.on = true;
    if (!this.list.length) {
      const n = Math.min(4, RIVAL_IDX.length);
      for (let i = 0; i < n; i++) {
        const ci = RIVAL_IDX[(i * 2 + 1) % RIVAL_IDX.length];
        const rv = new Rival(ci, ['board', 'ski', 'board', 'sled'][i % 4], 10 + i); rv.ambient = true; rv.skill = 0.7 + rnd() * 0.3;
        const t = W.trails[i % W.trails.length]; rv.__route = makeRoute(t.points, t.width || 30);
        rv.place(rv.__route, rnd() * rv.__route.length * 0.8, (rnd() - 0.5) * 10, 16);
        rv.label = labelSprite(rv.name, C.cloud); rv.label.position.set(0, 2.3, 0); rv.model.root.add(rv.label);
        this.list.push(rv);
      }
    }
    for (const rv of this.list) { if (!rv.model.root.parent) scene.add(rv.model.root); rv.model.root.visible = true; }
  },
  hide() { this.on = false; for (const rv of this.list) rv.model.root.visible = false; },
  step(dt) { if (!this.on) return; this.traffic(dt); for (const rv of this.list) rv.step(dt, 0, false); },
  // v14: SSX On Tour's busy slopes. The same few riders are always the ones just down the hill from you, going slower, so there
  // is someone to skim past. They are only moved while behind you or far off, and come back as a speck in the distance.
  tT: 0, k: 0,
  traffic(dt) {
    this.tT -= dt; if (this.tT > 0 || P.state !== 'ride' || P.vel.length() < 12) return; this.tT = 0.5;
    const rv = this.list[this.k = (this.k + 1) % this.list.length]; if (rv.stun > 0) return;
    const hs = Math.hypot(P.vel.x, P.vel.z) || 1, ux = P.vel.x / hs, uz = P.vel.z / hs, dx = rv.pos.x - P.pos.x, dz = rv.pos.z - P.pos.z, d = Math.hypot(dx, dz), al = dx * ux + dz * uz;
    if (!(al < -25 || d > 420)) return;
    let best = null, bd = 60;
    if (!this.routes) this.routes = W.trails.map(t => makeRoute(t.points, t.width || 30));
    for (const r of this.routes) { const s = routeProject(r, P.pos.x, P.pos.z, null, 0); if (r._d < bd && s < r.length - 320) { bd = r._d; best = r; best._s = s; } }
    if (!best) return;
    routeAt(best, best._s, _ra); if (_ra.tx * ux + _ra.tz * uz < 0.5) return;
    rv.place(best, best._s + 190 + rnd() * 110, (rnd() < 0.5 ? -1 : 1) * (3 + rnd() * best.width * 0.25), 17 + rnd() * 5); rv.slow = 18 + rnd() * 7; rv.cd = 0; rv.near = 0;
  },
  visual(dt) { if (!this.on) return; for (const rv of this.list) { const d2 = rv.pos.distanceToSquared(camera.position); rv.model.root.visible = d2 < 500 * 500; if (rv.model.root.visible) rv.visual(dt); } },
};

// ---------------------------------------------------------------- UI (DOM inside #ui)
const ICON = {
  gear: '<svg viewBox="0 0 24 24" width="26" height="26"><path d="M10.3 2.5h3.4l.5 2.6 1.6.7 2.2-1.5 2.4 2.4-1.5 2.2.7 1.6 2.6.5v3.4l-2.6.5-.7 1.6 1.5 2.2-2.4 2.4-2.2-1.5-1.6.7-.5 2.6h-3.4l-.5-2.6-1.6-.7-2.2 1.5-2.4-2.4 1.5-2.2-.7-1.6-2.6-.5v-3.4l2.6-.5.7-1.6-1.5-2.2 2.4-2.4 2.2 1.5 1.6-.7z" fill="currentColor" stroke="currentColor" stroke-width="1" stroke-linejoin="round"/><circle cx="12" cy="12" r="3.6" fill="#fff" stroke="currentColor" stroke-width="1.5"/></svg>',
  pause: '<svg viewBox="0 0 24 24" width="22" height="22"><rect x="5" y="4" width="5" height="16" rx="1.5" fill="currentColor"/><rect x="14" y="4" width="5" height="16" rx="1.5" fill="currentColor"/></svg>',
  sound: '<svg viewBox="0 0 24 24" width="24" height="24"><path d="M4 9h4l5-4v14l-5-4H4z" fill="currentColor"/><path d="M16 8c1.5 1.2 1.5 6.8 0 8M18.5 5.5c3 2.5 3 10.5 0 13" stroke="currentColor" stroke-width="2.2" fill="none" stroke-linecap="round"/></svg>',
  mute: '<svg viewBox="0 0 24 24" width="24" height="24"><path d="M4 9h4l5-4v14l-5-4H4z" fill="currentColor"/><path d="M16 9l5 6M21 9l-5 6" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>',
  gondola: '<svg viewBox="0 0 32 32" width="30" height="30"><path d="M2 5l28 6" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/><path d="M16 8v5" stroke="currentColor" stroke-width="2.4"/><rect x="7" y="13" width="18" height="14" rx="4" fill="currentColor"/><rect x="10" y="16" width="5" height="5" rx="1" fill="#F6F0E1"/><rect x="17" y="16" width="5" height="5" rx="1" fill="#F6F0E1"/></svg>',
  board: '<svg viewBox="0 0 64 64" width="64" height="64"><g transform="rotate(-30 32 32)"><rect x="8" y="25" width="48" height="14" rx="7" fill="#C8372D" stroke="#2B1B17" stroke-width="3.5"/><circle cx="22" cy="32" r="3" fill="#F2C230" stroke="#2B1B17" stroke-width="2"/><circle cx="42" cy="32" r="3" fill="#F2C230" stroke="#2B1B17" stroke-width="2"/><path d="M28 32h8" stroke="#F6F0E1" stroke-width="3" stroke-linecap="round"/></g></svg>',
  ski: '<svg viewBox="0 0 64 64" width="64" height="64"><g transform="rotate(-30 32 32)"><path d="M6 24h46q8 0 8 -6" fill="none" stroke="#2B1B17" stroke-width="9" stroke-linecap="round"/><path d="M6 24h46q8 0 8 -6" fill="none" stroke="#2EB2E6" stroke-width="4.5" stroke-linecap="round"/><path d="M6 40h46q8 0 8 -6" fill="none" stroke="#2B1B17" stroke-width="9" stroke-linecap="round"/><path d="M6 40h46q8 0 8 -6" fill="none" stroke="#FFD23A" stroke-width="4.5" stroke-linecap="round"/></g><path d="M44 8L30 58M54 14L40 60" stroke="#2B1B17" stroke-width="3.5" stroke-linecap="round"/><circle cx="31" cy="54" r="3.5" fill="#EF3B2D" stroke="#2B1B17" stroke-width="2"/><circle cx="41" cy="56" r="3.5" fill="#EF3B2D" stroke="#2B1B17" stroke-width="2"/></svg>',
  sled: '<svg viewBox="0 0 64 64" width="64" height="64"><path d="M8 40h40q10 0 10-10" fill="none" stroke="#2B1B17" stroke-width="5" stroke-linecap="round"/><path d="M14 40v-6M40 40v-6" stroke="#2B1B17" stroke-width="4"/><rect x="8" y="22" width="40" height="12" rx="6" fill="#EF3B2D" stroke="#2B1B17" stroke-width="3.5"/><path d="M16 28h24" stroke="#FFFCF3" stroke-width="3" stroke-linecap="round"/><path d="M48 26q8-2 8-10" fill="none" stroke="#2B1B17" stroke-width="3.5" stroke-linecap="round"/></svg>',
  lock: '<svg viewBox="0 0 24 24" width="22" height="22"><rect x="5" y="10" width="14" height="11" rx="2.5" fill="currentColor"/><path d="M8 10V7a4 4 0 018 0v3" stroke="currentColor" stroke-width="2.6" fill="none"/></svg>',
  back: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M15 4l-8 8 8 8" stroke="currentColor" stroke-width="3.4" fill="none" stroke-linecap="round" stroke-linejoin="round"/></svg>',
  next: '<svg viewBox="0 0 24 24" width="22" height="22"><path d="M9 4l8 8-8 8" stroke="currentColor" stroke-width="3.4" fill="none" stroke-linecap="round" stroke-linejoin="round"/></svg>',
};
function medalSVG(m, size) {
  const col = ['#CFC4B0', '#B8743F', '#B9C3CF', '#E3A93B'][m], hi = ['#E4DCCB', '#D69A62', '#E3E9F0', '#F2C230'][m];
  return `<svg viewBox="0 0 64 80" width="${size}" height="${size * 1.25}"><path d="M20 2l-6 30h12l6-30zM44 2l6 30H38L32 2z" fill="${m ? '#C8372D' : '#A9BCD8'}" stroke="#2B1B17" stroke-width="3" stroke-linejoin="round"/><path d="M22 4l-4 22M42 4l4 22" stroke="${m ? '#2F6B4F' : '#7E8FB8'}" stroke-width="3"/><circle cx="32" cy="52" r="24" fill="${col}" stroke="#2B1B17" stroke-width="3.5"/><circle cx="32" cy="52" r="17" fill="${hi}" stroke="#2B1B17" stroke-width="2.5"/>${m ? '<path d="M32 40l3.6 7.4 8 1.1-5.8 5.6 1.4 8-7.2-3.8-7.2 3.8 1.4-8-5.8-5.6 8-1.1z" fill="#FFF8EC" stroke="#2B1B17" stroke-width="2.2" stroke-linejoin="round"/>' : '<text x="32" y="59" text-anchor="middle" font-size="20" font-family="Lilita One,Arial Black" fill="#7E8FB8">?</text>'}</svg>`;
}
const K = { paper: '#FFFCF3', ink: '#1F1512', red: '#EF3B2D', yel: '#FFD23A', cyan: '#2EB2E6', green: '#27A35B', pink: '#FF6FA8', orange: '#FF8A2A', purple: '#7A5CFF', blue: '#2F6FE0', tape: 'rgba(247,236,196,.93)' };
const MK = "'Permanent Marker','Marker Felt','Lilita One','Arial Black',cursive";
const LL = "'Lilita One','Arial Black',system-ui,sans-serif";
const AN = "'Anton','Bebas Neue','Impact','Arial Narrow Bold','Lilita One',sans-serif"; // v8: bold condensed poster type
const GRAPH = `linear-gradient(rgba(46,178,230,.13) 1px,transparent 1px),linear-gradient(90deg,rgba(46,178,230,.13) 1px,transparent 1px)`;
const SCRIB = (col) => `url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 200 14' preserveAspectRatio='none'><path d='M2 8 C30 2 50 12 80 6 S130 3 160 8 S190 6 198 5' stroke='${col.replace('#', '%23')}' stroke-width='5' fill='none' stroke-linecap='round'/><path d='M8 11 C40 7 70 13 110 9 S170 8 194 10' stroke='${col.replace('#', '%23')}' stroke-width='2.5' fill='none' stroke-linecap='round' opacity='.7'/></svg>")`;
const TORN = 'polygon(3% 0,97% 0,100% 14%,95% 30%,100% 48%,95% 66%,100% 84%,97% 100%,3% 100%,0 84%,5% 66%,0 48%,5% 30%,0 14%)';
const CSS = `
#ui{position:fixed;inset:0;pointer-events:none;font-family:'Nunito',system-ui,sans-serif;font-weight:900;color:${K.ink};z-index:5;overflow:hidden}
#ui *{box-sizing:border-box}
.L{font-family:${LL};font-weight:400;letter-spacing:.5px}
.M{font-family:${MK};font-weight:400;letter-spacing:.3px}
.ink{color:#fff;text-shadow:-2.5px -2.5px 0 ${K.ink},2.5px -2.5px 0 ${K.ink},-2.5px 2.5px 0 ${K.ink},2.5px 2.5px 0 ${K.ink},0 3px 0 ${K.ink},3px 0 0 ${K.ink},-3px 0 0 ${K.ink},0 -3px 0 ${K.ink},4px 5px 0 ${K.ink}}
.cp-touch{position:absolute;inset:0;pointer-events:none;touch-action:none}
.cp-touch.on{pointer-events:auto}
.cp-scr{position:absolute;inset:0;display:none;flex-direction:column;align-items:center;pointer-events:auto;touch-action:manipulation;
  padding:calc(env(safe-area-inset-top) + 14px) calc(env(safe-area-inset-right) + 14px) calc(env(safe-area-inset-bottom) + 16px) calc(env(safe-area-inset-left) + 14px)}
.cp-scr.show{display:flex;animation:cpFade .22s ease-out}
.cp-scr.out{display:flex;animation:cpOut .24s ease-in forwards;pointer-events:none!important;z-index:2}
.cp-scr.show>*{animation:cpRise .5s cubic-bezier(.2,1.25,.4,1) backwards}
.cp-scr.show>*:nth-child(2){animation-delay:.04s}.cp-scr.show>*:nth-child(3){animation-delay:.08s}.cp-scr.show>*:nth-child(4){animation-delay:.12s}.cp-scr.show>*:nth-child(5){animation-delay:.16s}.cp-scr.show>*:nth-child(n+6){animation-delay:.2s}
@keyframes cpFade{from{opacity:0}to{opacity:1}}
@keyframes cpOut{to{opacity:0;translate:0 -16px;scale:.97}}
@keyframes cpRise{from{opacity:0;translate:0 28px}to{opacity:1;translate:0 0}}
/* v8: menus sit on a dark sprayed vignette so type pops off the 3D scene behind */
.cp-scr.menu{isolation:isolate}
.cp-scr.menu::before{content:'';position:absolute;inset:0;z-index:-1;pointer-events:none;background:radial-gradient(120% 60% at 50% 108%,rgba(14,10,24,.78),rgba(14,10,24,0) 70%),linear-gradient(rgba(14,10,24,.45),rgba(14,10,24,0) 16%)}
.cp-splat{position:absolute;pointer-events:none;z-index:-1}
.cp-top{display:flex;align-items:center;gap:12px;width:100%;max-width:470px}
.cp-top .tt{flex:1;display:flex;flex-direction:column;line-height:.9;min-width:0}
.cp-top .tt .L{font-family:${AN};font-size:15px;letter-spacing:4px;color:#fff;opacity:.92;text-shadow:0 2px 0 ${K.ink}}
.cp-top .tt b{font-family:${MK};font-weight:400;font-size:40px;color:#fff;transform:rotate(-5deg);transform-origin:left;margin-top:2px;white-space:nowrap;text-shadow:3px 3px 0 var(--tc,${K.red}),-2px -2px 0 ${K.ink},2px -2px 0 ${K.ink},-2px 2px 0 ${K.ink},2px 2px 0 ${K.ink}}
.cp-top .tt .s{font-family:${MK};font-size:13px;color:#fff;margin-top:6px;opacity:.9;text-shadow:0 2px 0 ${K.ink}}
.cp-scr.over{z-index:3}
@keyframes cpIn{from{opacity:0;transform:translateY(18px) rotate(1deg) scale(.96)}to{opacity:1;transform:none}}
/* sketchbook page panel, taped on */
.cp-panel{background-color:${K.paper};background-image:${GRAPH};background-size:16px 16px;border:3.5px solid ${K.ink};
  border-radius:6px 14px 8px 16px/14px 6px 16px 8px;box-shadow:6px 7px 0 ${K.ink};padding:16px 16px 14px;position:relative;width:100%;max-width:440px}
.cp-panel::before,.cp-panel::after{content:'';position:absolute;top:-14px;width:78px;height:26px;background:${K.tape};clip-path:${TORN};box-shadow:0 1px 0 rgba(0,0,0,.08);pointer-events:none}
.cp-panel::before{left:18px;transform:rotate(-6deg)}
.cp-panel::after{right:22px;transform:rotate(7deg);width:62px}
.cp-panel.notape::before,.cp-panel.notape::after{display:none}
.cp-panel.tilt{transform:rotate(-.8deg)}
.cp-stripe{height:12px;border:3px solid ${K.ink};border-radius:3px 8px 4px 7px;background:repeating-linear-gradient(-45deg,${K.red} 0 11px,#fff 11px 22px,${K.green} 22px 33px,#fff 33px 44px);margin:0 0 12px;transform:rotate(-.6deg)}
.cp-dots{background-color:${K.blue};background-image:radial-gradient(${K.yel} 22%,transparent 24%),radial-gradient(${K.yel} 22%,transparent 24%);background-size:18px 18px;background-position:0 0,9px 9px}
/* sticker buttons: die-cut white halo + ink outline */
.cp-btn{font-family:${MK};font-weight:400;font-size:25px;letter-spacing:.4px;color:#fff;background:${K.red};border:3px solid ${K.ink};
  border-radius:12px 18px 11px 20px/18px 11px 20px 12px;box-shadow:0 0 0 3px #fff,4px 7px 0 3px ${K.ink};min-height:56px;padding:8px 18px;cursor:pointer;display:flex;align-items:center;justify-content:center;gap:10px;
  text-shadow:-2px -2px 0 ${K.ink},2px -2px 0 ${K.ink},-2px 2px 0 ${K.ink},2px 2px 0 ${K.ink},0 3px 0 ${K.ink};transition:transform .08s;-webkit-tap-highlight-color:transparent;user-select:none;-webkit-user-select:none;touch-action:manipulation;margin:3px}
.cp-col>.cp-btn:nth-child(odd){transform:rotate(-1deg)}.cp-col>.cp-btn:nth-child(even){transform:rotate(.8deg)}
.cp-btn:active,.cp-btn.press{transform:translate(2px,5px) rotate(0deg)!important;box-shadow:0 0 0 3px #fff,1px 2px 0 3px ${K.ink}}
.cp-btn.green{background:${K.green}}.cp-btn.gold{background:${K.yel};color:${K.ink};text-shadow:none}.cp-btn.teal{background:${K.cyan}}.cp-btn.mustard{background:${K.orange}}.cp-btn.blue{background:${K.blue}}.cp-btn.salmon{background:${K.pink}}.cp-btn.purple{background:${K.purple}}
.cp-btn.cream{background:#fff;color:${K.ink};text-shadow:none}
.cp-btn.small{font-size:18px;min-height:46px;padding:6px 12px;box-shadow:0 0 0 3px #fff,3px 5px 0 3px ${K.ink}}
.cp-btn.round{width:46px;height:46px;min-height:46px;padding:0;border-radius:50% 46% 52% 48%;font-size:18px}
.cp-btn[disabled]{filter:grayscale(.8) brightness(.95);opacity:.65}
.cp-btn .sub{font-family:'Nunito',sans-serif;font-weight:900;font-size:13px;text-shadow:0 2px 0 ${K.ink};letter-spacing:0}
.cp-btn.gold .sub,.cp-btn.cream .sub{text-shadow:none}
.cp-row{display:flex;gap:12px;width:100%}
.cp-row>*{flex:1}
.cp-col{display:flex;flex-direction:column;gap:13px;width:100%}
.cp-h{font-family:${MK};font-weight:400;font-size:30px;line-height:1.05;margin:0 0 8px;padding-bottom:6px;background:${SCRIB(K.red)} no-repeat left bottom/100% 10px;display:inline-block}
.cp-h.c{display:block;text-align:center;background-size:70% 10px;background-position:center bottom}
.cp-sub{font-size:15px;line-height:1.25;opacity:.85}
.cp-tag{display:inline-block;font-family:${MK};font-weight:400;font-size:14px;letter-spacing:.6px;padding:3px 10px 1px;border:2.5px solid ${K.ink};border-radius:4px 10px 5px 9px;color:#fff;text-shadow:0 2px 0 ${K.ink};transform:rotate(-2deg);box-shadow:2px 2px 0 ${K.ink}}
.cp-spacer{flex:1}
/* logo: marker-scrawled with offset print */
.cp-logo{margin-top:3vh;text-align:center;transform:rotate(-4deg);position:relative}
.cp-logo .pre{display:inline-block;font-family:${MK};font-size:14px;background:${K.yel};border:3px solid ${K.ink};padding:4px 12px 2px;margin-bottom:8px;transform:rotate(3deg);box-shadow:3px 3px 0 ${K.ink};clip-path:${TORN}}
.cp-logo .w{font-family:${MK};font-size:min(22vw,104px);line-height:.9;display:block;white-space:nowrap}
.cp-logo .w span{display:inline-block;animation:cpBoil .5s steps(1) infinite;-webkit-text-stroke:3px ${K.ink};paint-order:stroke fill}
.cp-logo .w span:nth-child(odd){animation-delay:-.25s}
@keyframes cpBoil{0%{transform:rotate(-3deg) translateY(0)}25%{transform:rotate(2deg) translateY(-2px)}50%{transform:rotate(-1deg) translateY(1px)}75%{transform:rotate(3deg) translateY(-1px)}}
.cp-logo .ribbon{display:inline-block;margin-top:10px;font-family:${MK};font-size:40px;padding:6px 36px 2px;border:3.5px solid ${K.ink};color:#fff;background:${K.red};transform:rotate(3deg);
  box-shadow:0 0 0 4px #fff,6px 7px 0 4px ${K.ink};text-shadow:0 3px 0 ${K.ink};letter-spacing:8px;border-radius:4px 12px 6px 14px}
.cp-logo .tagline{margin-top:16px;font-family:${MK};font-size:16px;color:${K.ink};background:#fff;display:inline-block;padding:4px 14px 2px;border:3px solid ${K.ink};border-radius:3px;transform:rotate(-2deg);box-shadow:3px 3px 0 ${K.ink}}
.cp-doodle{position:absolute;pointer-events:none}
.cp-blink{animation:cpBlink 1.1s ease-in-out infinite}
@keyframes cpBlink{50%{opacity:.45}}
/* stats */
.cp-stat{display:flex;align-items:center;gap:8px;font-size:14px;margin:4px 0}
.cp-stat b{width:62px;font-family:${MK};font-weight:400;font-size:15px}
.cp-pip{width:22px;height:16px;border:2.5px solid ${K.ink};border-radius:3px 8px 4px 9px;background:#fff;transform:rotate(-3deg)}
.cp-pip:nth-child(odd){transform:rotate(4deg)}
.cp-pip.on{background:${K.red}}
.cp-card{flex:1;min-width:0;background:#fff;border:3px solid ${K.ink};border-radius:6px 14px 8px 12px;padding:8px 5px;text-align:center;box-shadow:4px 5px 0 ${K.ink};cursor:pointer;transition:transform .1s}
.cp-card.sel{background:${K.yel};transform:rotate(-2deg) translateY(-4px);box-shadow:0 0 0 3px #fff,5px 7px 0 3px ${K.ink}}
.cp-card .t{font-family:${MK};font-size:20px;margin:2px 0}
.cp-card .d{font-size:11.5px;line-height:1.2;font-weight:700}
.cp-card svg{width:54px;height:54px}
/* tour list */
.cp-list{flex:1;overflow-y:auto;-webkit-overflow-scrolling:touch;width:100%;max-width:440px;padding:14px 8px 24px;display:flex;flex-direction:column;gap:14px}
.cp-ev{display:flex;align-items:center;gap:10px;background-color:${K.paper};background-image:${GRAPH};background-size:16px 16px;border:3px solid ${K.ink};border-radius:5px 14px 6px 12px;padding:8px 10px;box-shadow:4px 5px 0 ${K.ink};cursor:pointer;min-height:74px;position:relative}
.cp-ev:nth-child(odd){transform:rotate(-.7deg)}.cp-ev:nth-child(even){transform:rotate(.6deg)}
.cp-ev.locked{background-color:#ECE6D8;box-shadow:2px 3px 0 ${K.ink}}.cp-ev.locked .info,.cp-ev.locked .num{opacity:.5;filter:saturate(.2)}
.cp-ev .num{font-family:${MK};font-size:28px;width:32px;text-align:center;color:${K.red}}
.cp-ev .info{flex:1;min-width:0}
.cp-ev .nm{font-family:${MK};font-size:19px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;margin-top:3px}
.cp-ev .ds{font-size:12px;opacity:.8}
/* gondola map (round) */
.cp-mapwrap{position:relative;margin:10px auto;border:4px solid ${K.ink};border-radius:50%;box-shadow:0 0 0 5px #fff,7px 8px 0 5px ${K.ink};overflow:visible;background:#DCE9F4}
.cp-mapwrap canvas{display:block;width:100%;height:100%;border-radius:50%}
.cp-pin{position:absolute;transform:translate(-50%,-100%);pointer-events:auto;cursor:pointer;display:flex;flex-direction:column;align-items:center;min-width:40px;min-height:40px;justify-content:flex-end}
.cp-pin .dot{width:20px;height:20px;border-radius:50% 50% 50% 0;transform:rotate(-45deg);border:3px solid ${K.ink};background:${K.red};margin-top:2px}
.cp-pin.sel{z-index:2}.cp-pin.sel .dot{background:${K.yel};width:28px;height:28px;box-shadow:0 0 0 3px #fff}
.cp-pin.ev .dot{background:${K.green};border-radius:3px;transform:rotate(8deg);width:14px;height:14px;border-width:2.5px}
.cp-pin.ev{min-width:24px;min-height:24px;pointer-events:none}
.cp-pin.me .dot{background:#fff;border-radius:50%;transform:none;width:16px;height:16px;box-shadow:0 0 0 3px ${K.red}}
.cp-pin.me{pointer-events:none}
/* HUD */
.cp-hud{position:absolute;inset:0;pointer-events:none;display:none}
.cp-hud.show{display:block}
.cp-tl{position:absolute;left:calc(env(safe-area-inset-left) + 12px);top:calc(env(safe-area-inset-top) + 16px);display:flex;flex-direction:column;gap:10px;align-items:flex-start;max-width:62vw}
.cp-tr{position:absolute;right:calc(env(safe-area-inset-right) + 12px);top:calc(env(safe-area-inset-top) + 14px);display:flex;flex-direction:column;align-items:flex-end;gap:10px}
.cp-box{background:#fff;border:3px solid ${K.ink};border-radius:4px 12px 5px 10px;box-shadow:4px 5px 0 ${K.ink};padding:6px 12px 5px;line-height:1;position:relative;transform:rotate(-1.5deg)}
.cp-box::before{content:'';position:absolute;top:-8px;left:-14px;width:44px;height:18px;background:${K.tape};clip-path:${TORN};transform:rotate(-38deg)}
.cp-box .big{font-family:${AN};font-size:34px;letter-spacing:.5px}
.cp-box .sm{font-family:${MK};font-size:13px;letter-spacing:.3px}
.cp-hbtns{display:flex;gap:12px;pointer-events:auto}
.cp-gear svg{transition:transform .3s}.cp-gear:active svg{transform:rotate(60deg)}
.cp-speed{position:absolute;left:calc(env(safe-area-inset-left) + 14px);bottom:calc(env(safe-area-inset-bottom) + 18px);line-height:.8;transform:rotate(-4deg);transform-origin:left bottom}
.cp-speed .v{font-family:${AN};font-size:62px;letter-spacing:-1px}
.cp-speed .u{font-family:${MK};font-size:16px;margin-left:4px}
.cp-speed .sf{display:block;width:max-content;font-family:${MK};font-size:12px;margin-top:8px;background:${K.yel};border:2.5px solid ${K.ink};padding:3px 8px 1px;box-shadow:2px 2px 0 ${K.ink};transform:rotate(3deg);color:${K.ink}}
.cp-boost{position:absolute;right:calc(env(safe-area-inset-right) + 16px);bottom:calc(env(safe-area-inset-bottom) + 20px);width:98px;height:98px;border-radius:50%;pointer-events:auto;touch-action:none;
  background:conic-gradient(${K.yel} calc(var(--f,0)*1turn),#fff 0);border:3.5px solid ${K.ink};box-shadow:0 0 0 4px #fff,4px 7px 0 4px ${K.ink};display:grid;place-items:center;-webkit-user-select:none;user-select:none}
.cp-boost .in{width:66px;height:66px;border-radius:50% 46% 52% 47%;background:${K.red};border:3.5px solid ${K.ink};display:grid;place-items:center;font-family:${MK};font-size:16px;color:#fff;text-shadow:0 2px 0 ${K.ink};transform:rotate(-8deg)}
.cp-boost.full{animation:cpPulse .6s ease-in-out infinite}
.cp-boost.on .in{background:${K.yel};color:${K.ink};text-shadow:none}
.cp-boost.press{transform:translateY(4px)}
@keyframes cpPulse{50%{transform:scale(1.07) rotate(-4deg)}}
.cp-warp{position:absolute;right:calc(env(safe-area-inset-right) + 128px);bottom:calc(env(safe-area-inset-bottom) + 30px);pointer-events:auto}
.cp-combo{position:absolute;left:50%;top:calc(env(safe-area-inset-top) + 210px);transform:translateX(-50%) rotate(-3deg);text-align:center;display:none}
.cp-combo.show{display:block}
.cp-combo .m{font-family:${MK};font-size:30px}
.cp-combo .bar{height:9px;width:130px;margin:4px auto 0;border:2.5px solid ${K.ink};border-radius:2px 6px 3px 5px;background:#fff;overflow:hidden}
.cp-combo .bar i{display:block;height:100%;background:${K.red};transform-origin:left}
.cp-pops{position:absolute;left:0;right:0;top:calc(env(safe-area-inset-top) + 276px);height:0}
.cp-pop{position:absolute;left:3%;right:3%;text-align:center;opacity:0;pointer-events:none}
.cp-pop .n{font-family:${MK};font-size:min(12vw,52px);line-height:1;white-space:nowrap;color:#fff;-webkit-text-stroke:0;
  text-shadow:-3px -3px 0 ${K.ink},3px -3px 0 ${K.ink},-3px 3px 0 ${K.ink},3px 3px 0 ${K.ink},0 4px 0 ${K.ink},4px 0 0 ${K.ink},-4px 0 0 ${K.ink},0 -4px 0 ${K.ink},6px 7px 0 ${K.red}}
.cp-pop.q0 .n{text-shadow:-3px -3px 0 ${K.ink},3px -3px 0 ${K.ink},-3px 3px 0 ${K.ink},3px 3px 0 ${K.ink},0 4px 0 ${K.ink},4px 0 0 ${K.ink},-4px 0 0 ${K.ink},0 -4px 0 ${K.ink},6px 7px 0 ${K.cyan}}
.cp-pop .s{display:inline-block;margin-top:8px;font-family:${MK};font-size:18px;padding:4px 14px 2px;border:3px solid ${K.ink};border-radius:3px 10px 4px 9px;background:#fff;box-shadow:3px 3px 0 ${K.ink};transform:rotate(2deg)}
.cp-pop.q0 .s{background:${K.yel}}.cp-pop.q2 .s{background:#D9E4F2}
.cp-pop.go{animation:cpPop 1.6s cubic-bezier(.2,1.3,.4,1) forwards}
.cp-pop.mega .n{font-size:min(15vw,66px)}
.cp-pop.mega.go{animation:cpPopBig 2.2s cubic-bezier(.2,1.3,.4,1) forwards}
.cp-pop.wipe .n{color:${K.yel}}
@keyframes cpPop{0%{opacity:0;transform:scale(.3) rotate(-10deg)}12%{opacity:1;transform:scale(1.2) rotate(3deg)}22%{transform:scale(1) rotate(-3deg)}75%{opacity:1;transform:translateY(-18px) rotate(-3deg)}100%{opacity:0;transform:translateY(-60px) scale(.9) rotate(-3deg)}}
@keyframes cpPopBig{0%{opacity:0;transform:scale(2.6) rotate(12deg)}10%{opacity:1;transform:scale(.92) rotate(-5deg)}16%{transform:scale(1.06) rotate(-2deg)}22%{transform:scale(1) rotate(-4deg)}80%{opacity:1;transform:translateY(-10px) rotate(-4deg)}100%{opacity:0;transform:translateY(-70px) scale(.9)}}
.cp-banner{position:absolute;left:50%;top:calc(env(safe-area-inset-top) + 118px);transform:translateX(-50%);display:none;white-space:nowrap;text-align:center}
.cp-banner.go{display:block;animation:cpBan 3s ease forwards}
.cp-banner .r{display:inline-block;font-family:${MK};font-size:30px;padding:7px 26px 3px;border:3.5px solid ${K.ink};color:#fff;text-shadow:0 3px 0 ${K.ink};background:${K.red};box-shadow:0 0 0 4px #fff,6px 7px 0 4px ${K.ink};border-radius:3px 12px 4px 10px}
.cp-banner .k{font-family:${MK};font-size:14px;text-align:center;margin-top:10px}
@keyframes cpBan{0%{opacity:0;transform:translateX(-50%) scale(.5) rotate(-8deg)}10%{opacity:1;transform:translateX(-50%) scale(1.08) rotate(1deg)}18%{transform:translateX(-50%) scale(1) rotate(-2deg)}85%{opacity:1;transform:translateX(-50%) rotate(-2deg)}100%{opacity:0;transform:translateX(-50%) translateY(-20px) rotate(-2deg)}}
.cp-count{position:absolute;left:0;right:0;top:30%;text-align:center;font-family:${MK};font-size:120px;opacity:0}
.cp-count.go{animation:cpCnt .9s ease-out forwards}
@keyframes cpCnt{0%{opacity:0;transform:scale(2.4) rotate(12deg)}20%{opacity:1;transform:scale(1) rotate(-5deg)}80%{opacity:1}100%{opacity:0;transform:scale(.8)}}
.cp-prompt{position:absolute;left:0;right:0;margin:0 auto;bottom:calc(env(safe-area-inset-bottom) + 140px);width:min(92vw,400px);display:none;pointer-events:auto}
.cp-prompt.show{display:block;animation:cpIn .3s cubic-bezier(.2,1.4,.4,1)}
.cp-warn{position:absolute;left:0;right:0;top:44%;text-align:center;font-family:${MK};font-size:30px;display:none}
.cp-warn.show{display:block;animation:cpBlink .7s infinite}
.cp-hint.cp-panel{position:absolute;left:0;right:0;margin:0 auto;top:calc(env(safe-area-inset-top) + 200px);width:min(92vw,400px);pointer-events:none;display:none}
.cp-hint.show{display:block;animation:cpIn .4s ease}
.cp-hint .g{display:grid;grid-template-columns:auto 1fr;gap:5px 10px;align-items:center;font-size:14px}
.cp-hint .g b{font-family:${MK};font-weight:400;font-size:15px;color:${K.red}}
.cp-smack{position:absolute;top:52%;font-family:${MK};font-size:22px;display:none;padding:5px 12px 2px;border:3px solid ${K.ink};border-radius:4px 12px 5px 10px;background:${K.yel};box-shadow:3px 4px 0 ${K.ink}}
.cp-smack.l{left:calc(env(safe-area-inset-left) + 10px);display:block;transform:rotate(-6deg)}.cp-smack.r{right:calc(env(safe-area-inset-right) + 10px);display:block;transform:rotate(6deg)}
.cp-arrow{position:absolute;left:50%;bottom:calc(env(safe-area-inset-bottom) + 104px);margin-left:-27px;display:none;filter:drop-shadow(3px 4px 0 ${K.ink})}
.cp-arrow.show{display:block}
.cp-warp.pulse{animation:cpPulse .7s ease-in-out infinite}
.cp-warp .tip{position:absolute;right:-6px;bottom:68px;white-space:nowrap;font-size:14px;background:#fff;border:3px solid ${K.ink};border-radius:3px 10px 4px 9px;padding:3px 9px 1px;color:${K.ink};text-shadow:none;font-family:${MK};display:none;box-shadow:3px 3px 0 ${K.ink}}
.cp-warp.pulse .tip{display:block}
.cp-shade{position:absolute;inset:0;background:rgba(20,14,30,.42)}
.cp-res-medal{display:flex;justify-content:center;margin:-4px 0 4px;animation:cpMed 1s cubic-bezier(.2,1.6,.4,1)}
@keyframes cpMed{0%{transform:scale(0) rotate(-200deg)}100%{transform:none}}
.cp-rows{margin:8px 0 14px;font-size:15px}
.cp-rows .rw-ph{width:30px;height:34px;margin:-9px 6px -9px -2px;vertical-align:middle}
.cp-rows div{display:flex;justify-content:space-between;align-items:center;padding:5px 4px;border-bottom:2.5px dashed rgba(31,21,18,.25)}
.cp-rows div.you{background:${K.yel};border-radius:3px 8px 4px 7px;border-bottom-color:transparent;transform:rotate(-.8deg)}
.cp-loadbar{width:min(70vw,280px);height:22px;border:3.5px solid ${K.ink};border-radius:4px 10px 5px 9px;background:#fff;overflow:hidden;margin-top:14px;box-shadow:3px 4px 0 ${K.ink}}
.cp-loadbar i{display:block;height:100%;width:0;background:repeating-linear-gradient(-45deg,${K.red} 0 10px,${K.yel} 10px 20px);transition:width .2s}
/* ---- v8 roster (rider select) */
.cp-scr.rs{padding:calc(env(safe-area-inset-top) + 8px) 0 calc(env(safe-area-inset-bottom) + 12px);isolation:isolate}
.cp-scr.rs::before{content:'';position:absolute;inset:0;z-index:-1;pointer-events:none;background:linear-gradient(rgba(14,10,24,.62),rgba(14,10,24,0) 17%,rgba(14,10,24,0) 40%,rgba(14,10,24,.5) 62%,rgba(14,10,24,.82))}
.rs-top{display:flex;align-items:center;gap:12px;width:100%;padding:0 14px;max-width:470px}
.rs-title{flex:1;display:flex;flex-direction:column;line-height:.9}
.rs-title .L{font-family:${AN};font-size:15px;letter-spacing:4px;color:#fff;opacity:.9}
.rs-title b{font-weight:400;font-size:40px;color:#fff;transform:rotate(-5deg);transform-origin:left;margin-top:2px;text-shadow:3px 3px 0 var(--rc,${K.red}),-2px -2px 0 ${K.ink},2px -2px 0 ${K.ink},-2px 2px 0 ${K.ink},2px 2px 0 ${K.ink}}
.rs-count{font-family:${AN};color:#fff;font-size:34px;line-height:1;text-shadow:3px 3px 0 ${K.ink}}
.rs-count small{font-size:16px;opacity:.8;margin-left:2px}
.rs-stage{flex:1;min-height:140px;width:100%;position:relative;touch-action:pan-y;max-width:470px}
.rs-big{position:absolute;left:8px;top:-4px;font-family:${AN};font-size:150px;line-height:1;color:transparent;-webkit-text-stroke:3px rgba(255,255,255,.55);pointer-events:none;letter-spacing:-4px}
.rs-arr{position:absolute;top:46%;width:46px;height:46px;border-radius:50%;border:3px solid ${K.ink};background:#fff;color:${K.ink};display:grid;place-items:center;box-shadow:3px 4px 0 ${K.ink};padding:0;cursor:pointer}
.rs-arr:active{transform:translate(2px,3px);box-shadow:1px 1px 0 ${K.ink}}
.rs-arr.l{left:12px}.rs-arr.r{right:12px}
.rs-hint{position:absolute;bottom:2px;left:50%;transform:translateX(-50%) rotate(-3deg);font-size:13px;color:#fff;opacity:.85;text-shadow:0 2px 0 ${K.ink}}
.rs-card{width:calc(100% - 28px);max-width:440px;position:relative;background:${K.paper};border:3px solid ${K.ink};border-radius:5px 14px 7px 12px;box-shadow:6px 7px 0 ${K.ink};padding:34px 14px 12px;margin-top:20px}
.rs-card::after{content:'';position:absolute;right:16px;top:-12px;width:64px;height:24px;background:${K.tape};clip-path:${TORN};transform:rotate(8deg)}
.rs-name{position:absolute;left:-10px;top:-28px;max-width:calc(100% + 2px);background:var(--rc,${K.red});border:3px solid ${K.ink};padding:3px 16px 0;transform:rotate(-3deg);box-shadow:0 0 0 3px #fff,5px 6px 0 3px ${K.ink};border-radius:3px 9px 4px 8px}
.rs-name .nm{display:block;font-family:${AN};font-size:38px;line-height:1.12;color:#fff;letter-spacing:1px;text-shadow:3px 3px 0 ${K.ink};white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.rs-name.go{animation:rsName .5s cubic-bezier(.2,1.5,.4,1)}
@keyframes rsName{0%{transform:translateX(-30px) rotate(-9deg) scale(.8);opacity:0}100%{transform:rotate(-3deg);opacity:1}}
.rs-tags{display:flex;gap:8px;flex-wrap:wrap;margin:0 0 6px;min-height:26px}
.rs-tag{display:inline-flex;align-items:center;gap:5px;font-family:${MK};font-size:13px;padding:2px 9px 0;border:2.5px solid ${K.ink};border-radius:3px 9px 4px 8px;background:#fff;box-shadow:2px 2px 0 ${K.ink};transform:rotate(-2deg)}
.rs-tag.pf{background:${K.yel}}.rs-tag.me{background:${K.ink};color:#fff;transform:rotate(2deg)}
.rs-tag svg{margin:-3px 0}
.rs-blurb{font-size:14px;line-height:1.25;font-weight:800;margin-bottom:8px;min-height:35px}
.rs-stats{display:grid;gap:5px}
.rs-st{display:flex;align-items:center;gap:8px}
.rs-st b{width:64px;font-weight:400;font-size:15px;text-transform:uppercase}
.rs-st .bar{flex:1;display:flex;gap:4px;transform:skewX(-16deg)}
.rs-st .bar i{flex:1;height:14px;border:2.5px solid ${K.ink};background:#fff;transition:background .25s}
.rs-st .bar i.on{background:var(--rc,${K.red})}
.rs-st em{font-style:normal;font-family:${AN};font-size:20px;width:16px;text-align:right}
.rs-strip{width:100%;display:flex;gap:12px;overflow-x:auto;padding:16px 16px 10px;-webkit-overflow-scrolling:touch;scrollbar-width:none;max-width:470px;touch-action:pan-x}
.rs-strip::-webkit-scrollbar{display:none}
.rs-tile{flex:0 0 62px;height:74px;position:relative;border:3px solid ${K.ink};border-radius:7px 12px 6px 11px;background:var(--c);box-shadow:3px 4px 0 ${K.ink};padding:0;cursor:pointer;transition:transform .18s cubic-bezier(.2,1.6,.4,1),box-shadow .18s}
.rs-tile .ph{position:absolute;inset:0;overflow:hidden;border-radius:4px 9px 3px 8px;display:grid;place-items:center;background-image:radial-gradient(rgba(255,255,255,.28) 22%,transparent 24%);background-size:8px 8px}
.rs-tile .ph img{position:absolute;width:118%;left:-9%;bottom:-8%}
.rs-tile .ph b{font-weight:400;font-size:30px;color:#fff;text-shadow:0 3px 0 ${K.ink}}
.rs-tile .no{position:absolute;left:-7px;top:-10px;font-size:12px;line-height:1;background:#fff;border:2px solid ${K.ink};padding:2px 4px 1px;transform:rotate(-8deg);z-index:1}
.rs-tile.sel{transform:translateY(-7px) rotate(-3deg) scale(1.1);box-shadow:0 0 0 3px #fff,0 0 0 6px ${K.yel},5px 7px 0 6px ${K.ink};z-index:1}
.rs-tile.sel .no{background:${K.yel}}
.rs-go{width:calc(100% - 28px);max-width:440px;min-height:62px;font-size:27px;margin-top:2px}
/* ---- v8 title crew + main menu */
.tl-crew{display:flex;justify-content:center;height:96px;margin-bottom:14px;width:100%}
.tl-crew img{width:78px;height:89px;margin:0 -9px;transform:rotate(var(--r));filter:drop-shadow(3px 4px 0 rgba(23,18,28,.85));opacity:0}
.tl-crew.go img{animation:tlCrew .55s cubic-bezier(.2,1.6,.4,1) forwards;animation-delay:var(--d)}
@keyframes tlCrew{from{opacity:0;transform:translateY(40px) rotate(0) scale(.5)}to{opacity:1;transform:rotate(var(--r))}}
.md-head{display:flex;align-items:flex-start;width:100%;max-width:470px}
.md-head .md-logo{flex:1;margin-top:2px}
.md-rider{display:flex;align-items:center;gap:12px;width:100%;max-width:440px;background:${K.paper};border:3px solid ${K.ink};border-radius:6px 14px 7px 12px;box-shadow:5px 6px 0 ${K.ink};padding:8px 14px 8px 8px;margin-bottom:16px;text-align:left;color:${K.ink};cursor:pointer;transform:rotate(-1deg);font:inherit}
.md-rider:active{translate:2px 3px;box-shadow:2px 2px 0 ${K.ink}}
.md-rider .ph{flex:0 0 60px;height:66px;border:3px solid ${K.ink};border-radius:6px 10px 5px 9px;background:var(--rc);background-image:radial-gradient(rgba(255,255,255,.28) 22%,transparent 24%);background-size:8px 8px;position:relative;overflow:hidden;display:grid;place-items:center}
.md-rider .ph img{position:absolute;width:118%;left:-9%;bottom:-8%}
.md-rider .ph b{font-weight:400;font-size:30px;color:#fff;text-shadow:0 3px 0 ${K.ink}}
.md-rider .tx{flex:1;min-width:0;display:flex;flex-direction:column;line-height:1}
.md-rider .k{font-size:12px;opacity:.7}
.md-rider .n{font-family:${AN};font-size:28px;line-height:1.1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.md-rider .r{display:flex;align-items:center;gap:5px;font-family:${MK};font-size:13px}
.md-rider .ch{font-size:15px;background:${K.yel};border:2.5px solid ${K.ink};padding:4px 9px 1px;border-radius:3px 9px 4px 8px;transform:rotate(3deg);box-shadow:2px 2px 0 ${K.ink}}
.md-list{display:flex;flex-direction:column;gap:13px;margin-bottom:6px;width:100%;max-width:440px}
.md-btn{position:relative;display:flex;align-items:center;gap:12px;width:100%;min-height:70px;padding:8px 16px 8px 12px;background:var(--c);color:var(--t,#fff);border:3px solid ${K.ink};border-radius:5px 14px 6px 12px;box-shadow:0 0 0 3px #fff,6px 7px 0 3px ${K.ink};text-align:left;cursor:pointer;font:inherit;overflow:visible;transition:translate .08s}
.md-btn:nth-child(odd){transform:rotate(-1.2deg)}.md-btn:nth-child(even){transform:rotate(.9deg)}
.md-btn:active{translate:3px 5px;box-shadow:0 0 0 3px #fff,2px 2px 0 3px ${K.ink}}
.md-btn .ix{flex:0 0 auto;font-family:${AN};font-size:20px;color:${K.ink};background:#fff;border:2.5px solid ${K.ink};padding:3px 7px 2px;transform:rotate(-6deg);box-shadow:2px 2px 0 ${K.ink}}
.md-btn .tx{flex:1;min-width:0;display:flex;flex-direction:column}
.md-btn b{font-family:${AN};font-weight:400;font-size:34px;line-height:1.05;letter-spacing:1px;text-shadow:3px 3px 0 ${K.ink}}
.md-btn[style*="--t"] b{text-shadow:3px 3px 0 #fff}
.md-btn small{font-family:'Nunito',sans-serif;font-weight:900;font-size:13px;opacity:.95}
.md-btn .pg{display:block;height:8px;margin-top:5px;border:2px solid ${K.ink};background:rgba(255,255,255,.35);border-radius:2px 5px 2px 4px;overflow:hidden;max-width:200px}
.md-btn .pg i{display:block;height:100%;background:${K.yel}}
/* settings */
.cp-set{display:flex;align-items:center;gap:10px;padding:9px 2px;border-bottom:2.5px dashed rgba(31,21,18,.2);min-height:54px}
.cp-set:last-child{border-bottom:0}
.cp-set .lab{flex:1;min-width:0}
.cp-set .lab b{display:block;font-family:${MK};font-weight:400;font-size:18px;line-height:1.1}
.cp-set .lab span{display:block;font-size:12px;opacity:.75;line-height:1.2;margin-top:2px}
.cp-tog{position:relative;width:76px;height:40px;flex:0 0 76px;border:3px solid ${K.ink};border-radius:22px 20px 23px 19px;background:#E6E1D6;box-shadow:3px 4px 0 ${K.ink};cursor:pointer;transition:background .15s}
.cp-tog i{position:absolute;top:3px;left:4px;width:28px;height:28px;border-radius:50% 46% 52% 48%;background:#fff;border:3px solid ${K.ink};transition:left .15s}
.cp-tog::after{content:'OFF';position:absolute;right:8px;top:8px;font-family:${MK};font-size:13px}
.cp-tog.on{background:${K.green}}.cp-tog.on i{left:38px}.cp-tog.on::after{content:'ON';left:9px;right:auto;color:#fff;text-shadow:0 2px 0 ${K.ink}}
.cp-range{-webkit-appearance:none;appearance:none;width:100%;height:30px;background:transparent;margin:4px 0 0;touch-action:pan-x}
.cp-range::-webkit-slider-runnable-track{height:12px;border:3px solid ${K.ink};border-radius:8px 4px 9px 5px;background:linear-gradient(90deg,${K.yel} var(--p,50%),#fff var(--p,50%))}
.cp-range::-moz-range-track{height:8px;border:3px solid ${K.ink};border-radius:8px;background:#fff}
.cp-range::-webkit-slider-thumb{-webkit-appearance:none;width:30px;height:30px;margin-top:-12px;border-radius:50% 45% 52% 47%;background:${K.red};border:3px solid ${K.ink};box-shadow:2px 3px 0 ${K.ink}}
.cp-range::-moz-range-thumb{width:24px;height:24px;border-radius:50%;background:${K.red};border:3px solid ${K.ink}}
.cp-seg{display:flex;border:3px solid ${K.ink};border-radius:5px 12px 6px 11px;overflow:hidden;box-shadow:3px 4px 0 ${K.ink};flex:0 0 auto}
.cp-seg button{font-family:${MK};font-size:15px;border:0;background:#fff;color:${K.ink};padding:8px 12px 6px;min-height:40px;min-width:54px;cursor:pointer}
.cp-seg button+button{border-left:3px solid ${K.ink}}
.cp-seg button.on{background:${K.yel}}
.cp-tiltnote{font-size:12.5px;line-height:1.25;font-weight:800;margin:2px 0 6px;padding:7px 10px 6px;background:#FFF5C9;border:2.5px solid ${K.ink};border-radius:4px 10px 5px 9px;transform:rotate(-.4deg)}
.cp-setscroll{overflow-y:auto;-webkit-overflow-scrolling:touch;max-height:calc(100vh - 210px);margin:0 -4px;padding:0 4px}
.cp-toast{position:absolute;left:50%;bottom:calc(env(safe-area-inset-bottom) + 118px);transform:translateX(-50%) rotate(-2deg);z-index:9;display:none;font-family:${MK};font-size:17px;background:${K.yel};border:3px solid ${K.ink};padding:7px 14px 4px;box-shadow:4px 5px 0 ${K.ink};white-space:nowrap;pointer-events:none;border-radius:3px 10px 4px 9px}
.cp-toast.top{bottom:auto;top:calc(env(safe-area-inset-top) + 80px)}
.cp-toast.go{display:block;animation:cpToast 2.8s ease forwards}
@keyframes cpToast{0%{opacity:0;transform:translateX(-50%) translateY(-12px) rotate(-6deg)}10%{opacity:1;transform:translateX(-50%) rotate(-2deg)}85%{opacity:1}100%{opacity:0}}
.cp-flash{position:absolute;inset:0;background:#fff;opacity:0;pointer-events:none;z-index:4}
.cp-flash.go{animation:cpFlash .45s ease-out}
@keyframes cpFlash{0%{opacity:.5}100%{opacity:0}}
.cp-letter{position:absolute;inset:0;pointer-events:none;z-index:1;opacity:0;transition:opacity .25s;background:linear-gradient(${K.ink} 0 9%,transparent 9% 91%,${K.ink} 91%)}
.cp-letter.on{opacity:.8}
`;
// ---------------------------------------------------------------- v9 UI SKIN: "On Tour notebook"
// SSX On Tour's menus read like a bored metalhead's school notebook: ballpoint + marker doodles (skulls, bolts, flames,
// monsters), black-and-white crude ink with a few loud accents, duct tape, stickers and halftone. Original art only,
// all CSS/SVG. This block overrides the v8 sticker skin where they meet.
const N = { ink: '#141014', paper: '#FBF8EF', red: '#FF2E3B', yel: '#FFE330', mag: '#FF2FB9', cyan: '#22C7F0', grn: '#5BE14A', rule: 'rgba(66,120,210,.24)' };
const RS = "'Rock Salt','Permanent Marker',cursive";
const NOTE = `linear-gradient(90deg,transparent 26px,rgba(255,46,59,.42) 26px 28px,transparent 28px),repeating-linear-gradient(transparent 0 23px,${N.rule} 23px 24px)`;
const HALF = (c, s) => `radial-gradient(${c} 1.1px,transparent 1.5px) 0 0/${s || 7}px ${s || 7}px`;
const DOODLE = { // ballpoint doodles, drawn once as inline SVG (stroke = currentColor)
  skull: '<svg viewBox="0 0 48 48"><path d="M24 4C13 4 7 11 7 20c0 6 3 9 5 11v6h6v-4h3v4h6v-4h3v4h6v-6c2-2 5-5 5-11 0-9-6-16-17-16z" fill="#fff" stroke="currentColor" stroke-width="2.6" stroke-linejoin="round"/><circle cx="17" cy="20" r="4.6" fill="currentColor"/><circle cx="31" cy="20" r="4.6" fill="currentColor"/><path d="M24 25l-3 5h6z" fill="currentColor"/><path d="M9 9l-5-4M39 9l5-4" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/></svg>',
  bolt: '<svg viewBox="0 0 40 52"><path d="M24 2L5 30h12l-5 20 23-30H23z" fill="' + N.yel + '" stroke="currentColor" stroke-width="2.8" stroke-linejoin="round"/></svg>',
  star: '<svg viewBox="0 0 48 48"><path d="M24 3l6 15 16 1-12 10 4 16-14-9-14 9 4-16L2 19l16-1z" fill="#fff" stroke="currentColor" stroke-width="2.6" stroke-linejoin="round"/><path d="M20 22h1M27 22h1M20 29q4 3 8 0" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" fill="none"/></svg>',
  flame: '<svg viewBox="0 0 40 52"><path d="M20 2c3 10 14 14 14 28a14 14 0 0 1-28 0c0-7 4-10 6-15 1 5 3 7 5 7-2-8 0-14 3-20z" fill="' + N.red + '" stroke="currentColor" stroke-width="2.6" stroke-linejoin="round"/><path d="M20 26c2 5 7 6 7 12a7 7 0 0 1-14 0c0-4 4-6 7-12z" fill="' + N.yel + '" stroke="currentColor" stroke-width="2.2"/></svg>',
  eye: '<svg viewBox="0 0 56 36"><path d="M3 18Q28-8 53 18Q28 44 3 18z" fill="#fff" stroke="currentColor" stroke-width="2.6"/><circle cx="28" cy="18" r="9" fill="' + N.cyan + '" stroke="currentColor" stroke-width="2.4"/><circle cx="28" cy="18" r="4" fill="currentColor"/><path d="M8 8l-4-5M18 3l-1-4M38 3l1-4M48 8l4-5" stroke="currentColor" stroke-width="2" stroke-linecap="round"/></svg>',
  crown: '<svg viewBox="0 0 52 36"><path d="M4 32l-2-24 12 10 12-16 12 16 12-10-2 24z" fill="' + N.yel + '" stroke="currentColor" stroke-width="2.6" stroke-linejoin="round"/><circle cx="14" cy="25" r="2.4" fill="' + N.red + '"/><circle cx="26" cy="23" r="2.4" fill="' + N.cyan + '"/><circle cx="38" cy="25" r="2.4" fill="' + N.red + '"/></svg>',
  spiral: '<svg viewBox="0 0 48 48"><path d="M24 24m0-3a3 3 0 1 1-3 3a7 7 0 0 1 7-7a11 11 0 0 1 11 11a15 15 0 0 1-15 15a19 19 0 0 1-19-19" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"/></svg>',
  monster: '<svg viewBox="0 0 56 56"><path d="M10 50V26C10 13 18 6 28 6s18 7 18 20v24l-6-5-6 5-6-5-6 5-6-5z" fill="' + N.grn + '" stroke="currentColor" stroke-width="2.6" stroke-linejoin="round"/><circle cx="21" cy="24" r="6" fill="#fff" stroke="currentColor" stroke-width="2.2"/><circle cx="35" cy="21" r="4" fill="#fff" stroke="currentColor" stroke-width="2.2"/><circle cx="22" cy="25" r="2.2" fill="currentColor"/><circle cx="35" cy="22" r="1.6" fill="currentColor"/><path d="M20 36l3 3 3-3 3 3 3-3 3 3" stroke="currentColor" stroke-width="2.2" fill="none" stroke-linejoin="round"/><path d="M14 10l-5-6M42 10l5-6" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>',
  arrow: '<svg viewBox="0 0 60 30"><path d="M3 20C18 6 36 4 52 13" fill="none" stroke="currentColor" stroke-width="2.8" stroke-linecap="round"/><path d="M44 5l9 8-11 5" fill="none" stroke="currentColor" stroke-width="2.8" stroke-linecap="round" stroke-linejoin="round"/></svg>',
};
function doodles(list) { // [[name, css position string, size px, rotation deg, colour?], ...]
  return list.map(([n, pos, w, r, col]) => `<span class="dd" style="${pos};width:${w}px;transform:rotate(${r || 0}deg);color:${col || N.ink}">${DOODLE[n] || ''}</span>`).join('');
}
const CSS9 = `
/* ---------- base type & surfaces */
#ui{color:${N.ink}}
.dd{position:absolute;pointer-events:none;display:block;filter:drop-shadow(2px 3px 0 rgba(0,0,0,.35));z-index:0}
.dd svg{width:100%;height:auto;display:block}
.cp-scr.menu::before{background:radial-gradient(130% 70% at 50% 110%,rgba(12,8,16,.86),rgba(12,8,16,0) 72%),linear-gradient(rgba(12,8,16,.6),rgba(12,8,16,0) 18%),${HALF('rgba(255,255,255,.06)', 8)}}
.cp-scr.menu::after{content:'';position:absolute;inset:6px;z-index:-1;pointer-events:none;border:3px solid rgba(255,255,255,.55);border-radius:18px 8px 22px 10px/10px 22px 8px 18px;
  opacity:.45}
/* notebook paper panels with duct tape */
.cp-panel{background-color:${N.paper};background-image:${NOTE};background-size:auto,100% 24px;border:3px solid ${N.ink};box-shadow:6px 7px 0 ${N.ink},6px 7px 0 2px rgba(255,255,255,.2);border-radius:3px 10px 4px 12px/12px 4px 10px 3px}
.cp-panel::before,.cp-panel::after{background:linear-gradient(90deg,rgba(255,255,255,.18) 0 2px,transparent 2px 5px) 0 0/5px 100%,linear-gradient(#B9B6AE,#9E9A92);opacity:.94;height:24px;box-shadow:0 2px 0 rgba(0,0,0,.18)}
.cp-h{font-family:${MK};background:${SCRIB(N.red)} no-repeat left bottom/100% 10px}
.cp-h.c{background-size:70% 10px;background-position:center bottom}
.cp-sub{font-weight:800}
.cp-stripe{background:repeating-linear-gradient(-45deg,${N.ink} 0 10px,${N.yel} 10px 20px);border-color:${N.ink}}
/* buttons: marker-filled stickers with halftone, ink outline, white die-cut */
.cp-btn{background-image:${HALF('rgba(0,0,0,.13)', 6)};border-radius:10px 16px 9px 18px/16px 9px 18px 10px}
.cp-btn.green{background-color:${N.grn};color:#fff}.cp-btn.gold{background-color:${N.yel}}.cp-btn.teal{background-color:${N.cyan}}.cp-btn.purple{background-color:#8A4DFF}.cp-btn.cream{background-color:#fff;background-image:none}
.md-btn{background-image:${HALF('rgba(0,0,0,.14)', 7)},linear-gradient(100deg,rgba(255,255,255,.22),rgba(255,255,255,0) 40%);border-radius:4px 14px 5px 12px}
.md-btn::after{content:'';position:absolute;right:12px;top:50%;width:30px;height:18px;margin-top:-9px;background:${N.ink};clip-path:polygon(0 30%,60% 30%,60% 0,100% 50%,60% 100%,60% 70%,0 70%);opacity:.85}
.md-btn .ix{background:${N.ink};color:${N.yel};border-color:#fff}
.md-rider{background-image:${NOTE};background-size:auto,100% 24px}
.cp-ev{background-image:${NOTE};background-size:auto,100% 24px}
.cp-top .tt b{text-shadow:3px 3px 0 var(--tc,${N.red}),-2px -2px 0 ${N.ink},2px -2px 0 ${N.ink},-2px 2px 0 ${N.ink},2px 2px 0 ${N.ink},5px 6px 0 ${N.ink}}
.cp-top .tt .s,.rs-hint{font-family:${RS};font-size:11px;letter-spacing:.2px}
/* logo */
.cp-logo .pre{background:${N.ink};color:#fff;border-color:#fff;box-shadow:3px 3px 0 ${N.red};font-family:${RS};font-size:11px;padding:6px 12px 4px}
.cp-logo .ribbon{background:${N.red};background-image:${HALF('rgba(0,0,0,.18)', 6)}}
.cp-logo .tagline{font-family:${RS};font-size:12px;background:${N.yel}}
.tl-sub{font-family:${RS};font-size:12px;color:#fff;text-shadow:0 2px 0 ${N.ink};margin-top:12px;transform:rotate(-3deg)}
/* ---------- HUD */
.cp-box{background:${N.ink};color:#fff;border:3px solid #fff;box-shadow:0 0 0 3px ${N.ink},4px 6px 0 3px rgba(0,0,0,.55);border-radius:3px 10px 4px 9px}
.cp-box::before{background:linear-gradient(#C9C6BE,#A9A59C);opacity:.95}
.cp-box .sm{font-family:${MK};font-size:12px;color:${N.yel}}
.cp-box .big{font-family:${AN};color:#fff}
.cp-box .pos{display:flex;align-items:flex-start;line-height:.85;margin-top:2px}
.cp-box .pos b{font-family:${AN};font-weight:400;font-size:58px;color:${N.yel};text-shadow:3px 3px 0 ${N.red}}
.cp-box .pos i{font-style:normal;font-family:${AN};font-size:22px;color:${N.yel};margin:2px 0 0 1px}
.cp-box .pos span{font-family:${AN};font-size:20px;color:#fff;opacity:.75;align-self:flex-end;margin-left:4px}
.cp-box .tm{font-family:${AN};font-size:20px;letter-spacing:.5px;margin-top:4px;background:#fff;color:${N.ink};padding:2px 6px 0;transform:rotate(1.5deg);display:inline-block}
.cp-box .gl{height:8px;margin:4px 0 3px;border:2px solid #fff;background:rgba(255,255,255,.15)}.cp-box .gl i{display:block;height:100%;background:${N.grn}}
.cp-box b.hurry{color:${N.red};animation:cpBlink .5s infinite}
.cp-speed{left:calc(env(safe-area-inset-left) + 4px);bottom:calc(env(safe-area-inset-bottom) + 6px);width:124px;height:124px;transform:none;line-height:1}
.cp-speed .gauge{position:absolute;inset:0;overflow:visible;filter:drop-shadow(3px 4px 0 rgba(20,16,20,.6))}
.cp-speed .trk{fill:none;stroke:${N.ink};stroke-width:17;stroke-linecap:round}
.cp-speed .tick{fill:none;stroke:rgba(255,255,255,.7);stroke-width:11;stroke-dasharray:1.4 8.6}
.cp-speed .fill{fill:none;stroke:${N.yel};stroke-width:11;stroke-linecap:round;stroke-dasharray:100 100;stroke-dashoffset:100;transition:stroke-dashoffset .12s linear,stroke .2s}
.cp-speed.hot .fill{stroke:${N.red}}
.cp-speed .rd{position:absolute;left:0;right:0;top:36px;text-align:center}
.cp-speed .v{display:block;font-family:${AN};font-size:44px;color:#fff;letter-spacing:-.5px;-webkit-text-stroke:2px ${N.ink};paint-order:stroke fill;text-shadow:3px 3px 0 ${N.ink}}
.cp-speed .u{display:block;font-family:${MK};font-size:12px;color:#fff;text-shadow:0 2px 0 ${N.ink},1px 0 0 ${N.ink},-1px 0 0 ${N.ink};margin:0}
.cp-speed .sf{position:absolute;left:50%;bottom:-2px;margin:0;transform:translateX(-50%) rotate(-3deg);font-size:11px;background:#fff;padding:2px 7px 0}
.cp-speedlines{position:absolute;inset:-10%;opacity:0;pointer-events:none;transition:opacity .25s;
  background:repeating-conic-gradient(from 3deg at 50% 46%,rgba(255,255,255,0) 0deg 5deg,rgba(255,255,255,.75) 5deg 5.5deg,rgba(255,255,255,0) 5.5deg 11deg);
  -webkit-mask:radial-gradient(circle at 50% 46%,transparent 34%,#000 78%);mask:radial-gradient(circle at 50% 46%,transparent 34%,#000 78%);animation:cpLines .14s steps(2) infinite}
@keyframes cpLines{50%{transform:rotate(2.6deg) scale(1.02)}}
.cp-charge{position:absolute;left:50%;bottom:calc(env(safe-area-inset-bottom) + 150px);width:132px;margin-left:-66px;height:22px;border:3px solid ${N.ink};background:#fff;box-shadow:3px 4px 0 ${N.ink};transform:rotate(-2deg);display:none;overflow:hidden;border-radius:3px 8px 4px 7px}
.cp-charge.show{display:block}
.cp-charge i{position:absolute;inset:0;background:repeating-linear-gradient(-45deg,${N.cyan} 0 8px,#7FE3FF 8px 16px);transform-origin:left;transform:scaleX(0)}
.cp-charge b{position:relative;display:block;text-align:center;font-family:${MK};font-weight:400;font-size:12px;line-height:17px;color:${N.ink}}
.cp-charge.full i{background:repeating-linear-gradient(-45deg,${N.mag} 0 8px,#FF8FDA 8px 16px)}.cp-charge.full{animation:cpChg .3s steps(2) infinite}
@keyframes cpChg{50%{transform:rotate(1deg) scale(1.05)}}
.cp-boost{width:118px;height:118px;right:calc(env(safe-area-inset-right) + 8px);bottom:calc(env(safe-area-inset-bottom) + 10px);background:none;border:0;box-shadow:none;border-radius:50%}
.cp-boost svg{position:absolute;inset:0;transform:rotate(-90deg);overflow:visible;filter:drop-shadow(3px 5px 0 rgba(20,16,20,.6))}
.cp-boost .bg{fill:#fff;stroke:${N.ink};stroke-width:20}
.cp-boost .seg{fill:none;stroke:rgba(255,255,255,.9);stroke-width:12}
.cp-boost .fl{fill:none;stroke:${N.grn};stroke-width:12;stroke-dasharray:0 100;transition:stroke-dasharray .12s,stroke .2s}
.cp-boost .cut{fill:none;stroke:${N.ink};stroke-width:16;stroke-dasharray:.9 49.1}
.cp-boost.yel .fl{stroke:${N.yel}}.cp-boost.hype .fl{stroke:${N.mag}}
.cp-boost .in{position:absolute;left:22px;top:22px;width:74px;height:74px;border-radius:50% 46% 52% 47%;background:${N.red};background-image:${HALF('rgba(0,0,0,.16)', 6)};border:3.5px solid ${N.ink};display:grid;place-items:center;transform:rotate(-8deg);transition:background-color .15s}
.cp-boost .lb{font-family:${MK};font-size:16px;color:#fff;text-shadow:-1.5px -1.5px 0 ${N.ink},1.5px -1.5px 0 ${N.ink},-1.5px 1.5px 0 ${N.ink},1.5px 1.5px 0 ${N.ink},0 3px 0 ${N.ink};line-height:1;text-align:center}
.cp-boost.empty .in{background-color:#9C98A6}
.cp-boost.on .in{background-color:${N.cyan}}
.cp-boost.mon .in{background-color:${N.mag};animation:cpMon .45s ease-in-out infinite}.cp-boost.mon .lb{font-size:13px}
.cp-boost.hype .in{background-color:${N.mag}}
.cp-boost.hype svg{animation:cpHypeRing 1s linear infinite}
@keyframes cpMon{50%{transform:rotate(6deg) scale(1.1)}}
@keyframes cpHypeRing{50%{filter:drop-shadow(0 0 10px ${N.mag}) drop-shadow(3px 5px 0 rgba(20,16,20,.6))}}
.cp-boost .tier{position:absolute;left:50%;top:-14px;transform:translateX(-50%) rotate(4deg);font-family:${MK};font-size:11px;padding:2px 7px 0;background:${N.yel};border:2.5px solid ${N.ink};box-shadow:2px 2px 0 ${N.ink};white-space:nowrap}
.cp-boost .tier:empty{display:none}.cp-boost.hype .tier{background:${N.mag};color:#fff}
.cp-boost.press .in{transform:translateY(4px) rotate(-8deg)}
.cp-hype{position:absolute;inset:0;pointer-events:none;opacity:0;box-shadow:inset 0 0 70px 6px rgba(255,47,185,.65);border:4px solid rgba(255,47,185,.0);transition:opacity .4s}
.cp-hud.hype .cp-hype{opacity:1;animation:cpHype .9s ease-in-out infinite}
@keyframes cpHype{50%{box-shadow:inset 0 0 40px 2px rgba(255,47,185,.4)}}
.cp-warp{right:calc(env(safe-area-inset-right) + 134px);bottom:calc(env(safe-area-inset-bottom) + 30px)}
/* combo meter */
.cp-combo{top:calc(env(safe-area-inset-top) + 92px);transform:translateX(-50%) rotate(-2deg);display:none;align-items:center;gap:6px;flex-wrap:wrap;justify-content:center;width:190px}
.cp-combo.show{display:flex}
.cp-combo .m{font-family:${AN};font-size:30px;color:#fff;-webkit-text-stroke:2px ${N.ink};paint-order:stroke fill;text-shadow:3px 3px 0 ${N.ink}}
.cp-combo .x{font-family:${AN};font-size:24px;line-height:1;padding:4px 8px 2px;background:${N.yel};border:3px solid ${N.ink};box-shadow:2px 3px 0 ${N.ink};transform:rotate(6deg);border-radius:50% 45% 52% 48%}
.cp-combo .x:empty{display:none}.cp-combo .x.bump{animation:cpBump .35s cubic-bezier(.2,1.8,.4,1)}
@keyframes cpBump{0%{transform:scale(1.9) rotate(-12deg)}100%{transform:rotate(6deg)}}
.cp-combo .bar{flex:0 0 150px;height:8px;margin:2px auto 0;border:2.5px solid ${N.ink};background:#fff}
.cp-combo .bar i{background:${N.red}}
/* trick callouts */
.cp-pops{top:calc(env(safe-area-inset-top) + 150px)}
.cp-pop .n{color:#fff;text-shadow:-3px -3px 0 ${N.ink},3px -3px 0 ${N.ink},-3px 3px 0 ${N.ink},3px 3px 0 ${N.ink},0 4px 0 ${N.ink},4px 0 0 ${N.ink},-4px 0 0 ${N.ink},0 -4px 0 ${N.ink},6px 7px 0 ${N.red}}
.cp-pop.q0 .n{text-shadow:-3px -3px 0 ${N.ink},3px -3px 0 ${N.ink},-3px 3px 0 ${N.ink},3px 3px 0 ${N.ink},0 4px 0 ${N.ink},4px 0 0 ${N.ink},-4px 0 0 ${N.ink},0 -4px 0 ${N.ink},6px 7px 0 ${N.cyan}}
.cp-pop.mega .n{color:${N.yel};text-shadow:-3px -3px 0 ${N.ink},3px -3px 0 ${N.ink},-3px 3px 0 ${N.ink},3px 3px 0 ${N.ink},0 4px 0 ${N.ink},4px 0 0 ${N.ink},-4px 0 0 ${N.ink},0 -4px 0 ${N.ink},7px 8px 0 ${N.mag}}
.cp-pop .s{font-family:${AN};font-size:20px;letter-spacing:.5px;background:#fff;border-radius:2px;padding:3px 12px 1px;transform:rotate(-2deg)}
.cp-pop.q0 .s{background:${N.yel}}.cp-pop.q2 .s{background:#CFD6E2}
.cp-pop.small .s{font-family:${MK};font-size:16px;background:${N.ink};color:#fff;border-color:#fff;box-shadow:0 0 0 2.5px ${N.ink},3px 4px 0 2px rgba(0,0,0,.5)}
.cp-pop.small.q0 .s{color:${N.yel}}
.cp-pop .mx{position:absolute;right:8%;top:-22px;font-family:${AN};font-size:26px;padding:6px 8px 3px;background:${N.mag};color:#fff;border:3px solid ${N.ink};border-radius:50% 46% 52% 48%;box-shadow:2px 3px 0 ${N.ink};transform:rotate(12deg);text-shadow:2px 2px 0 ${N.ink}}
.cp-banner .r{background:${N.ink};color:${N.yel};border-color:#fff;box-shadow:0 0 0 3px ${N.ink},6px 7px 0 3px ${N.red};text-shadow:3px 3px 0 ${N.red}}
.cp-banner .k{font-family:${RS};font-size:11px}
.cp-count{font-family:${AN};color:${N.yel};-webkit-text-stroke:4px ${N.ink};paint-order:stroke fill;text-shadow:6px 7px 0 ${N.red}}
/* ---------- now playing (radio cassette label) */
.cp-np{position:absolute;left:50%;bottom:calc(env(safe-area-inset-bottom) + 12px);z-index:9;width:min(318px,84vw);display:none;align-items:center;gap:9px;padding:7px 8px 7px 9px;pointer-events:auto;cursor:pointer;
  background:${N.ink};color:#fff;border:3px solid #fff;box-shadow:0 0 0 3px ${N.ink},5px 6px 0 3px rgba(0,0,0,.45);border-radius:6px 12px 5px 11px;transform:translateX(-50%) rotate(-1.5deg)}
.cp-np.ride{bottom:auto;top:calc(env(safe-area-inset-top) + 64px);width:min(270px,66vw)}
.cp-np.go{display:flex;animation:cpNp 5.2s ease forwards}
@keyframes cpNp{0%{opacity:0;transform:translateX(-50%) translateY(-18px) rotate(-8deg)}8%{opacity:1;transform:translateX(-50%) rotate(-1.5deg)}88%{opacity:1}100%{opacity:0;transform:translateX(-50%) translateY(-8px) rotate(-1.5deg)}}
.np-reel{flex:0 0 46px;height:30px;border:2.5px solid #fff;border-radius:6px;background:#2a222c;display:flex;align-items:center;justify-content:space-around}
.np-reel i{width:13px;height:13px;border-radius:50%;border:3px dotted #fff;animation:cpReel 1.2s linear infinite}
@keyframes cpReel{to{transform:rotate(360deg)}}
.np-tx{flex:1;min-width:0;line-height:1.1}
.np-st{display:flex;gap:5px;align-items:baseline;white-space:nowrap;overflow:hidden}
.np-st .fq{font-family:${AN};font-weight:400;font-size:13px;color:${N.ink};background:${N.yel};padding:1px 4px 0}
.np-st .fq:empty{display:none}
.np-st .sn{font-family:${MK};font-size:12px;color:${N.yel};overflow:hidden;text-overflow:ellipsis}
.np-t{font-family:${MK};font-size:15px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.np-a{font-size:11px;opacity:.8;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.np-dial{flex:0 0 38px;height:38px;border-radius:50%;border:2.5px solid #fff;background:${N.red};color:#fff;display:grid;place-items:center;padding:0;cursor:pointer}
.np-dial:active{transform:scale(.9) rotate(40deg)}
.np-hint{position:absolute;right:46px;bottom:-11px;font-family:${MK};font-size:9px;background:#fff;color:${N.ink};padding:1px 5px 0;border:2px solid ${N.ink};transform:rotate(-3deg)}
.cp-np.noradio .np-dial,.cp-np.noradio .np-hint{display:none}
/* ---------- settings: radio dial */
.rd-grid{display:grid;grid-template-columns:1fr 1fr;gap:10px;padding:2px 2px 12px;border-bottom:2.5px dashed rgba(20,16,20,.2)}
.rd-card{position:relative;display:flex;flex-direction:column;align-items:flex-start;gap:1px;min-height:84px;padding:8px 10px 8px 10px;text-align:left;cursor:pointer;font:inherit;color:${N.ink};
  background-color:var(--sc);background-image:${HALF('rgba(0,0,0,.14)', 6)};border:3px solid ${N.ink};border-radius:5px 12px 6px 10px;box-shadow:3px 4px 0 ${N.ink};transition:transform .12s}
.rd-card:nth-child(odd){transform:rotate(-1deg)}.rd-card:nth-child(even){transform:rotate(1deg)}
.rd-card .rd-ic{position:absolute;right:6px;top:6px}
.rd-card .rd-fq{font-family:${AN};font-size:24px;line-height:1;color:#fff;-webkit-text-stroke:1.5px ${N.ink};paint-order:stroke fill;text-shadow:2px 2px 0 ${N.ink}}
.rd-card .rd-nm{font-family:${MK};font-size:14px;line-height:1.05;max-width:100%;padding-right:26px}
.rd-card .rd-gn{font-size:10.5px;font-weight:900;opacity:.85}
.rd-card.on{box-shadow:0 0 0 3px #fff,0 0 0 6px ${N.ink},5px 7px 0 6px ${N.ink};transform:rotate(-2deg) scale(1.03)}
.rd-card.on::after{content:'ON AIR';position:absolute;left:-6px;bottom:-11px;font-family:${MK};font-size:11px;background:${N.ink};color:${N.yel};padding:2px 7px 0;border:2px solid #fff;transform:rotate(-5deg);animation:cpBlink 1.2s infinite}
.cp-set .lab b{font-family:${MK}}
.cp-tog.on{background:${N.grn}}
/* ---------- rider select */
.rs-card{background-color:${N.paper};background-image:${NOTE};background-size:auto,100% 24px;border-radius:3px 12px 4px 10px}
.rs-name{background:${N.ink};box-shadow:0 0 0 3px #fff,5px 6px 0 3px var(--rc,${N.red})}
.rs-name .nm{text-shadow:3px 3px 0 var(--rc,${N.red})}
.rs-tag.x{background:${N.ink};color:#fff;transform:rotate(1.5deg)}
.rs-blurb{font-family:'Nunito',sans-serif}
.rs-st .bar i.on{background:var(--rc,${N.red});background-image:${HALF('rgba(0,0,0,.18)', 5)}}
.rs-big{-webkit-text-stroke:3px rgba(255,255,255,.4)}
/* ---------- results / pause / loading */
.cp-res-medal{position:relative}
.res-stamp{position:absolute;right:6px;top:2px;font-family:${MK};font-size:15px;color:${N.red};border:3px solid ${N.red};padding:3px 8px 1px;transform:rotate(14deg);opacity:.85;border-radius:4px;letter-spacing:1px}
.cp-rows div.you{background:${N.yel}}
.ld-card{box-sizing:border-box;position:relative;width:min(84vw,330px);padding:22px 20px 18px;background-color:${N.paper};background-image:${NOTE};background-size:auto,100% 24px;border:3px solid ${N.ink};box-shadow:7px 8px 0 ${N.red};transform:rotate(-2deg);text-align:center}
.ld-card{overflow:visible}.ld-card .cp-logo .w{white-space:nowrap}
.ld-card .msg{font-family:${RS};font-size:13px;margin-top:10px}
.ld-tip{font-size:12px;font-weight:800;margin-top:10px;opacity:.8}
`;
const stationName = st => String((st && (st.name || st.id)) || 'Radio').replace(/\s*\d{2,3}(\.\d)?\s*(FM|AM)?\b/i, '').replace(/\s{2,}/g, ' ').trim() || String(st.name || st.id);
function stationLook(st, i) { // colour, genre word and a little doodle per station (by id/name, else by order)
  const k = ((st && (st.genre || st.id || st.name)) || '').toLowerCase();
  const L = [
    [/rock|punk|metal/, '#FF2E3B', 'ROCK', '<svg viewBox="0 0 32 32" width="30" height="30"><path d="M16 2l3 9h9l-7 6 3 10-8-6-8 6 3-10-7-6h9z" fill="#fff" stroke="#141014" stroke-width="2.4" stroke-linejoin="round"/></svg>'],
    [/house|dance|electro|techno/, '#22C7F0', 'HOUSE', '<svg viewBox="0 0 32 32" width="30" height="30"><circle cx="16" cy="16" r="13" fill="#141014"/><circle cx="16" cy="16" r="5" fill="#fff"/><circle cx="16" cy="16" r="1.6" fill="#141014"/><path d="M6 12a11 11 0 0 1 6-6" stroke="#fff" stroke-width="1.6" fill="none"/></svg>'],
    [/rap|hip|hop/, '#FFE330', 'RAP', '<svg viewBox="0 0 32 32" width="30" height="30"><rect x="11" y="3" width="10" height="17" rx="5" fill="#fff" stroke="#141014" stroke-width="2.4"/><path d="M7 15a9 9 0 0 0 18 0M16 24v5M11 29h10" stroke="#141014" stroke-width="2.4" fill="none" stroke-linecap="round"/></svg>'],
    [/country|folk|western|bluegrass/, '#FF8A1F', 'COUNTRY', '<svg viewBox="0 0 32 32" width="30" height="30"><path d="M3 20c4 3 22 3 26 0l-3-2c-1-8-4-12-6-12l-2 2-2-2c-3 0-5 4-6 12z" fill="#fff" stroke="#141014" stroke-width="2.4" stroke-linejoin="round"/></svg>'],
  ];
  for (const [re, col, genre, icon] of L) if (re.test(k)) return { col, genre, icon };
  const d = L[(i || 0) % L.length]; return { col: d[1], genre: ((st && st.genre) || 'RADIO').toUpperCase(), icon: d[3] };
}
const GAUGE_D = 'M18.43 84 A48 48 0 1 1 101.57 84';
const $ = (sel, root) => (root || document).querySelector(sel);
// ---------------------------------------------------------------- v11: a smaller, quieter ride screen
const CSS11 = `
.cp-hud .cp-box{scale:.62;transform-origin:left top}
.cp-hud .cp-box::before,.cp-hud .sf,.cp-hud .cp-boost .tier,.cp-hud .cp-warp .tip{display:none!important}
.cp-hbtns{gap:8px}.cp-hbtns .cp-btn.round{width:36px;height:36px;min-height:36px;border-width:2px;box-shadow:none;opacity:.75}
.cp-hbtns .cp-btn svg{width:18px;height:18px}
.cp-hud .cp-speed{scale:.56;transform-origin:left bottom;opacity:.85}
.cp-hud .cp-boost{scale:.68;transform-origin:right bottom;opacity:.92}
.cp-hud .cp-boost.hype svg,.cp-hud .cp-boost.mon .in,.cp-hud .cp-warp.pulse{animation:none}
.cp-hud .cp-warp{scale:.66;transform-origin:right bottom;right:calc(env(safe-area-inset-right) + 100px);bottom:calc(env(safe-area-inset-bottom) + 24px);opacity:.8}
.cp-hud .cp-combo{scale:.6;transform-origin:center top;top:calc(env(safe-area-inset-top) + 58px)}
.cp-hud .cp-pops{top:calc(env(safe-area-inset-top) + 98px)}
.cp-hud .cp-pop .n{text-shadow:-2px -2px 0 ${N.ink},2px -2px 0 ${N.ink},-2px 2px 0 ${N.ink},2px 2px 0 ${N.ink},0 3px 0 ${N.ink}!important}
.cp-hud .cp-pop .s{font-size:13px!important;border-width:2px;padding:2px 8px 0;margin-top:5px;box-shadow:none!important}
.cp-hud .cp-pop .mx{display:none!important}
.cp-hud .cp-banner{scale:.5;transform-origin:0 100%;top:auto;bottom:calc(env(safe-area-inset-bottom) + 118px)}
.cp-hud .cp-banner .k{display:none}.cp-hud .cp-banner .r{box-shadow:none}
.cp-hud .cp-count{font-size:72px;-webkit-text-stroke-width:3px;text-shadow:none}
.cp-hud .cp-warn{font-size:20px}.cp-hud .cp-smack{font-size:15px;box-shadow:none;border-width:2px}
.cp-hud .cp-charge{width:84px;height:9px;margin-left:-42px;border-width:2px;box-shadow:none;bottom:calc(env(safe-area-inset-bottom) + 96px);animation:none!important;opacity:.85}
.cp-hud .cp-charge b{display:none}
.cp-hud .cp-arrow{scale:.6;transform-origin:center bottom;filter:none}
.cp-hud .cp-prompt{scale:.8;transform-origin:center bottom;bottom:calc(env(safe-area-inset-bottom) + 104px)}
.cp-hud .cp-speedlines{filter:opacity(.45)}
.cp-hud.hype .cp-hype{animation:none;opacity:.35}
.cp-hud .cp-hint.cp-panel{top:auto;bottom:calc(env(safe-area-inset-bottom) + 120px);width:min(74vw,280px);padding:10px 14px}
.cp-np.ride{scale:.72;transform-origin:center top;top:calc(env(safe-area-inset-top) + 8px);margin-left:-20px}
.cp-flash{filter:opacity(.3)}
.cp-toast{font-size:13px;box-shadow:none;border-width:2px}
.cp-scr{zoom:.9}
/* ride screen off: only a ghost of the gear. The BOOST spot stays live but unseen */
.cp-bare .cp-hud>*:not(.cp-tr):not(.cp-boost),.cp-bare .cp-hud .b-pause,.cp-bare .cp-np,.cp-bare .cp-toast,.cp-bare .cp-flash,.cp-bare .cp-letter,.cp-bare #slop-tab{display:none!important}
.cp-bare .cp-hud .cp-boost{opacity:0!important}.cp-bare .cp-hud .cp-gear{opacity:.28!important}
/* the odd machine-made hiccup */
#c.sl-a{animation:slA .5s steps(1) 1}
@keyframes slA{0%{filter:saturate(2.6) contrast(1.25) blur(1.5px);transform:skewX(3deg) scale(1.03)}35%{filter:saturate(3) hue-rotate(50deg);transform:translateX(-9px) scale(1.02)}70%{filter:saturate(1.8) blur(3px);transform:none}100%{filter:none;transform:none}}
.sl{position:absolute;z-index:6;pointer-events:none;font:600 12px/1.35 system-ui,-apple-system,sans-serif;color:#1d1d24}
.sl-pic{width:132px;background:#fff;border-radius:12px;overflow:hidden;box-shadow:0 6px 24px rgba(90,60,255,.45);animation:slPop 1.9s steps(12) forwards}
.sl-pic img{display:block;width:100%;height:132px;object-fit:cover}.sl-pic span{display:block;padding:5px 8px 6px;font-size:10px}
.sl-chat{max-width:210px;padding:9px 12px;border-radius:16px 16px 16px 4px;color:#fff;background:linear-gradient(100deg,#6a5cff,#b05cff 60%,#ff7ac6);animation:slPop 2.8s ease forwards}
.sl-box{border:2px solid #39ff7a;animation:slBox 1.5s steps(9) forwards}
.sl-box b{position:absolute;left:-2px;top:-17px;background:#39ff7a;color:#000;font:700 11px/15px ui-monospace,Menlo,monospace;padding:0 4px;white-space:nowrap}
@keyframes slPop{0%{opacity:0;scale:.9}8%,86%{opacity:1;scale:1}100%{opacity:0}}
@keyframes slBox{0%{opacity:0}12%,85%{opacity:1}100%{opacity:0}}
`;
// v11 SLOP: once in a long while the punk drops for a second and the AI underneath shows. Rare on purpose: one at a time,
// a minute or two apart, never the same one twice running, never mid-trick.
const Slop = {
  next: 40, last: -1, garbleNext: false, busy: 0,
  CHAT: ["Great question! Snow is a type of weather.", "As a large language mountain, I cannot feel the cold.", "You're absolutely right to fall there.", "It's not just a snowboard. It's a journey.", "Would you like 10 more tips for being radical?", "Certainly! Here is your gnarly moment:"],
  PICS: ["Snowboard man, 4K, correct hands", "Pasta board (real)", "Q3 synergy was gnarly. Agree?"],
  TAGS: [['skateboard 0.41', 'hot dog 0.87'], ['person?? 0.12', 'umbrella 0.93'], ['toaster 0.78', 'giraffe 0.66']],
  pick(a) { return a[Math.floor(Math.random() * a.length)]; },
  garble(n) { // one trick name, spelled the way an image model spells
    if (!this.garbleNext || !n || n.length < 6) return n; this.garbleNext = false;
    const c = n.split(''); for (let i = 1; i < c.length - 1; i += 3) { if (c[i] === ' ' || c[i + 1] === ' ') continue; const t = c[i]; c[i] = c[i + 1]; c[i + 1] = t; }
    c.splice(Math.floor(c.length / 2), 0, c[Math.floor(c.length / 2)]); return c.join('').replace(/0/, 'O̷').replace(/E/, 'Ǝ');
  },
  add(cls, html, css, ms) { const d = document.createElement('div'); d.className = 'sl ' + cls; d.innerHTML = html; d.style.cssText = css; document.getElementById('ui').appendChild(d); setTimeout(() => d.remove(), ms); return d; },
  glitch() { const c = document.getElementById('c'); c.classList.remove('sl-a'); void c.offsetWidth; c.classList.add('sl-a'); setTimeout(() => c.classList.remove('sl-a'), 560); },
  pic() { const i = Math.floor(Math.random() * this.PICS.length), im = new Image(); im.onload = () => { this.glitch(); const d = this.add('sl-pic', '', (Math.random() < 0.5 ? 'left:14px;' : 'right:14px;') + 'top:27%', 1900); const sp = document.createElement('span'); sp.textContent = '✨ ' + this.PICS[i]; d.append(im, sp); }; im.src = 'slop/' + (i + 1) + '.jpg'; },
  chat() { this.add('sl-chat', '✨ ' + this.pick(this.CHAT), 'left:16px;top:24%', 2800); },
  vision() { // object detection, wrong
    const t = this.pick(this.TAGS), w = window.innerWidth, h = window.innerHeight, v = new V3().copy(P.pos); v.y += 0.9; v.project(camera);
    const x = (v.x * 0.5 + 0.5) * w, y = (0.5 - v.y * 0.5) * h;
    this.add('sl-box', `<b>${t[0]}</b>`, `left:${x - 46}px;top:${y - 58}px;width:92px;height:116px`, 1500); this.add('sl-box', `<b>${t[1]}</b>`, `left:${w * 0.1}px;top:${h * 0.34}px;width:${w * 0.24}px;height:${h * 0.12}px`, 1500);
  },
  twin() { // the model forgets how many riders (or arms) there are
    const p = playerRider && playerRider.parts; if (!p || !p.rig) return this.glitch();
    const c = p.rig.clone(true); c.rotation.y += 0.7; c.position.x += 0.22; c.position.y += 0.12; playerRider.root.add(c); this.glitch(); const root = playerRider.root; setTimeout(() => root.remove(c), 850);
  },
  fire(k) { const list = SET.hud ? ['glitch', 'pic', 'chat', 'vision', 'twin', 'word'] : ['glitch', 'twin']; // ride screen off: nothing on top of the picture
    if (k == null) { do k = this.pick(list); while (k === this.last); } this.last = k;
    if (k === 'word') this.garbleNext = true; else this[k](); return k; },
  update(dt) {
    if (G.state !== 'ride' || (Events.cur && Events.phase !== 'run')) return;
    this.next -= dt; if (this.next > 0 || !P.grounded || P.state !== 'ride') return;
    this.next = 75 + Math.random() * 90; this.fire();
  },
};

const UI = (() => {
  const ui = document.getElementById('ui') || document.body.appendChild(Object.assign(document.createElement('div'), { id: 'ui' }));
  const st = document.createElement('style'); st.textContent = CSS + CSS9 + CSS11; document.head.appendChild(st);
  try { // marker font for the sketchbook look (Google Fonts is allowed by the page rules)
    if (!document.querySelector('link[data-cp-font]')) { const lk = document.createElement('link'); lk.rel = 'stylesheet'; lk.dataset.cpFont = 1; lk.href = 'https://fonts.googleapis.com/css2?family=Anton&family=Permanent+Marker&family=Rock+Salt&display=swap'; document.head.appendChild(lk); }
  } catch (e) { }
  const touch = document.createElement('div'); touch.className = 'cp-touch'; ui.appendChild(touch); bindInput(touch);
  touch.addEventListener('pointerdown', () => { if (hint.classList.contains('show') && G.sim - hintT > 2.5) hideHint(); });
  const hud = document.createElement('div'); hud.className = 'cp-hud'; ui.appendChild(hud);
  hud.innerHTML = `
    <div class="cp-tl"><div class="cp-box ev" style="display:none"></div><div class="cp-box sc"><div class="sm">SCORE</div><div class="big L">0</div></div></div>
    <div class="cp-hype"></div>
    <div class="cp-tr"><div class="cp-hbtns"><button class="cp-btn cream round cp-gear b-gear" aria-label="Settings">${ICON.gear}</button><button class="cp-btn cream round b-pause" aria-label="Pause">${ICON.pause}</button></div></div>
    <div class="cp-banner"><div class="r"></div><div class="k ink L"></div></div>
    <div class="cp-combo"><div class="m"></div><div class="x"></div><div class="bar"><i></i></div></div>
    <div class="cp-pops"></div>
    <div class="cp-count ink"></div>
    <div class="cp-warn ink"></div>
    <div class="cp-smack"></div>
    <div class="cp-speedlines"></div>
    <div class="cp-speed"><svg class="gauge" viewBox="0 0 120 120" width="124" height="124"><path class="trk" d="${GAUGE_D}"/><path class="tick" d="${GAUGE_D}"/><path class="fill" d="${GAUGE_D}" pathLength="100"/></svg>
      <div class="rd"><span class="v">0</span><span class="u">KM/H</span></div><div class="sf">SNOW</div></div>
    <div class="cp-charge"><i></i><b>CHARGE</b></div>
    <button class="cp-btn green round cp-warp" style="width:58px;height:58px" aria-label="Gondola map">${ICON.gondola}<span class="tip">GONDOLA UP!</span></button>
    <div class="cp-boost"><svg viewBox="0 0 120 120" width="118" height="118"><circle class="bg" cx="60" cy="60" r="50"/><circle class="seg" cx="60" cy="60" r="50" pathLength="100"/><circle class="fl" cx="60" cy="60" r="50" pathLength="100"/><circle class="cut" cx="60" cy="60" r="50" pathLength="100"/></svg>
      <div class="in"><span class="lb">BOOST</span></div><div class="tier"></div></div>
    <div class="cp-prompt"></div>
    <div class="cp-arrow"><svg viewBox="0 0 60 60" width="54" height="54"><path d="M30 4L54 40H40V56H20V40H6z" fill="${C.gold}" stroke="${C.ink}" stroke-width="5" stroke-linejoin="round"/></svg></div>
    <div class="cp-hint cp-panel"></div>`;
  const letter = document.createElement('div'); letter.className = 'cp-letter'; ui.insertBefore(letter, hud);
  const flashEl = document.createElement('div'); flashEl.className = 'cp-flash'; ui.appendChild(flashEl);
  const toastEl = document.createElement('div'); toastEl.className = 'cp-toast'; ui.appendChild(toastEl);
  // v9 radio "now playing": a cassette-label sticker. Tap it = next song; the dial button = next station.
  const npEl = document.createElement('div'); npEl.className = 'cp-np';
  npEl.innerHTML = `<div class="np-reel"><i></i><i></i></div><div class="np-tx"><div class="np-st"><b class="fq"></b><span class="sn"></span></div><div class="np-t"></div><div class="np-a"></div></div><button class="np-dial" aria-label="Next station"><svg viewBox="0 0 24 24" width="22" height="22"><circle cx="12" cy="12" r="8.5" fill="none" stroke="currentColor" stroke-width="2.6"/><path d="M12 12L16.5 7" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"/></svg></button><div class="np-hint">TAP = SKIP</div>`;
  ui.appendChild(npEl);
  let npT = 0;
  function nowPlaying(i) {
    if (!i) return;
    $('.fq', npEl).textContent = i.freq ? String(i.freq) : ''; $('.sn', npEl).textContent = i.station || 'RADIO';
    $('.np-t', npEl).textContent = i.title || ''; $('.np-a', npEl).textContent = i.artist || '';
    npEl.classList.toggle('noradio', !Music.radio);
    npEl.classList.remove('go'); void npEl.offsetWidth; npEl.classList.add('go'); npEl.classList.toggle('ride', G.state === 'ride');
    clearTimeout(npT); npT = setTimeout(() => npEl.classList.remove('go'), 5200);
  }
  npEl.addEventListener('pointerdown', e => e.stopPropagation());
  npEl.addEventListener('click', e => {
    e.stopPropagation(); Sound.start(); if (!Music.radio) return;
    if (e.target.closest('.np-dial')) { const st = Music.cycleStation(1); if (st) nowPlaying({ station: stationName(st), freq: st.freq, title: 'Tuning…', artist: st.tag || '' }); }
    else { Music.next(); nowPlaying({ station: stationName(Music.stationInfo() || {}), freq: (Music.stationInfo() || {}).freq || '', title: 'Skipping…', artist: '' }); }
    Sound.sfx.tick();
  });
  const el = {
    ev: $('.ev', hud), sc: $('.sc', hud), scv: $('.sc .big', hud), banner: $('.cp-banner', hud), combo: $('.cp-combo', hud), comboM: $('.cp-combo .m', hud), comboBar: $('.cp-combo .bar i', hud),
    pops: $('.cp-pops', hud), count: $('.cp-count', hud), warn: $('.cp-warn', hud), smack: $('.cp-smack', hud), speed: $('.cp-speed .v', hud), surf: $('.cp-speed .sf', hud), warp: $('.cp-warp', hud),
    gauge: $('.cp-speed .fill', hud), speedBox: $('.cp-speed', hud), lines: $('.cp-speedlines', hud), charge: $('.cp-charge', hud), chargeI: $('.cp-charge i', hud), chargeB: $('.cp-charge b', hud),
    boostLb: $('.cp-boost .lb', hud), boostFl: $('.cp-boost .fl', hud), boostTier: $('.cp-boost .tier', hud), comboX: $('.cp-combo .x', hud), hype: $('.cp-hype', hud),
    boost: $('.cp-boost', hud), arrow: $('.cp-arrow', hud), prompt: $('.cp-prompt', hud), hint: $('.cp-hint', hud), gear: $('.b-gear', hud), pause: $('.b-pause', hud),
  };
  const hint = el.hint; let hintT = 0;
  // popup pool
  const pops = []; for (let i = 0; i < 4; i++) { const d = document.createElement('div'); d.className = 'cp-pop'; d.innerHTML = '<div class="n"></div><div class="s"></div><div class="mx"></div>'; el.pops.appendChild(d); pops.push({ d, n: $('.n', d), s: $('.s', d), mx: $('.mx', d), t: -9, top: 0 }); }
  let popI = 0;
  const screens = {};
  function screen(id) { if (!screens[id]) { const s = document.createElement('div'); s.className = 'cp-scr'; s.dataset.id = id; ui.appendChild(s); screens[id] = s; } return screens[id]; }
  // v8: screens leave with a quick lift-and-fade while the next one rises in (children staggered), with a soft whoosh
  function retire(o) { if (!o.classList.contains('show')) return; o.classList.remove('show'); o.classList.add('out'); clearTimeout(o._ot); o._ot = setTimeout(() => o.classList.remove('out'), 260); }
  let lastShown = '';
  function closeScreens() { for (const k in screens) retire(screens[k]); lastShown = ''; }
  function show(id, html) {
    const s = screen(id);
    for (const k in screens) if (screens[k] !== s) retire(screens[k]);
    clearTimeout(s._ot); s.classList.remove('out', 'show'); s.innerHTML = html; void s.offsetWidth; s.classList.add('show');
    if (lastShown && lastShown !== id) Sound.sfx.whoosh(true);
    lastShown = id; return s;
  }
  // a sprayed paint splat (seeded blob with drips) for menu collage decoration
  function splat(col, seed, w, style) {
    const r = mulberry32(seed * 977 + 13); let d = ''; const n = 22;
    for (let i = 0; i <= n; i++) { const a = i / n * TAU, rr = 38 + r() * 9 + (r() < 0.18 ? 10 : 0); const x = 50 + Math.cos(a) * rr, y = 50 + Math.sin(a) * rr * 0.8; d += (i ? 'L' : 'M') + x.toFixed(1) + ' ' + y.toFixed(1); }
    let drips = ''; for (let i = 0; i < 4; i++) { const x = 28 + r() * 44, l = 12 + r() * 30; drips += `<path d="M${x.toFixed(1)} 70v${l.toFixed(1)}" stroke="${col}" stroke-width="${(2 + r() * 3).toFixed(1)}" stroke-linecap="round"/>`; }
    let dots = ''; for (let i = 0; i < 9; i++) { const a = r() * TAU, rr = 48 + r() * 12; dots += `<circle cx="${(50 + Math.cos(a) * rr).toFixed(1)}" cy="${(50 + Math.sin(a) * rr * 0.8).toFixed(1)}" r="${(0.8 + r() * 2.2).toFixed(1)}" fill="${col}"/>`; }
    return `<svg class="cp-splat" style="width:${w}px;${style || ''}" viewBox="-10 -10 120 125"><path d="${d}Z" fill="${col}"/>${drips}${dots}</svg>`;
  }
  function topBar(kicker, word, opts) { // the shared SSX-style screen header: back sticker, small caps kicker over a sprayed marker word
    opts = opts || {};
    return `<div class="cp-top" style="--tc:${opts.color || K.red}">${opts.noBack ? '' : `<button class="cp-btn cream round b-back" aria-label="Back">${ICON.back}</button>`}<div class="tt"><span class="L">${kicker}</span><b>${word}</b>${opts.sub ? `<span class="s">${opts.sub}</span>` : ''}</div>${opts.right || ''}</div>`;
  }
  // `first` runs synchronously at the very top of the tap handler (iOS motion permission must be asked there, before anything async)
  function on(root, sel, fn, snd, first) { root.querySelectorAll(sel).forEach(b => b.addEventListener('click', e => { e.stopPropagation(); if (first) { try { first(b, e); } catch (er) { console.warn(er); } } Sound.start(); if (snd !== false) Sound.sfx.click(); fn(b, e); })); }
  // HUD buttons
  const stop = e => e.stopPropagation();
  el.gear.addEventListener('click', e => { stop(e); Sound.start(); Sound.sfx.click(); if (G.state === 'ride') { G.state = 'paused'; paused = true; hideHud(); settingsScreen(() => { paused = false; G.state = 'ride'; closeScreens(); showHud(); }); } });
  el.pause.addEventListener('click', e => { stop(e); Sound.sfx.click(); togglePause(); });
  el.warp.addEventListener('click', e => { stop(e); Sound.sfx.click(); openMap(true); });
  el.boost.addEventListener('pointerdown', e => { stop(e); e.preventDefault(); Sound.start(); IN.boost = true; IN.boostHeld = true; el.boost.classList.add('press'); });
  const bUp = e => { IN.boostHeld = false; el.boost.classList.remove('press'); };
  el.boost.addEventListener('pointerup', bUp); el.boost.addEventListener('pointercancel', bUp); el.boost.addEventListener('pointerleave', bUp);
  function setupMini() { } // v5: no HUD minimap (the round map lives on the gondola screen)
  function toast(msg) { toastEl.classList.toggle('top', G.state !== 'ride'); toastEl.textContent = msg; toastEl.classList.remove('go'); void toastEl.offsetWidth; toastEl.classList.add('go'); }
  function flash() { flashEl.classList.remove('go'); void flashEl.offsetWidth; flashEl.classList.add('go'); }
  // ---- popups
  // v5 polish: ONE big centre callout at a time. Popups queue (game time), the countdown/TRY text pre-empts them,
  // and everything is cleared when an event starts/ends or the player warps.
  const popQ = []; let popCur = null, popUntil = -9, countUntil = -9;
  function hidePop(p) { if (!p) return; p.d.classList.remove('go'); p.d.style.opacity = '0'; }
  function showPop(a) {
    const p = pops[popI]; popI = (popI + 1) % pops.length;
    hidePop(popCur);
    p.n.textContent = a.name; p.s.textContent = a.sub; p.s.style.display = a.sub ? '' : 'none'; p.n.style.display = a.name ? '' : 'none';
    const mx = a.name && !a.wipe && P.combo.mult > 1 ? 'x' + P.combo.mult : ''; p.mx.textContent = mx; p.mx.style.display = mx ? '' : 'none';
    p.d.className = 'cp-pop q' + a.q + (a.wipe ? ' wipe' : '') + (a.mega ? ' mega' : '') + (!a.name ? ' small' : '');
    { const L = a.name.length, vw = Math.min(window.innerWidth, 480) * 0.94; // v8: long SSX-style names (Switch Hip Transfer 540...) always fit one line
      p.n.style.fontSize = Math.max(14, Math.min(a.mega ? 32 : 24, Math.floor(vw / (L * 0.8)))) + 'px'; }
    p.d.style.opacity = ''; p.d.style.top = '0px'; p.top = 0; p.t = G.time;
    void p.d.offsetWidth; p.d.classList.add('go');
    popCur = p; popUntil = G.time + (a.mega ? 1.9 : a.big ? 1.5 : 1.15);
  }
  function pumpPops() {
    if (G.time < countUntil) return;
    if (popCur && G.time >= popUntil + 0.5) { hidePop(popCur); popCur = null; }
    if (!popQ.length) return;
    // a newer callout may cut the current one short (but each stays up at least ~0.45 s)
    if (popCur && G.time < popUntil && G.time - popCur.t < (popQ.length > 1 ? 0.45 : 0.8)) return;
    showPop(popQ.shift());
  }
  // v11: only things you did (landed tricks, bails) or need to know get a callout. The running commentary is gone
  const CHATTER = /^(GOOD|PERFECT!|SLOPPY|SEND IT!|PERFECT POP!|BIG AIR|CLOSE CALL|RING|BOOST PAD|GATE \d|HYPE)/;
  function trick(name, sub, q, level, wipe, mega, big) {
    if (!SET.hud || (!name && CHATTER.test(sub || '')) || name === 'COMBO LOST') return;
    name = Slop.garble(name);
    const a = { name: name || '', sub: sub || '', q: q || 0, wipe, mega, big: big || level >= 2 || wipe };
    // keep the queue short: drop small callouts first
    while (popQ.length >= 3) { const i = popQ.findIndex(o => !o.big && !o.mega); popQ.splice(i >= 0 ? i : 0, 1); }
    popQ.push(a); pumpPops();
  }
  function bank(total, mult) { if (mult > 1) trick('COMBO x' + mult, '+' + total.toLocaleString(), 0, 0); }
  function count(txt) {
    hidePop(popCur); popCur = null; countUntil = G.time + 0.85;
    el.count.textContent = txt; el.count.classList.remove('go'); void el.count.offsetWidth; el.count.classList.add('go');
  }
  function clearCallouts() {
    popQ.length = 0; for (const p of pops) hidePop(p); popCur = null; countUntil = -9;
    el.count.classList.remove('go'); el.count.textContent = '';
  }
  function banner(name, kicker) { $('.r', el.banner).textContent = name; $('.k', el.banner).textContent = kicker || ''; el.banner.classList.remove('go'); void el.banner.offsetWidth; el.banner.classList.add('go'); Sound.sfx.banner(); }
  let warnTxt = '';
  function warn(t) { if (t === warnTxt) return; warnTxt = t; el.warn.textContent = t; el.warn.classList.toggle('show', !!t); }
  let smackSide = 0;
  function smackHint(s) { if (s === smackSide) return; smackSide = s; el.smack.className = 'cp-smack' + (s > 0 ? ' r' : s < 0 ? ' l' : ''); el.smack.textContent = s > 0 ? 'FLICK ➜ SMACK!' : s < 0 ? 'SMACK! ⬅ FLICK' : ''; }
  // ---- event HUD
  let lastEvHtml = '';
  function eventHud(html) { if (html === lastEvHtml) return; lastEvHtml = html; el.ev.style.display = html ? '' : 'none'; if (html) el.ev.innerHTML = html; }
  function showHud() { document.body.classList.toggle('cp-bare', !SET.hud); hud.classList.add('show'); touch.classList.add('on'); el.warp.style.display = G.mode === 'free' && !Events.cur ? '' : 'none'; }
  function hideHud() { document.body.classList.remove('cp-bare'); hud.classList.remove('show'); touch.classList.remove('on'); el.prompt.classList.remove('show'); warn(''); smackHint(0); IN.down = false; IN.pid = null; duoEnd(); }
  // ---- prompt for event starts in free roam
  let promptEv = null;
  function eventPrompt(ev) {
    if (ev === promptEv) return; promptEv = ev;
    if (!ev) { el.prompt.classList.remove('show'); return; }
    const info = TYPE_INFO[ev.type], lock = Tour.locked(ev), med = save.medals[ev.id] | 0;
    el.prompt.innerHTML = `<div class="cp-panel tilt" style="padding:10px 12px"><div style="display:flex;align-items:center;gap:10px">
      <div style="flex:1;min-width:0"><span class="cp-tag" style="background:${info.color}">${info.label}</span><div class="cp-h" style="font-size:22px;margin:4px 0 2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${esc(ev.name || ev.id)}</div>
      <div class="cp-sub" style="font-size:12px">${lock ? 'Locked: earn a medal in the previous Tour event first.' : esc(info.desc)}</div></div>
      <div>${med ? medalSVG(med, 34) : ''}</div>
      <button class="cp-btn ${lock ? 'cream' : 'green'} small b-go" ${lock ? 'disabled' : ''}>${lock ? ICON.lock : 'GO!'}</button></div></div>`;
    el.prompt.classList.add('show');
    on(el.prompt, '.b-go', () => { if (!Tour.locked(ev)) { el.prompt.classList.remove('show'); promptEv = null; Events.start(ev); } });
  }
  function helpHtml() {
    const tilt = Tilt.active, k = RP.kind;
    const air = k === 'sled' ? 'drag ⟷ = spin · hold still = No Hands / Superman' : k === 'ski' ? 'drag = spin &amp; flip · hold still = Safety, Mute, Japan…' : 'drag = spin &amp; flip · hold still = grab';
    const ride = k === 'sled' ? 'the sled rockets in a straight line but turns wide: plan your lines' : k === 'ski' ? 'skis grip and swap edges fast: carve hard, fly on groomers &amp; ice' : '';
    return `<div class="cp-h" style="font-size:22px">HOW TO RIDE ${tilt ? '· TILT' : ''}</div><div class="g">
      ${tilt ? '<b>TILT ⟷</b><span>tip the phone to carve left &amp; right</span>' : '<b>DRAG ⟷</b><span>carve left and right</span>'}
      <b>HOLD</b><span>crouch: tuck for speed on straights · steer hard while holding to powerslide</span>
      <b>PRESS</b><span>while holding, drag ↓ or ↑ to ride the tail or nose: keeps your combo alive · jump out of it to pre-wind a flip</span>
      <b>RELEASE</b><span>jump! longer crouch = higher · on a kicker lip = PERFECT POP</span>
      <b>BUMPS</b><span>they throw you at speed · crouch to soak them up</span>
      <b>IN AIR</b><span>${air}${tilt && k !== 'sled' ? ' · drag sideways while crouching to pre-wind a spin' : ''}</span>
      <b>2 FINGERS</b><span>in the air, swipe both at once: ↑↑ ↑↓ ←↑ ↓→ … 16 tricks, swipe again to chain</span>
      <b>LAND</b><span>finish your spin for a PERFECT: speed + boost (switch landings are fine)</span>
      <b>KICKERS</b><span>hit them straight and fast; the big ones send you</span>
      <b>RAILS</b><span>drop onto rails &amp; boxes to grind · drag sideways to switch slide · release to hop off</span>
      <b>WALLS</b><span>hit a wall or steep bank at an angle to wall-ride it</span>
      <b>BOOST</b><span>fills from tricks, grinds, rings &amp; skimming past riders · tap or hold to burn it</span>
      <b>MONSTER</b><span>meter at yellow? tap BOOST in the air for a huge trick</span>
      <b>HYPE</b><span>fill the meter: free boost &amp; x1.25 points until you wipe</span>
      ${ride ? '<b>' + (k === 'sled' ? 'SLED' : 'SKIS') + '</b><span>' + ride + '</span>' : ''}</div>
      <div class="cp-sub" style="text-align:center;margin-top:8px;font-size:12px">⚙ settings: tilt steering, night mode, sound</div>`;
  }
  function showHint() {
    const t = Tilt.active, row = (a, b) => `<b>${a}</b><span>${b}</span>`; // v11: just the basics here; the full list is in Settings
    hint.innerHTML = '<div class="g">' + row(t ? 'TILT' : 'DRAG', 'carve') + row('HOLD, LET GO', 'jump') + row('IN THE AIR', 'drag to spin, or swipe two fingers') + '</div><div class="cp-sub M" style="text-align:center;margin-top:4px;font-size:13px">tap anywhere to ride</div>';
    hint.classList.add('show'); hintT = G.sim;
  }
  function hideHint() { hint.classList.remove('show'); if (!save.seenHelp) { save.seenHelp = true; persist(); } }
  // ---- HUD update (throttled)
  const hudCh = { on: false, lab: '', lines: -1 };
  let hudT = 0, lastSpeed = -1, lastScore = -1, lastSurf = -1, lastBoost = -1, boostCls = '';
  function updateHud(dt) {
    hudT += dt; pumpPops();
    const lb = false; // v11: no letterbox bars if (lb !== letter._on) { letter._on = lb; letter.classList.toggle('on', lb); }
    if (hint.classList.contains('show') && G.sim - hintT > 7) hideHint();
    // jump charge: the crouch meter fills while you hold (on the ground); reads TUCK / HARD CARVE as you ride
    { const on = ctl.hold && P.grounded && !P.grind && P.state === 'ride' && G.state === 'ride';
      const f = on ? clamp(P.charge, 0, 1) : 0;
      if (on !== hudCh.on) { hudCh.on = on; el.charge.classList.toggle('show', on); }
      if (on) { el.chargeI.style.transform = 'scaleX(' + f.toFixed(2) + ')'; const lab = P.press ? (P.press > 0 ? 'TAIL' : 'NOSE') : P.hard ? 'HARD CARVE' : f >= 1 ? 'FULL CHARGE!' : P.tuck ? 'TUCK · CHARGE' : 'CHARGE'; if (lab !== hudCh.lab) { hudCh.lab = lab; el.chargeB.textContent = lab; el.charge.classList.toggle('full', f >= 1); } } }
    if (hudT < 1 / 15) return; hudT = 0;
    const spv = P.vel.length(), sp = Math.round(spv * 3.6); if (sp !== lastSpeed) { lastSpeed = sp; el.speed.textContent = sp; el.gauge.style.strokeDashoffset = (100 - clamp(sp / 205, 0, 1) * 100).toFixed(1); el.speedBox.classList.toggle('hot', sp >= 120); }
    { const k = clamp((sp - 95) / 60, 0, 1) * (P.grounded ? 1 : 0.6) + (P.boostT > 0 ? 0.45 : 0); const kk = Math.round(clamp(k, 0, 1) * 20) / 20; if (kk !== hudCh.lines) { hudCh.lines = kk; el.lines.style.opacity = kk; } }
    if (P.surface !== lastSurf) { lastSurf = P.surface; el.surf.textContent = SURF_NAME[P.surface].toUpperCase(); }
    const sc = Math.round(P.score); if (sc !== lastScore) { lastScore = sc; el.scv.textContent = sc.toLocaleString(); }
    el.sc.style.display = Events.cur || sc <= 0 ? 'none' : '';
    // boost: 3 tiers like SSX (green -> yellow = MONSTER tricks -> magenta HYPE = free boost)
    const hype = P.hypeT > 0, bf = Math.round((hype ? P.hypeT / TUNE.hypeT : P.boost) * 100) / 100;
    if (bf !== lastBoost) { lastBoost = bf; el.boostFl.style.strokeDasharray = (bf * 100).toFixed(1) + ' 100'; }
    const inAir = !P.grounded && !P.hop && !P.grind && !P.wall && P.state === 'ride', monOk = hype || P.boost >= TUNE.yellow;
    const tier = hype ? 'hype' : P.boost >= TUNE.yellow ? 'yel' : 'grn';
    const cls = tier + (P.boostT > 0 ? ' on' : '') + (inAir && monOk && !P.monster ? ' mon' : '') + (!hype && !inAir && P.boost < TUNE.boostMin ? ' empty' : '');
    if (cls !== boostCls) { boostCls = cls; el.boost.className = 'cp-boost ' + cls; el.boostLb.textContent = inAir ? (monOk ? 'MONSTER!' : 'BOOST') : hype ? 'HYPE!' : 'BOOST'; el.boostTier.textContent = hype ? 'HYPE' : tier === 'yel' ? 'MONSTER' : ''; hud.classList.toggle('hype', hype); }
    const c = P.combo;
    if (c.n > 0 && c.t > 0) { el.combo.classList.add('show'); el.comboM.textContent = c.pts.toLocaleString(); const xt = c.mult > 1 ? 'x' + c.mult : ''; if (el.comboX.textContent !== xt) { el.comboX.textContent = xt; el.comboX.classList.remove('bump'); void el.comboX.offsetWidth; el.comboX.classList.add('bump'); } el.comboBar.style.transform = 'scaleX(' + clamp(c.t / TUNE.comboT, 0, 1) + ')'; }
    else el.combo.classList.remove('show');
    const ev = Events.cur;
    if (ev && Events.phase !== 'none') {
      const el2 = Events.phase === 'run' ? G.sim - Events.t0 : 0;
      let h = '';
      if (ev.type === 'race') h = `<div class="pos"><b>${Events.rank}</b><i>${ordinal(Events.rank).replace(/^\d+/, '').toUpperCase()}</i><span>/${Events.rivals.length + 1}</span></div><div class="tm">${fmtTime(el2)}</div>`;
      else if (ev.type === 'slalom') h = `<div class="sm">GATES ${Events.passed}/${Events.gates ? Events.gates.length : 0}${Events.penalty ? ' · +' + Events.penalty + 's' : ''}</div><div class="big L">${fmtTime(el2 + Events.penalty)}</div>`;
      else if (ev.type === 'trick') { const left = Math.max(0, Math.ceil((ev.timeLimit || 60) - el2)), goal = ev.targetScore || 6000; h = `<div class="big L">${Math.round(P.score).toLocaleString()}</div><div class="gl"><i style="width:${Math.round(clamp(P.score / goal, 0, 1) * 100)}%"></i></div><div class="sm">GOAL ${goal.toLocaleString()} · <b class="${left <= 10 ? 'hurry' : ''}">${left}s</b></div>`; }
      else if (ev.type === 'bigair') h = `<div class="sm">TRY ${Math.min(3, 4 - Events.attempts)}/3 · BEST</div><div class="big L">${Events.best.toLocaleString()}</div><div class="sm">GOAL ${(ev.targetScore || 2500).toLocaleString()}</div>`;
      eventHud(`<div class="sm" style="margin-bottom:2px;max-width:50vw;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${esc(ev.name || '')}</div>` + h);
      // direction arrow toward the course ahead
      let show = false;
      if (Events.phase === 'run' && Events.route) {
        const r = Events.route; routeAt(r, Math.min(r.length, Events.playerS + 60), _ct);
        const rel = wrapPi(Math.atan2(_ct.x - P.pos.x, _ct.z - P.pos.z) - cam.yaw);
        if (Math.abs(rel) > 0.4 || r._d > r.width * 0.6) { show = true; el.arrow.style.transform = 'rotate(' + (-rel).toFixed(2) + 'rad)'; }
      }
      el.arrow.classList.toggle('show', show);
    } else { eventHud(''); el.arrow.classList.remove('show'); }
    const nearBase = G.mode === 'free' && !Events.cur && (P.pos.y < W.baseY + 45 || W.radius(P.pos.x, P.pos.z) > W.baseR * 0.9 || (P.vel.length() < 9 && G.sim - (P.slowSince || 0) > 6));
    if (nearBase !== el.warp._p) { el.warp._p = nearBase; el.warp.classList.toggle('pulse', nearBase); }
  }
  // ---- SCREENS
  function titleScreen() {
    G.state = 'title'; hideHud(); cam.mode = 'fly';
    const word = (w, cols) => w.split('').map((ch, i) => `<span style="color:${cols[i % cols.length]}">${ch}</span>`).join('');
    const s = show('title', `<div style="width:100%;display:flex;justify-content:flex-end"><button class="cp-btn cream round cp-gear b-set" aria-label="Settings">${ICON.gear}</button></div>
      <div class="cp-logo">${splat(K.cyan, 3, 300, 'left:50%;top:-6px;margin-left:-150px;opacity:.85')}${splat(K.pink, 8, 150, 'right:-8%;top:48%;opacity:.9')}<svg class="cp-doodle" style="left:-6%;top:-10px" width="58" height="58" viewBox="0 0 60 60"><path d="M30 4l6 17 18 1-14 11 5 18-15-10-15 10 5-18L6 22l18-1z" fill="${K.yel}" stroke="${K.ink}" stroke-width="3.5" stroke-linejoin="round"/></svg>
      <svg class="cp-doodle" style="left:1%;bottom:-4px" width="44" height="52" viewBox="0 0 44 52"><path d="M26 2L6 30h13l-5 20 24-30H24z" fill="${K.yel}" stroke="${K.ink}" stroke-width="3.5" stroke-linejoin="round"/></svg><div class="pre">ONE MOUNTAIN · EVERY SIDE</div>
      <div class="w" style="font-size:min(30vw,140px)">${word('PEAK', ['#fff', K.yel, '#fff', K.yel])}</div>
      <div class="ribbon">TOUR</div><br><div class="tagline">boards · skis · sleds · send it</div>
      ${doodles([['skull', 'right:-4%;top:-26px', 54, 12], ['crown', 'left:22%;top:-40px', 50, -14], ['flame', 'right:4%;bottom:34px', 34, 18], ['eye', 'left:-2%;top:46%', 48, -10], ['bolt', 'right:-2%;top:40%', 30, 14]])}</div>
      <div class="cp-spacer"></div>
      <div class="tl-crew"></div>
      <div class="cp-col" style="max-width:340px"><button class="cp-btn green b-play" style="font-size:38px;min-height:78px">PLAY!</button>
      <div class="cp-sub M cp-blink" style="text-align:center;font-size:15px;color:#fff;text-shadow:0 2px 0 ${K.ink}">sound on · tilt to carve · tap to jump</div></div>`);
    s.classList.add('menu');
    // the crew: a fanned row of rider stickers (filled in as the headshots render)
    const crew = $('.tl-crew', s), pick = PLAYER_IDX.slice(0, 6);
    const fill = () => { if (!s.classList.contains('show')) return; const urls = pick.map(ci => Portraits.get(ci)).filter(Boolean); if (urls.length < Math.min(4, pick.length) && Portraits.queue.length) return;
      crew.innerHTML = urls.slice(0, 6).map((u, k) => `<img alt="" src="${u}" style="--r:${(k - (urls.length - 1) / 2) * 7}deg;--d:${k * 70}ms">`).join(''); crew.classList.add('go'); };
    Portraits.request(pick); Portraits.wait('screen', fill); fill();
    on(s, '.b-play', () => { if (save.picked) modesScreen(); else riderScreen(); }, true, () => { Settings.resumeTilt(); Music.play('menu'); });
    on(s, '.b-set', () => settingsScreen(() => titleScreen()), true, () => Settings.resumeTilt());
  }
  function statPips(v) { let h = ''; for (let i = 1; i <= 5; i++) h += `<div class="cp-pip ${i <= v ? 'on' : ''}"></div>`; return h; }
  // v8 roster: SSX-style rider select for any number of riders (turntable stage, sticker strip, stats, preferred ride)
  const RIDE_LABEL = { board: 'BOARD', ski: 'SKIS', sled: 'SLED' };
  const _pc = new THREE.Color(), _hsl = {};
  function riderCol(ch) { // the rider's signature colour, picked so white type and the stat bars still read on it
    const c = (ch && ch.colors) || {}; const cand = [c.jacket, c.accent, c.pants, ch && ch.color];
    for (const h of cand) { if (typeof h !== 'string') continue; try { _pc.set(h); _pc.getHSL(_hsl); } catch (e) { continue; } if (_hsl.l > 0.18 && _hsl.l < 0.66 && _hsl.s > 0.3) return h; }
    return K.red;
  }
  function riderScreen(back) {
    G.state = 'select'; hideHud();
    const list = PLAYER_IDX.slice(); let i = Math.max(0, list.indexOf(G.charIdx));
    const pad2 = n => (n < 10 ? '0' : '') + n;
    Portraits.request([list[i]].concat(list));
    const strip = list.map((ci, k) => { const ch = CHARS[ci] || {}, col = riderCol(ch);
      return `<button class="rs-tile" data-k="${k}" style="--c:${esc(col)}" aria-label="${esc(ch.name || 'Rider')}"><span class="ph"><b class="M">${esc((ch.name || '?')[0])}</b></span><span class="no L">${pad2(k + 1)}</span></button>`; }).join('');
    const s = show('rider', `<div class="rs-top"><button class="cp-btn cream round b-back" aria-label="Back">${ICON.back}</button><div class="rs-title"><span class="L">PICK YOUR</span><b class="M">rider</b></div><div class="rs-count L"><span class="c">01</span><small>/${pad2(list.length)}</small></div></div>
      <div class="rs-stage"><div class="rs-big L"></div><button class="rs-arr l b-prev" aria-label="Previous rider">${ICON.back}</button><button class="rs-arr r b-next" aria-label="Next rider">${ICON.next}</button><div class="rs-hint M">swipe ⟷</div></div>
      <div class="rs-card"><div class="rs-name"><span class="nm L"></span></div>
        <div class="rs-tags"></div><div class="rs-blurb"></div><div class="rs-stats"></div></div>
      <div class="rs-strip">${strip}</div>
      <button class="cp-btn green rs-go b-ok"><span class="lab">RIDE</span></button>`);
    s.classList.add('rs');
    const tiles = [...s.querySelectorAll('.rs-tile')], stripEl = $('.rs-strip', s);
    const setPh = (ci, url) => { const k = list.indexOf(ci); if (k < 0 || !url) return; const ph = tiles[k] && $('.ph', tiles[k]); if (ph && !ph.querySelector('img')) { ph.innerHTML = `<img alt="" src="${url}">`; } };
    list.forEach(ci => setPh(ci, Portraits.get(ci)));
    Portraits.wait('screen', setPh);
    const refresh = (dir) => {
      const ci = list[i]; const ch = CHARS[ci] || {}; const prevCi = G.charIdx; G.charIdx = ci;
      s.style.setProperty('--rc', riderCol(ch));
      $('.rs-count .c', s).textContent = pad2(i + 1); $('.rs-big', s).textContent = pad2(i + 1);
      const nm = $('.nm', s); nm.textContent = (ch.name || 'Rider ' + (i + 1)).toUpperCase(); nm.parentNode.classList.remove('go'); void nm.offsetWidth; nm.parentNode.classList.add('go');
      nm.style.fontSize = nm.textContent.length > 14 ? '30px' : '';
      const pf = RIDES.includes(ch.pref) ? ch.pref : null, extra = ch.concept || ch.species || ch.archetype || ch.tag || ch.style || ch.hometown || ch.from || ch.discipline || '';
      $('.rs-tags', s).innerHTML = (pf ? `<span class="rs-tag pf">${ICON[pf].replace(/width="64" height="64"/, 'width="22" height="22"')}<span>${RIDE_LABEL[pf]}</span></span>` : '') + (extra ? `<span class="rs-tag x">${esc(extra)}</span>` : '') + (ci === save.rider && save.picked ? '<span class="rs-tag me">YOUR RIDER</span>' : '');
      $('.rs-blurb', s).textContent = ch.blurb || '';
      $('.rs-stats', s).innerHTML = ['speed', 'tricks', 'air'].map(k => { const v = stat(ci, k); let seg = ''; for (let q = 1; q <= 5; q++) seg += `<i class="${q <= v ? 'on' : ''}" style="transition-delay:${q * 40}ms"></i>`; return `<div class="rs-st"><b class="M">${k}</b><span class="bar">${seg}</span><em class="L">${v}</em></div>`; }).join('');
      tiles.forEach((t, k) => t.classList.toggle('sel', k === i));
      const t = tiles[i]; if (t) { const want = t.offsetLeft - (stripEl.clientWidth - t.offsetWidth) / 2; try { stripEl.scrollTo({ left: want, behavior: dir ? 'smooth' : 'auto' }); } catch (e) { stripEl.scrollLeft = want; } }
      $('.b-ok .lab', s).textContent = 'RIDE AS ' + (ch.name || 'RIDER').split(' ')[0].toUpperCase();
      G.previewRide = save.picked ? G.ride : pf || G.ride; // the roster shows each rider on their favourite ride until you've chosen
      if (prevCi !== ci || !playerRider || !playerRider.root.visible) setPreview(dir || 0); else setPreview(0);
    };
    const go = d => { i = (i + d + list.length) % list.length; Sound.sfx.tick(); refresh(d); };
    on(s, '.b-prev', () => go(-1), false);
    on(s, '.b-next', () => go(1), false);
    on(s, '.rs-tile', b => { const k = +b.dataset.k; if (k === i) return; const d = k > i ? 1 : -1; i = k; Sound.sfx.tick(); refresh(d); }, false);
    on(s, '.b-back', () => (typeof back === 'function' ? back : save.picked ? modesScreen : titleScreen)());
    on(s, '.b-ok', () => { save.rider = G.charIdx; const pf = (CHARS[G.charIdx] || {}).pref; if (!save.picked && RIDES.includes(pf)) G.ride = pf; persist(); Sound.sfx.spray(); rideScreen(); });
    // stage: swipe to change rider, slow drag to spin the turntable
    const stage = $('.rs-stage', s); let sx = 0, lx = 0, st = 0, pid = null;
    stage.addEventListener('pointerdown', e => { if (e.target.closest('button')) return; pid = e.pointerId; sx = lx = e.clientX; st = performance.now(); try { stage.setPointerCapture(pid); } catch (er) { } Sound.start(); });
    stage.addEventListener('pointermove', e => { if (e.pointerId !== pid) return; Turntable.drag(e.clientX - lx); lx = e.clientX; });
    const up = e => { if (e.pointerId !== pid) return; pid = null; const dx = e.clientX - sx, dt = performance.now() - st; if (Math.abs(dx) > 55 && dt < 420) go(dx < 0 ? 1 : -1); };
    stage.addEventListener('pointerup', up); stage.addEventListener('pointercancel', () => { pid = null; });
    refresh(0);
  }
  function rideScreen() {
    G.state = 'select'; hideHud(); G.previewRide = null;
    const s = show('ride', `${topBar('PICK YOUR', 'ride', { color: K.cyan, noBack: true })}
      <div class="cp-spacer"></div>
      <div class="cp-panel tilt"><div class="cp-stripe"></div>
        <div class="cp-row" style="margin-bottom:14px;gap:8px">
          <div class="cp-card c-board" data-k="board">${ICON.board}<div class="t">BOARD</div><div class="d">All-rounder. Floats on powder, fast spins, big grabs.</div></div>
          <div class="cp-card c-ski" data-k="ski">${ICON.ski}<div class="t">SKIS</div><div class="d">Grippy, quick carves. Flies on groomers &amp; ice.</div></div>
          <div class="cp-card c-sled" data-k="sled">${ICON.sled}<div class="t">SLED</div><div class="d">Rocket in a straight line. Wide turns, small air.</div></div>
        </div>
        <div class="cp-row"><button class="cp-btn cream small b-back" style="flex:.4">${ICON.back}</button><button class="cp-btn green b-ok">LET'S RIDE</button></div></div>`);
    s.classList.add('menu');
    const refresh = (k) => { s.querySelectorAll('.cp-card').forEach(c => c.classList.toggle('sel', c.dataset.k === G.ride)); setPreview(k); };
    on(s, '.cp-card', b => { if (G.ride === b.dataset.k) return; G.ride = b.dataset.k; refresh(1); }, false, () => Sound.sfx.tick());
    on(s, '.b-back', () => riderScreen());
    on(s, '.b-ok', () => { save.ride = G.ride; save.picked = true; persist(); modesScreen(); });
    refresh();
  }
  function modesScreen() {
    G.state = 'menu'; hideHud(); Events.abort(true); Ambient.hide(); cam.mode = 'fly'; if (playerRider) playerRider.root.visible = false;
    Music.play('menu');
    const ch = CHARS[G.charIdx] || {}, col = riderCol(ch), ph = Portraits.get(G.charIdx);
    const pkEv = W.events.find(e => e.id === 'peak2base'); const pb = save.best.peak2base;
    const nEv = W.events.length, nMed = Tour.medals();
    const s = show('modes', `<div class="md-head"><div class="cp-logo md-logo">${splat(K.red, 21, 190, 'left:50%;top:-22px;margin-left:-95px;opacity:.9')}<div class="w" style="font-size:min(15vw,64px)">${'PEAK'.split('').map((c, i) => `<span style="color:${['#fff', K.yel][i % 2]}">${c}</span>`).join('')}</div><div class="ribbon" style="font-size:22px;padding:4px 18px 0;letter-spacing:5px;margin-top:2px">TOUR</div>${doodles([['monster', 'left:-30px;top:4px', 44, -12], ['star', 'right:-26px;top:-10px', 34, 14]])}</div>
        <button class="cp-btn cream round cp-gear b-set" aria-label="Settings">${ICON.gear}</button></div>
      <div class="cp-spacer"></div>
      <button class="md-rider b-rider" style="--rc:${col}"><span class="ph">${ph ? `<img alt="" src="${ph}">` : `<b class="M">${esc((ch.name || '?')[0])}</b>`}</span>
        <span class="tx"><span class="k M">your rider</span><span class="n L">${esc((ch.name || 'Rider').toUpperCase())}</span><span class="r">${ICON[G.ride] ? ICON[G.ride].replace(/width="64" height="64"/, 'width="20" height="20"') : ''}${RIDE_LABEL[G.ride] || ''}</span></span><span class="ch M">change ›</span></button>
      <div class="md-list" style="position:relative">${doodles([['bolt', 'right:-6px;top:-30px', 26, 12], ['spiral', 'left:-10px;bottom:-30px', 34, 0, '#fff']])}
        <button class="md-btn b-free" style="--c:${K.green}"><span class="ix L">01</span><span class="tx"><b class="L">FREE RIDE</b><small>drop in anywhere on the mountain</small></span></button>
        <button class="md-btn b-tour" style="--c:${K.red}"><span class="ix L">02</span><span class="tx"><b class="L">THE TOUR</b><small>${nMed}/${nEv} medals · ${esc(Tour.rank())}</small><i class="pg"><i style="width:${nEv ? Math.round(nMed / nEv * 100) : 0}%"></i></i></span></button>
        <button class="md-btn b-peak" style="--c:${K.yel};--t:${K.ink}"><span class="ix L">03</span><span class="tx"><b class="L">PEAK TO BASE</b><small>${pb ? 'best ' + fmtTime(pb) : 'one giant race, summit to the valley'}</small></span></button>
      </div>`);
    s.classList.add('menu');
    if (!ph) { Portraits.request([G.charIdx]); Portraits.wait('screen', (ci, url) => { if (ci === G.charIdx && url && s.classList.contains('show')) { const p = $('.md-rider .ph', s); if (p) p.innerHTML = `<img alt="" src="${url}">`; } }); }
    on(s, '.b-free', () => { G.mode = 'free'; openMap(false); });
    on(s, '.b-tour', () => tourScreen());
    on(s, '.b-peak', () => { G.mode = 'quick'; Game.startPeak(); });
    on(s, '.b-rider', () => riderScreen(() => modesScreen()));
    on(s, '.b-set', () => settingsScreen(() => modesScreen()));
  }
  function tourScreen() {
    G.state = 'menu'; hideHud();
    const evs = W.events;
    const s = show('tour', `${topBar('THE', 'tour', { sub: Tour.medals() + '/' + evs.length + ' medals · rank: ' + esc(Tour.rank()) })}
      <div class="cp-list">${evs.length ? evs.map((ev, i) => {
        const info = TYPE_INFO[ev.type], lock = Tour.locked(ev), m = save.medals[ev.id] | 0, d = W.districts.find(x => x.id === ev.district);
        const best = save.best[ev.id]; const bt = best == null ? '' : (ev.type === 'race' || ev.type === 'slalom') ? 'best ' + fmtTime(best) : 'best ' + Math.round(best).toLocaleString();
        return `<div class="cp-ev ${lock ? 'locked' : ''}" data-i="${i}"><div class="num">${i + 1}</div><div class="info"><span class="cp-tag" style="background:${info.color}">${info.label}</span>
          <div class="nm">${esc(ev.name || ev.id)}</div><div class="ds">${esc(d ? d.name : ev.district || '')}${bt ? ' · ' + bt : ''}</div></div><div>${lock ? ICON.lock : medalSVG(m, 34)}</div></div>`;
      }).join('') : '<div class="cp-panel">No events on this mountain yet.</div>'}</div>`);
    s.classList.add('menu');
    on(s, '.b-back', () => modesScreen());
    on(s, '.cp-ev', b => { const ev = evs[+b.dataset.i]; if (Tour.locked(ev)) { Sound.sfx.back(); b.animate([{ transform: 'translateX(-6px)' }, { transform: 'translateX(6px)' }, { transform: 'none' }], { duration: 200 }); return; } G.mode = 'tour'; Game.prepareRide(); Events.start(ev); });
  }
  let mapFromRide = false;
  function openMap(fromRide) {
    mapFromRide = fromRide; G.state = 'map'; hideHud();
    let sel = 0;
    if (fromRide) { let bd = 1e18; W.spawns.forEach((sp, i) => { const d = (sp.x - P.pos.x) ** 2 + (sp.z - P.pos.z) ** 2; if (d < bd) { bd = d; sel = i; } }); }
    const s = show('map', `${topBar('GONDOLA', 'drop in', { color: K.green, sub: 'secrets found: ' + Secrets.n + ' of ' + Secrets.list.length })}
      <div class="cp-spacer"></div><div class="cp-mapwrap"><canvas></canvas></div><div class="cp-spacer"></div>
      <div class="cp-panel tilt" style="padding:12px 12px 10px"><div style="display:flex;align-items:center;gap:10px"><div style="flex:1;min-width:0"><div class="M sn" style="font-size:20px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis"></div><div class="cp-sub sd" style="font-size:12px"></div></div>
      <button class="cp-btn green b-drop">DROP IN</button></div></div>`);
    const wrap = $('.cp-mapwrap', s), cv = $('canvas', wrap);
    // the cone is round: a square canvas, shown as a circle
    const availH = window.innerHeight - 270, availW = Math.min(window.innerWidth - 44, 520);
    const w = Math.round(Math.max(200, Math.min(availH, availW))), h = w;
    wrap.style.width = w + 'px'; wrap.style.height = h + 'px';
    const dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = w * dpr; cv.height = h * dpr;
    const x = cv.getContext('2d'); x.scale(dpr, dpr); try { W.minimap(x, w, h); } catch (e) { }
    if (typeof MAPX.minimap !== 'function') { // label districts ourselves
      x.textAlign = 'center'; x.font = "12px 'Permanent Marker','Lilita One',sans-serif"; x.lineWidth = 3.5; x.strokeStyle = '#fff'; x.fillStyle = K.ink;
      for (const d of W.districts) { const p = W.toMinimap(d.x, d.z, w, h); x.strokeText((d.name || d.id).toUpperCase(), p[0], p[1] + 16); x.fillText((d.name || d.id).toUpperCase(), p[0], p[1] + 16); }
    }
    const addPin = (wx, wz, cls, html) => { const p = W.toMinimap(wx, wz, w, h); const pin = document.createElement('div'); pin.className = 'cp-pin ' + cls; pin.style.left = p[0] + 'px'; pin.style.top = p[1] + 'px'; pin.innerHTML = html; wrap.appendChild(pin); return pin; };
    for (const ev of W.events) addPin(ev.start.x, ev.start.z, 'ev', '<div class="dot" style="background:' + TYPE_INFO[ev.type].color + '"></div>');
    const pins = W.spawns.map((sp, i) => { const pin = addPin(sp.x, sp.z, '', '<div class="dot"></div>'); pin.addEventListener('click', e => { e.stopPropagation(); Sound.sfx.click(); sel = i; refresh(); }); return pin; });
    if (fromRide) { const me = addPin(P.pos.x, P.pos.z, 'me', '<div class="dot"></div>'); me.style.transform = 'translate(-50%,-50%)'; }
    s.classList.add('menu');
    const refresh = () => {
      pins.forEach((p, i) => p.classList.toggle('sel', i === sel)); const sp = W.spawns[sel]; const d = W.districtAt(sp.x, sp.z);
      const nEv = d ? W.events.filter(e => e.district === d.id).length : 0;
      $('.sn', s).textContent = sp.name || sp.id; $('.sd', s).textContent = (d ? d.name : '') + (nEv ? ' · ' + nEv + ' event' + (nEv > 1 ? 's' : '') + ' nearby' : '');
    };
    refresh();
    on(s, '.b-back', () => { if (fromRide) { G.state = 'ride'; closeScreens(); showHud(); } else modesScreen(); });
    on(s, '.b-drop', () => { Game.freeRide(W.spawns[sel]); });
  }
  let paused = false;
  function pauseMenu() {
    G.state = 'paused'; paused = true; hideHud();
    const s = show('pause', `<div class="cp-shade"></div><div class="cp-spacer"></div><div class="cp-panel tilt"><div class="cp-stripe"></div><div class="cp-h c">PAUSED</div>${doodles([['skull', 'right:12px;top:22px', 34, 14], ['bolt', 'left:14px;top:20px', 22, -14]])}<div class="cp-col">
      <button class="cp-btn green b-res">RESUME</button>
      ${Events.cur ? '<button class="cp-btn gold b-rst">RESTART EVENT</button><button class="cp-btn teal b-quit-ev">LEAVE EVENT</button>' : '<button class="cp-btn teal b-map">GONDOLA MAP</button>'}
      <div class="cp-row"><button class="cp-btn purple small b-set">${ICON.gear} SETTINGS</button><button class="cp-btn cream small b-menu">MENU</button></div></div></div><div class="cp-spacer"></div>`);
    on(s, '.b-res', () => togglePause());
    on(s, '.b-rst', () => { paused = false; Events.restart(); });
    on(s, '.b-quit-ev', () => { paused = false; G.state = 'ride'; closeScreens(); Game.leaveEvent(); });
    on(s, '.b-map', () => { paused = false; openMap(true); });
    on(s, '.b-set', () => settingsScreen(() => pauseMenu()));
    on(s, '.b-menu', () => { paused = false; modesScreen(); });
  }
  function togglePause() {
    if (G.state === 'ride') pauseMenu();
    else if (G.state === 'paused') { paused = false; G.state = 'ride'; closeScreens(); showHud(); }
  }
  // ---- SETTINGS (gear): tilt, night, volumes, graphics
  function settingsScreen(back) {
    const prevState = G.state; if (prevState === 'ride') { G.state = 'paused'; paused = true; hideHud(); }
    const q = Settings.quality();
    const s = show('settings', `${G.state === 'paused' ? '<div class="cp-shade"></div>' : ''}<div class="cp-spacer" style="flex:.35"></div>
      <div class="cp-panel" style="padding-top:12px"><div style="display:flex;align-items:center;gap:10px;margin-bottom:4px"><button class="cp-btn cream round b-back">${ICON.back}</button><div class="cp-h" style="margin:0">SETTINGS</div></div>
      <div class="cp-setscroll">
        <div class="cp-set"><div class="lab"><b>RIDE SCREEN</b><span>off = just the mountain and a faint gear · BOOST still works, bottom right</span></div><div class="cp-tog t-hud"><i></i></div></div>${Secrets.tier() >= 3 ? '<div class="cp-set"><div class="lab"><b>BIG HEADS</b><span>you found every secret</span></div><div class="cp-tog t-big"><i></i></div></div>' : ''}
        <div class="cp-set rd-head"><div class="lab"><b>RADIO</b><span>pick a station · songs play right through</span></div><button class="cp-btn cream small b-skip" style="flex:0 0 auto;font-size:14px;padding:6px 10px">SKIP ⏭</button></div>
        <div class="rd-grid"></div>
        <div class="cp-set"><div class="lab"><b>TILT STEERING</b><span>tip the phone to carve · touch = tuck, jump &amp; spins</span></div><div class="cp-tog t-tilt"><i></i></div></div>
        <div class="cp-tiltnote" style="display:none"></div>
        <div class="cp-set s-tiltx"><div class="lab"><b>TILT SENSITIVITY <i class="sv" style="font-style:normal;opacity:.6"></i></b><input class="cp-range r-sens" type="range" min="0.4" max="2.2" step="0.018"></div><button class="cp-btn cream small b-cal" style="flex:0 0 auto;font-size:14px;padding:6px 10px">RE-CENTRE</button></div>
        <div class="cp-set"><div class="lab"><b>NIGHT MODE</b><span>moon up · the lights come on across the mountain</span></div><div class="cp-tog t-night"><i></i></div></div>
        <div class="cp-set"><div class="lab"><b>MUSIC</b><input class="cp-range r-music" type="range" min="0" max="1" step="0.05"></div></div>
        <div class="cp-set"><div class="lab"><b>SOUND FX</b><input class="cp-range r-sfx" type="range" min="0" max="1" step="0.05"></div></div>
        <div class="cp-set"><div class="lab"><b>GRAPHICS</b><span>lower = smoother on older phones</span></div><div class="cp-seg"><button data-q="low">LOW</button><button data-q="medium">MED</button><button data-q="high">HIGH</button></div></div>
        <div class="cp-set"><button class="cp-btn teal small b-help" style="width:100%">HOW TO RIDE</button></div>
        ${G.state === 'paused' ? '<div class="cp-set"><button class="cp-btn cream small b-pm" style="width:100%">PAUSE MENU</button></div>' : ''}
      </div></div><div class="cp-spacer"></div>`);
    const tTilt = $('.t-tilt', s), tNight = $('.t-night', s), tHud = $('.t-hud', s), rs = $('.r-sens', s), rm = $('.r-music', s), rf = $('.r-sfx', s);
    const tBig = $('.t-big', s); if (tBig) { tBig.classList.toggle('on', !!SET.bigHead); tBig.addEventListener('click', () => { Sound.sfx.click(); SET.bigHead = !SET.bigHead; tBig.classList.toggle('on', SET.bigHead); persist(); }); }
    // radio stations (music.js v9). Feature-detected: no stations = a calm note
    const grid = $('.rd-grid', s);
    const drawRadio = () => {
      const list = Music.stations(), cur = Music.station() || SET.station;
      if (!list.length) { grid.innerHTML = `<div class="cp-tiltnote">${Music.present ? 'The radio comes on with the music. Tap PLAY first if it is quiet.' : 'No music on this page.'}</div>`; $('.b-skip', s).style.display = 'none'; return; }
      $('.b-skip', s).style.display = '';
      grid.innerHTML = list.map((st, i) => { const g = stationLook(st, i); return `<button class="rd-card ${st.id === cur ? 'on' : ''}" data-id="${esc(st.id)}" style="--sc:${g.col}"><span class="rd-ic">${g.icon}</span><span class="rd-fq L">${esc(st.freq != null ? String(st.freq) : '')}</span><span class="rd-nm">${esc(stationName(st))}</span><span class="rd-gn">${esc(g.genre)} · ${(st.songs && st.songs.length) || 5} songs</span></button>`; }).join('');
      grid.querySelectorAll('.rd-card').forEach(b => b.addEventListener('click', e => { e.stopPropagation(); SET.station = b.dataset.id; persist(); Sound.start(); Music.setStation(b.dataset.id); Sound.sfx.tick(); drawRadio(); }));
    };
    drawRadio(); setTimeout(() => { if (s.classList.contains('show')) drawRadio(); }, 900);
    on(s, '.b-skip', () => { Music.next(); toast('Next song…'); });
    const showSens = () => { $('.sv', s).textContent = Math.round((rs.value - rs.min) / (rs.max - rs.min) * 100) + '%'; };
    const setP = r => r.style.setProperty('--p', ((r.value - r.min) / (r.max - r.min) * 100) + '%');
    rs.value = SET.sens; rm.value = SET.music; rf.value = SET.sfx; [rs, rm, rf].forEach(setP); showSens();
    const refresh = () => {
      tTilt.classList.toggle('on', !!SET.tilt); tNight.classList.toggle('on', !!SET.night); tHud.classList.toggle('on', SET.hud);
      const live = Tilt.active, note = Tilt.note(), ne = $('.cp-tiltnote', s);
      ne.textContent = note; ne.style.display = note ? '' : 'none';
      $('.s-tiltx', s).style.opacity = live ? '' : '.45'; $('.b-cal', s).disabled = !live; rs.disabled = !live;
      s.querySelectorAll('.cp-seg button').forEach(b => b.classList.toggle('on', b.dataset.q === Settings.quality()));
    };
    refresh();
    tTilt.addEventListener('click', e => { // tap handler: iOS needs requestPermission() called right here, first thing
      e.stopPropagation();
      if (SET.tilt) { SET.tilt = false; persist(); Tilt.disable(); }
      else { SET.tilt = true; persist(); Tilt.enable(() => refresh(), true, () => { refresh(); toast('Tilt steering on: hold the phone how you like to ride'); }); }
      Sound.start(); Sound.sfx.click();
      refresh();
    });
    // the sensor answers asynchronously: keep the note fresh while the screen is open
    const iv = setInterval(() => { if (!s.classList.contains('show') || s.dataset.id !== 'settings') { clearInterval(iv); return; } refresh(); }, 400);
    tHud.addEventListener('click', e => { e.stopPropagation(); Sound.start(); Sound.sfx.click(); SET.hud = !SET.hud; persist(); refresh(); });
    tNight.addEventListener('click', e => { e.stopPropagation(); Sound.start(); Sound.sfx.click(); Settings.setNight(!SET.night); refresh(); });
    rs.addEventListener('input', () => { SET.sens = +rs.value; setP(rs); showSens(); persist(); });
    rm.addEventListener('input', () => { SET.music = +rm.value; setP(rm); persist(); Sound.start(); Sound.setVolumes(); });
    rf.addEventListener('input', () => { SET.sfx = +rf.value; setP(rf); persist(); Sound.start(); Sound.setVolumes(); });
    rf.addEventListener('change', () => Sound.sfx.click());
    s.querySelectorAll('.cp-seg button').forEach(b => b.addEventListener('click', e => { e.stopPropagation(); Sound.sfx.click(); Settings.setQuality(b.dataset.q); refresh(); }));
    on(s, '.b-cal', () => { Tilt.calibrate(); toast('Centred: this is straight ahead'); });
    on(s, '.b-help', () => helpScreen(() => settingsScreen(back)));
    on(s, '.b-pm', () => pauseMenu());
    on(s, '.b-back', () => (back || modesScreen)());
  }
  function helpScreen(back) {
    const s = show('help', `${G.state === 'paused' ? '<div class="cp-shade"></div>' : ''}<div class="cp-spacer"></div><div class="cp-panel cp-hint" style="display:block;position:relative;top:0;width:100%">${helpHtml()}
      <div class="cp-row" style="margin-top:12px"><button class="cp-btn green b-ok">GOT IT</button></div></div><div class="cp-spacer"></div>`);
    on(s, '.b-ok', () => back());
  }
  function eventIntro(ev) {
    const info = TYPE_INFO[ev.type];
    banner(ev.name || info.label, info.label + ' · ' + info.desc.split('.')[0]);
    el.warp.style.display = 'none';
  }
  function results(r) {
    hideHud();
    const { ev, medal, title, lines } = r; const info = TYPE_INFO[ev.type];
    const mname = ['NO MEDAL', 'BRONZE!', 'SILVER!', 'GOLD!'][medal];
    const idx = W.events.indexOf(ev); const next = idx >= 0 ? W.events[idx + 1] : null; const nextOk = next && !Tour.locked(next);
    const s = show('results', `<div class="cp-spacer"></div><div class="cp-panel tilt" style="padding-top:10px"><div class="cp-stripe"></div>
      <div style="text-align:center"><span class="cp-tag" style="background:${info.color}">${info.label}</span><div class="cp-sub" style="margin-top:4px">${esc(ev.name || '')}</div></div>
      <div class="cp-res-medal">${medalSVG(medal, 78)}${r.newBest && medal ? '<span class="res-stamp">NEW BEST</span>' : ''}${doodles(medal === 3 ? [['crown', 'left:8%;top:6px', 46, -16]] : medal ? [['star', 'left:10%;top:8px', 36, -12]] : [['skull', 'left:10%;top:8px', 38, -12]])}</div>
      <div class="cp-h c ink" style="background:none;font-size:40px;margin:0;color:${medal ? [0, C.ginger, C.cloud, C.gold][medal] : C.snowShadow}">${mname}</div>
      <div class="cp-h c" style="font-size:26px">${esc(title)}${r.newBest && medal ? ' <span class="cp-tag" style="background:' + C.green + ';vertical-align:middle">NEW!</span>' : ''}</div>
      <div class="cp-rows">${lines.map(l => { const ph = l[3] != null ? Portraits.get(l[3]) : null; return `<div class="${l[2] ? 'you' : ''}"><span>${ph ? `<img class="rw-ph" alt="" src="${ph}">` : ''}${esc(l[0])}</span><b>${esc(l[1])}</b></div>`; }).join('')}</div>
      <div class="cp-col"><div class="cp-row"><button class="cp-btn gold b-retry">RETRY</button>${G.mode === 'tour' && nextOk ? '<button class="cp-btn green b-next">NEXT ' + ICON.next + '</button>' : ''}</div>
      <div class="cp-row"><button class="cp-btn teal small b-free" style="font-size:16px">KEEP RIDING</button><button class="cp-btn cream small b-menu">MENU</button></div></div></div>`);
    on(s, '.b-retry', () => Events.start(ev));
    on(s, '.b-next', () => Events.start(next));
    on(s, '.b-free', () => { G.mode = 'free'; Game.leaveEvent(); });
    on(s, '.b-menu', () => { if (G.mode === 'tour') tourScreen(); else modesScreen(); });
  }
  function loading(frac, txt) {
    const l = document.getElementById('load'); if (!l) return;
    if (!l.dataset.cp) {
      l.dataset.cp = 1; l.style.background = `${N.ink}`; l.style.backgroundImage = `${HALF('rgba(255,255,255,.07)', 8)}`;
      const tips = ['Hold to crouch, let go to pop. The longer the crouch, the bigger the pop.', 'Fill the meter to yellow, then tap BOOST in the air for a MONSTER trick.', 'Fill the meter all the way: HYPE! Free boost until you wipe out.', 'Hold and steer hard to powerslide and scrub speed.', 'Skim past other riders, trees and rocks at speed for a CLOSE CALL boost.', 'Hold and drag down to ride the tail. It keeps your combo going until the next jump.', 'Wiped out? Tap to get up faster.', 'Land clean for a PERFECT: extra speed and boost.'];
      l.innerHTML = `<div class="ld-card">${doodles([['skull', 'right:-18px;top:-22px', 46, 14], ['bolt', 'left:-14px;bottom:-16px', 30, -12], ['star', 'left:-20px;top:-18px', 34, -10]])}<div class="cp-logo" style="margin:0;transform:rotate(-3deg)"><div class="w" style="font-size:min(15vw,58px)">${'PEAK TOUR'.split('').map((c, i) => `<span style="color:${['#fff', N.yel, '#fff', N.red, '#fff', N.cyan, '#fff', N.yel, '#fff'][i]}">${c === ' ' ? '&nbsp;' : c}</span>`).join('')}</div></div><div class="msg">Building the mountain…</div><div class="cp-loadbar" style="margin:12px auto 0"><i></i></div><div class="ld-tip">${tips[Math.floor(Math.random() * tips.length)]}</div></div>`;
    }
    const i = l.querySelector('.cp-loadbar i'); if (i) i.style.width = Math.round(frac * 100) + '%';
    if (txt) { const m = l.querySelector('.msg'); if (m) m.textContent = txt; }
  }
  return { nowPlaying, trick, bank, count, clearCallouts, banner, warn, smackHint, eventHud, showHud, hideHud, eventPrompt, showHint, hideHint, updateHud, titleScreen, riderScreen, rideScreen, modesScreen, tourScreen, openMap, togglePause, pauseMenu, settingsScreen, helpScreen, toast, flash, eventIntro, results, closeScreens, loading, setupMini,
    get paused() { return paused; }, screens };
})();

// ---------------------------------------------------------------- SETTINGS (persisted in save.set)
const Settings = {
  setNight(on) {
    SET.night = !!on; persist();
    if (typeof ART.setNight === 'function') { try { ART.setNight(SET.night, W.lights || MAPX.lights || []); } catch (e) { console.warn('ART.setNight failed', e); } }
    else if (scene) { // crude fallback so the toggle still does something
      try { if (!Settings._bg && scene.background && scene.background.isColor) Settings._bg = scene.background.clone(); if (scene.background && scene.background.isColor) scene.background.set(SET.night ? '#1B2148' : Settings._bg || C.skyMid); } catch (e) { }
    }
    if (typeof MAPX.setNight === 'function') { try { MAPX.setNight(SET.night); } catch (e) { console.warn('MAP.setNight failed', e); } }
    Music.setNight(SET.night);
  },
  quality() { return SET.quality || (typeof ART.quality === 'string' ? ART.quality : 'high'); },
  setQuality(q) { SET.quality = q === 'low' || q === 'medium' ? q : 'high'; persist(); if (typeof ART.setQuality === 'function') { try { ART.setQuality(SET.quality); } catch (e) { } } },
  applyAll() {
    if (SET.quality && typeof ART.setQuality === 'function') { try { ART.setQuality(SET.quality); } catch (e) { } }
    if (SET.night) this.setNight(true);
    // tilt needs a tap on iOS (permission); elsewhere start listening straight away
    if (SET.tilt && !(window.DeviceOrientationEvent && typeof DeviceOrientationEvent.requestPermission === 'function')) Tilt.enable(null);
  },
  // call from inside a tap handler (PLAY / settings): asks iOS for motion access when needed; failures stay silent
  resumeTilt() { if (SET.tilt && !Tilt.on && !Tilt.pending) Tilt.enable(null); },
};

// ---------------------------------------------------------------- GAME FLOW
let peakEvent = null, lastDistrict = null, districtT = 0, promptT = 0;
const Game = {
  prepareRide() {
    updateRideParams();
    const kind = G.state === 'select' && G.previewRide ? G.previewRide : G.ride;
    const key = kind + ':' + G.charIdx;
    if (!playerRider || playerRider._key !== key) {
      if (playerRider) scene.remove(playerRider.root);
      playerRider = makeRiderSafe(kind, G.charIdx); playerRider._key = key; scene.add(playerRider.root);
    }
    playerRider.root.visible = true;
  },
  freeRide(sp) {
    G.mode = 'free'; Events.abort(true); this.prepareRide();
    placePlayer(sp.x, sp.z, sp.heading || 0, 12);
    G.state = 'ride'; cam.mode = 'chase'; cam.reset = true;
    UI.closeScreens(); UI.showHud(); Ambient.show();
    lastDistrict = null; districtT = 1; Music.play((W.districtAt(sp.x, sp.z) || {}).id || sp.district || 'summit');
    if (!save.seenHelp) UI.showHint();
  },
  leaveEvent() {
    Events.abort(); G.mode = 'free'; G.state = 'ride'; cam.mode = 'chase'; cam.reset = true;
    if (P.vel.length() < 8) { forwardOf(_f); P.vel.copy(_f).multiplyScalar(10); }
    P.state = 'ride'; UI.closeScreens(); UI.showHud(); Ambient.show(); lastDistrict = null; Music.play((W.districtAt(P.pos.x, P.pos.z) || {}).id || 'summit');
  },
  startPeak() {
    const real = W.events.find(e => e.id === 'peak2base' || /peak.*base/i.test(e.name || ''));
    if (real) { this.prepareRide(); Events.start(real); return; }
    if (!peakEvent) {
      const c = chainPeakToBase(); const sp = W.spawns[0];
      peakEvent = { id: 'peak2base', name: 'Peak to Base', type: 'race', synthetic: true, district: sp.district || 'summit', start: { x: sp.x, z: sp.z }, routePts: c.pts, width: c.width, finish: c.finish };
    }
    this.prepareRide(); Events.start(peakEvent);
  },
};
function setPreview(kick) {
  Game.prepareRide();
  Turntable.place();
  P.vel.set(0, 0, 0); P.grounded = true; P.state = 'ride'; P.spin = P.flip = 0; P.yawVis = 0; clearSwitch(); P.grab = 0; P.airT = 0; P.grind = null; P.wall = null;
  P.n.set(0, 1, 0); P.up.set(0, 1, 0);
  cam.mode = 'turntable'; cam.target.copy(P.pos); cam.target.y += 1.0;
  if (kick) Turntable.kick(kick);
}
// ---------------------------------------------------------------- v8 TURNTABLE (rider select stage) + PORTRAITS (roster stickers)
const Turntable = {
  spot: null, camYaw: 0, dist: 11, viewOff: 0.2, a: 0, vel: 0, pop: 1, t: 0, flourish: 0,
  place() {
    if (!this.spot) this.spot = this.findSpot();
    const s = this.spot; P.pos.set(s.x, W.height(s.x, s.z), s.z); this.camYaw = s.camYaw;
    if (P.heading == null || !isFinite(this.a)) this.a = 0;
  },
  findSpot() { // a flat, clear shoulder with the view falling away behind the rider (camera level with the rider, looking out)
    let best = null, bs = -1e9;
    for (let i = 0; i < 48; i++) {
      const ang = i / 48 * TAU;
      for (let rf = 0.08; rf < 0.95; rf += 0.08) {
        const r = W.baseR * rf, x = W.center.x + Math.sin(ang) * r, z = W.center.z + Math.cos(ang) * r;
        for (const yawOff of [PI, PI * 0.75, PI * 1.25]) { // camera roughly uphill of the rider
          const cy = ang + yawOff, sx = Math.sin(cy), sz = Math.cos(cy);
          const cx = x + sx * this.dist, cz = z + sz * this.dist, h0 = W.height(x, z);
          let sc = -Math.abs(W.height(cx, cz) - h0) * 14; // camera level with the rider
          for (const [ox, oz] of [[3, 0], [-3, 0], [0, 3], [0, -3]]) sc -= Math.abs(W.height(x + ox, z + oz) - h0) * 10; // flat footing
          if (sc < -60) continue;
          sc -= W.near(x, z, 10).length * 15 + W.near(cx, cz, 5).length * 40;
          for (let d = 8; d <= 120; d += 8) sc -= W.near(x - sx * d, z - sz * d, 4 + d * 0.05).length * (10 / (1 + d * 0.05));
          for (const d of [15, 35, 70, 140]) sc -= Math.max(0, W.height(x - sx * d, z - sz * d) - (h0 - d * 0.12)) * 3; // the view falls away
          for (const t of W.trails) { const [, dd] = nearestIdx(t.points, x, z); if (dd < 30) { sc -= 20; break; } }
          if (sc > bs) { bs = sc; best = { x, z, camYaw: cy }; }
        }
      }
    }
    return best || { x: W.center.x, z: W.center.z + W.baseR * 0.3, camYaw: PI };
  },
  kick(dir) { this.vel = (dir || 1) * 15; this.pop = 0.55; Sound.sfx.whoosh(true); },
  drag(dx) { this.a += dx * 0.012; this.vel = 0; },
  update(dt) {
    this.t += dt;
    this.vel = damp(this.vel, 0, 3.2, dt); this.a += (0.55 + this.vel) * dt;
    this.pop = damp(this.pop, 1, 9, dt);
    P.heading = this.camYaw + PI + this.a; // 0 = facing the camera
    P.pos.y = W.height(P.pos.x, P.pos.z);
  },
  visual() { // an idle with a little attitude, and a grab flourish every few seconds
    if (!playerRider) return;
    const s = this.pop + (1 - this.pop) * 0.6 * Math.sin(this.t * 30) * (1 - this.pop);
    playerRider.root.scale.setScalar(clamp(s, 0.4, 1.2));
    const ph = (this.t % 5.5) / 5.5, f = ph > 0.72 && ph < 0.92 ? Math.sin((ph - 0.72) / 0.2 * PI) : 0;
    pose.crouch = 0.22 + 0.08 * Math.sin(this.t * 2.1) + f * 0.4; pose.lean = 0.25 * Math.sin(this.t * 0.9); pose.grab = f; pose.grabStyle = (Math.floor(this.t / 5.5) % 4);
    pose.flail = 0; pose.tuck = 0; pose.pedal = 0; pose.wipe = 0; pose.t = this.t; pose.poleL = pose.poleR = RP.kind === 'ski' ? 0.15 * (1 + Math.sin(this.t * 1.7)) : 0;
    try { playerRider.setPose(pose); } catch (e) { }
    if (playerRider.head) playerRider.head.scale.setScalar(SET.bigHead && Secrets.tier() >= 3 ? 2 : 1);
  },
};
// little sticker headshots for the roster: each rider's head rendered once into a small canvas (one per frame, never blocking)
const Portraits = {
  urls: {}, queue: [], waiters: {}, scene: null, cam: null, rt: null, W: 112, H: 128, failed: false,
  get(ci) { return this.urls[ci] || null; },
  request(list) { for (const ci of list) if (!this.urls[ci] && !this.queue.includes(ci)) this.queue.push(ci); },
  wait(key, fn) { this.waiters[key] = fn; }, // one listener per slot (the open screen), so nothing piles up
  setup() {
    this.scene = new THREE.Scene();
    this.scene.add(new THREE.HemisphereLight(0xffffff, 0x8fa6d8, 0.95));
    const d = new THREE.DirectionalLight(0xfff1dc, 0.8); d.position.set(0.6, 1, 1.4); this.scene.add(d);
    this.cam = new THREE.PerspectiveCamera(24, this.W / this.H, 0.05, 20);
    this.rt = new THREE.WebGLRenderTarget(this.W * 2, this.H * 2, { depthBuffer: true });
  },
  pump() {
    if (!this.queue.length || this.failed || !renderer) return;
    const ci = this.queue.shift();
    try {
      if (typeof ART.portrait === 'function') { // ART may draw its own (canvas or data URL)
        const r = ART.portrait(ci, this.W * 2, this.H * 2);
        const url = r && (typeof r === 'string' ? r : r.toDataURL ? r.toDataURL() : null);
        if (url) { this.done(ci, url); return; }
      }
      if (!this.scene) this.setup();
      const rd = makeRiderSafe('board', ci), root = rd.root; root.position.set(0, 0, 0); this.scene.add(root);
      try { rd.setPose({ crouch: 0, lean: 0, grab: 0, grabStyle: 0, flail: 0, tuck: 0, pedal: 0, wipe: 0, t: 0.3, poleL: 0, poleR: 0 }); } catch (e) { }
      root.updateMatrixWorld(true);
      const hp = new V3(0, 1.62, 0);
      if (rd.head && rd.head.getWorldPosition) { rd.head.getWorldPosition(hp); hp.y += 0.04; }
      this.cam.position.set(hp.x + 0.42, hp.y + 0.12, hp.z + 1.75); this.cam.lookAt(hp.x, hp.y - 0.1, hp.z); this.cam.updateMatrixWorld();
      const prevT = renderer.getRenderTarget(), pc = renderer.getClearColor(new THREE.Color()), pa = renderer.getClearAlpha();
      renderer.setRenderTarget(this.rt); renderer.setClearColor(0x000000, 0); renderer.clear(true, true, true);
      renderer.render(this.scene, this.cam);
      const w = this.W * 2, h = this.H * 2, buf = new Uint8Array(w * h * 4);
      renderer.readRenderTargetPixels(this.rt, 0, 0, w, h, buf);
      renderer.setRenderTarget(prevT); renderer.setClearColor(pc, pa);
      this.scene.remove(root);
      root.traverse(o => { if (o.geometry && o.geometry.dispose && !o.geometry.userData.shared) { /* geometry is often shared by ART: leave it */ } });
      // to a 2D canvas (flip Y), then a sticker treatment: white die-cut edge + ink outline
      const cv = document.createElement('canvas'); cv.width = w; cv.height = h; const x = cv.getContext('2d');
      const id = x.createImageData(w, h); for (let y = 0; y < h; y++) id.data.set(buf.subarray((h - 1 - y) * w * 4, (h - y) * w * 4), y * w * 4);
      const src = document.createElement('canvas'); src.width = w; src.height = h; src.getContext('2d').putImageData(id, 0, 0);
      let any = false; for (let i = 3; i < buf.length; i += 64) if (buf[i] > 10) { any = true; break; }
      if (!any) { this.done(ci, null); return; }
      const tint = (col, rad) => { const t = document.createElement('canvas'); t.width = w; t.height = h; const tx = t.getContext('2d');
        for (let k = 0; k < 16; k++) { const a = k / 16 * TAU; tx.drawImage(src, Math.cos(a) * rad, Math.sin(a) * rad); }
        tx.globalCompositeOperation = 'source-in'; tx.fillStyle = col; tx.fillRect(0, 0, w, h); return t; };
      x.drawImage(tint('#17121C', 9), 0, 0); x.drawImage(tint('#FFFFFF', 6), 0, 0); x.drawImage(src, 0, 0);
      this.done(ci, cv.toDataURL('image/png'));
    } catch (e) { console.warn('portrait failed', e); this.failed = true; }
  },
  done(ci, url) { this.urls[ci] = url || ''; for (const k in this.waiters) { try { this.waiters[k](ci, url); } catch (e) { } } },
};

// ---------------------------------------------------------------- MAIN LOOP
function simulate(dt) {
  G.sim += dt;
  if (ctl.duo) { P.duoBuf = ctl.duo; P.duoBufT = 0.4; } else if (P.duoBufT > 0) P.duoBufT -= dt; // swiped a touch early: wait for the air
  if (ctl.boost) tryBoost();
  if (P.state === 'wipe' && (ctl.press || ctl.boost) && P.wipeT < 1) P.wipeT -= 0.22; // SSX: tap to get back up faster
  updateHype(dt);
  refreshCandidates(); updateAssist();
  const n = Math.max(1, Math.ceil(dt * 120)), h = dt / n;
  for (let i = 0; i < n; i++) { stepPlayer(h); if (!P.grind && !P.wall && P.state === 'ride') tryGrind(); }
  terrainWall(dt);
  if (Events.phase === 'run') for (const rv of Events.rivals) { rv.step(dt / 2, Events.playerS, true); rv.step(dt / 2, Events.playerS, true); }
  Ambient.step(dt);
  updatePickups(dt);
  if (P.grounded && !P.grind && P.state === 'ride' && P.combo.n > 0) { P.combo.t -= dt * (P.press && !P.combo.press ? TUNE.pressDrain : 1); if (P.combo.t <= 0) bankCombo(); }
  Events.update(dt); Events.post();
  if (Events.cur && Events.cur.type === 'race' && Events.phase === 'run') Events.combat(Events.rivals);
  else if (Ambient.on && !Events.cur) Events.combat(Ambient.list);
  else UI.smackHint(0);
  FX.spray(dt);
  // districts
  districtT -= dt;
  if (districtT <= 0) {
    districtT = 0.4;
    const d = W.districtAt(P.pos.x, P.pos.z);
    if (d && d.id !== lastDistrict) {
      if (Game.candD === d.id) Game.candN++; else { Game.candD = d.id; Game.candN = 1; }
      if (Game.candN >= 3 || lastDistrict === null) { lastDistrict = d.id; Game.candN = 0; UI.banner((d.name || d.id).toUpperCase(), 'ENTERING'); if (!Events.cur && !Music.radio) Music.play(d.id); } // v9: the radio plays through
    } else Game.candN = 0;
  }
  // event start gates in free roam
  promptT -= dt;
  if (promptT <= 0 && G.mode === 'free') {
    promptT = 0.25;
    let best = null, bd = 1e18;
    if (!Events.cur) for (const ev of W.events) { const d = (ev.start.x - P.pos.x) ** 2 + (ev.start.z - P.pos.z) ** 2; if (d < bd) { bd = d; best = ev; } }
    UI.eventPrompt(best && bd < 26 * 26 ? best : null);
  }
  if (P.state === 'ride' && P.grounded && P.vel.length() < 4) { P.slowT = (P.slowT || 0) + dt; if (P.slowT > 2.5) { P.slowT = 0; W.normal(P.pos.x, P.pos.z, _n2); if (_n2.x * _n2.x + _n2.z * _n2.z > 1e-4) P.heading = Math.atan2(_n2.x, _n2.z); forwardOf(_f); P.vel.copy(_f).multiplyScalar(12); P.pos.addScaledVector(_f, 1.5); } } else P.slowT = 0;
  if (P.vel.length() >= 9) P.slowSince = G.sim;
  if (!isFinite(P.pos.x + P.pos.y + P.pos.z + P.vel.x + P.vel.y + P.vel.z)) { const sp = W.spawns[0]; placePlayer(sp.x, sp.z, sp.heading || 0, 10); }
}
function tick(dt) {
  G.time += dt; G.frame++;
  readInput(dt);
  if (G.state === 'ride') simulate(dt * FX.timeScale(dt));
  else if (G.state === 'results') {
    P.vel.multiplyScalar(Math.exp(-2.5 * dt)); P.pos.addScaledVector(P.vel, dt); P.pos.y = W.height(P.pos.x, P.pos.z); P.grounded = true; P.flip = P.spin = 0; P.state = 'ride'; P.grab = 0; cam.target.lerp(P.pos, 1 - Math.exp(-3 * dt));
    for (const rv of Events.rivals) rv.step(dt, 0, false);
    if (G.frame % 20 === 0) FX.puffBurst(_lt.set(P.pos.x + (rnd() - 0.5) * 12, P.pos.y + 6 + rnd() * 4, P.pos.z + (rnd() - 0.5) * 12), 'confetti', 6);
  }
  if (G.state !== 'ride' && G.state !== 'paused') { G.slowT = 0; G.slowEase = 0; }
  updateCamera(dt);
  Markers.update(); PickupVis.update(dt);
  if (G.state === 'select') Turntable.update(dt);
  if (playerRider && playerRider.root.visible) { updatePlayerVisual(dt); if (G.state === 'select') Turntable.visual(dt); else if (playerRider.root.scale.x !== 1) playerRider.root.scale.setScalar(1); }
  for (const rv of Events.rivals) rv.visual(dt);
  Ambient.visual(dt);
  if (G.state === 'ride') UI.updateHud(dt);
  Slop.update(dt);
  // audio
  const sp = P.vel.length(), ride = G.state === 'ride';
  Sound.setRide(sp, P.wall ? 0.8 : P.carve, P.grounded || !!P.wall, P.wall ? 5 : P.surface, !!P.grind, ride && P.state === 'ride', RP.kind, P.boostT > 0 && P.state === 'ride');
  const inten = ride ? clamp((sp - 6) / 38, 0, 1) * 0.75 + (Events.cur ? 0.15 : 0) + (P.boostT > 0 ? 0.25 : 0) + (P.hypeT > 0 ? 0.3 : 0) + (P.combo.mult > 2 ? 0.1 : 0) : 0;
  Music.setIntensity(clamp(inten, 0, 1), dt); Music.setAir(ride && P.state === 'ride' && P.boostT > 0.12 || ride && !P.grounded && !P.grind && !P.wall && P.state === 'ride' && !P.hop && P.airT > 0.3);
  if (typeof MAPX.update === 'function') { try { MAPX.update(G.time, camera); } catch (e) { if (!tick._mw) { tick._mw = 1; console.warn('MAP.update failed: ' + (e && e.stack || e)); } } }
  if (typeof ART.update === 'function') { try { ART.update(dt, camera); } catch (e) { if (!tick._warned) { tick._warned = 1; console.warn('ART.update failed: ' + (e && e.stack || e)); } } }
}
function renderFrame(dt) {
  if (typeof ART.render === 'function') { try { ART.render(dt); return; } catch (e) { if (!renderFrame._warned) { renderFrame._warned = 1; console.warn('ART.render failed, falling back: ' + (e && e.stack || e)); } } }
  renderer.render(scene, camera);
}
let lastT = 0;
function frame(now) {
  requestAnimationFrame(frame);
  if (G.loopPaused) { lastT = now; return; }
  let dt = lastT ? (now - lastT) / 1000 : 1 / 60; lastT = now;
  dt = clamp(dt, 0.001, 1 / 20);
  tick(dt); renderFrame(dt);
  if (Portraits.queue.length && G.frame % 2 === 0) Portraits.pump();
}
function resize() {
  const w = window.innerWidth, h = window.innerHeight, pr = Math.min(1.5, window.devicePixelRatio || 1);
  renderer.setPixelRatio(pr); renderer.setSize(w, h, false);
  camera.aspect = w / h; camera.updateProjectionMatrix();
  if (typeof ART.resize === 'function') { try { ART.resize(w, h, pr); } catch (e) { } }
}

// ---------------------------------------------------------------- BOOT
function fallbackScene() {
  scene.background = new THREE.Color(C.skyMid); scene.fog = new THREE.Fog(C.skyMid, 300, 2400);
  scene.add(new THREE.HemisphereLight(0xffffff, 0xa9bcd8, 0.9)); const d = new THREE.DirectionalLight(0xfff3dd, 0.5); d.position.set(1, 2, -1); scene.add(d);
}
function fallbackTerrain() {
  const b = W.bounds; const g = new THREE.PlaneGeometry(b.maxX - b.minX, b.maxZ - b.minZ, 120, 240); g.rotateX(-PI / 2); g.translate((b.minX + b.maxX) / 2, 0, (b.minZ + b.maxZ) / 2);
  const p = g.attributes.position; for (let i = 0; i < p.count; i++) p.setY(i, W.height(p.getX(i), p.getZ(i))); g.computeVertexNormals();
  scene.add(new THREE.Mesh(g, ART.terrainMaterial || new THREE.MeshLambertMaterial({ color: C.snow })));
}
function boot() {
  UI.loading(0.05, 'Waxing the boards…');
  setTimeout(() => {
    try { renderer = new THREE.WebGLRenderer({ canvas: document.getElementById('c'), antialias: false, powerPreference: 'high-performance' }); }
    catch (e) { const l = document.getElementById('load'); if (l) l.textContent = 'WebGL is not available on this device.'; return; }
    scene = new THREE.Scene();
    camera = new THREE.PerspectiveCamera(66, window.innerWidth / window.innerHeight, 0.3, 9000);
    renderer.setPixelRatio(Math.min(1.5, window.devicePixelRatio || 1)); renderer.setSize(window.innerWidth, window.innerHeight, false);
    let artOk = false;
    if (typeof ART.init === 'function') { try { ART.init(renderer, scene, camera); artOk = true; } catch (e) { console.error('ART.init failed', e); } }
    if (!artOk) fallbackScene();
    camera.layers.enable(1);
    resize();
    UI.loading(0.25, 'Sculpting the mountain…');
    setTimeout(() => {
      let built = false;
      if (typeof MAPX.build === 'function') {
        try { MAPX.build(scene, ART, f => UI.loading(0.25 + 0.65 * clamp(+f || 0, 0, 1))); built = true; } catch (e) { console.error('MAP.build failed', e); }
      }
      setupWorld(); setupChars();
      { // the mountain may be much bigger than v5: make sure the far plane reaches across it (ART may set its own)
        const need = Math.min(16000, W.span * 1.35); if (!(camera.far >= need)) { camera.far = need; camera.updateProjectionMatrix(); }
      }
      if (!built) fallbackTerrain();
      G.charIdx = PLAYER_IDX.includes(save.rider) ? save.rider : PLAYER_IDX[0];
      updateRideParams();
      cam.reset = true;
      Settings.applyAll();
      const fontsReady = document.fonts && document.fonts.ready ? Promise.race([document.fonts.ready, new Promise(r => setTimeout(r, 1200))]) : Promise.resolve();
      UI.loading(0.95, 'Grooming the runs…');
      fontsReady.then(() => {
        try { Markers.build(); } catch (e) { console.warn('markers', e); }
        try { PickupVis.build(); } catch (e) { console.warn('pickups', e); }
        try { Secrets.build(); } catch (e) { console.warn('secrets', e); }
        UI.setupMini();
        const l = document.getElementById('load'); if (l) { l.style.transition = 'opacity .5s'; l.style.opacity = '0'; setTimeout(() => l.remove(), 520); }
        UI.titleScreen();
        window.addEventListener('resize', () => { resize(); UI.setupMini(); });
        window.addEventListener('orientationchange', () => setTimeout(() => { resize(); UI.setupMini(); }, 200));
        document.addEventListener('visibilitychange', () => { if (document.hidden && G.state === 'ride') UI.togglePause(); Music.onHidden(document.hidden); });
        document.addEventListener('pointerdown', () => Sound.start(), { passive: true });
        requestAnimationFrame(frame);
        G.ready = true;
      });
    }, 40);
  }, 30);
}

// ---------------------------------------------------------------- DEBUG HOOKS (automated testing)
window.__game = {
  get ready() { return !!G.ready; }, get state() { return G.state; }, get mode() { return G.mode; },
  get pos() { return { x: P.pos.x, y: P.pos.y, z: P.pos.z }; }, get vel() { return { x: P.vel.x, y: P.vel.y, z: P.vel.z, speed: P.vel.length() }; },
  player: P, ctl, G, W, Events, Tour, UI, cam, Sound, TUNE, Music,
  get camera() { return camera; }, get scene() { return scene; },
  step(dt, n, noRender) { dt = dt || 1 / 60; n = n || 1; for (let i = 0; i < n; i++) tick(dt); if (!noRender) renderFrame(dt); return this.info(); },
  render() { renderFrame(1 / 60); },
  pauseLoop(b) { G.loopPaused = b !== false; },
  setInput(o) { IN.override = o ? Object.assign({}, o) : null; },
  startEvent(id) { const ev = W.events.find(e => e.id === id) || (typeof id === 'number' ? W.events[id] : null); if (!ev) { if (id === 'peak2base') { G.mode = 'quick'; Game.startPeak(); return true; } return false; } G.mode = 'tour'; Game.prepareRide(); Events.start(ev); return true; },
  warp(spawnId) { const sp = W.spawns.find(s => s.id === spawnId) || W.spawns[+spawnId || 0]; Game.freeRide(sp); return sp && sp.id; },
  setRide(kind, ci) { if (kind) G.ride = kind; if (ci != null) G.charIdx = ci; Game.prepareRide(); },
  screen(name) { const f = { title: UI.titleScreen, rider: UI.riderScreen, ride: UI.rideScreen, modes: UI.modesScreen, tour: UI.tourScreen, map: () => UI.openMap(false), pause: UI.togglePause, settings: () => UI.settingsScreen(() => UI.modesScreen()), help: () => UI.helpScreen(() => UI.modesScreen()) }[name]; if (f) f(); },
  // v5: settings + simulated tilt for tests
  Secrets, save, settings: SET, Settings, Tilt, IN, DUO, Slop,
  _dbg: { buildRails, buildWalls, buildTunnels, tunnelAt, launch, get railCand() { return railCand; } },
  setTilt(gammaDeg) { // number: turn tilt on (if needed) and feed that gamma; null: stop simulating
    if (gammaDeg == null) { Tilt.setSim(null); return null; }
    if (!Tilt.on) { SET.tilt = true; Tilt.setSim(gammaDeg); Tilt.enable(null, false); }
    Tilt.setSim(gammaDeg); return { on: Tilt.on, active: Tilt.active, steer: Tilt.steer, neutral: SET.neutral };
  },
  setNight(on) { Settings.setNight(on !== false); return SET.night; },
  finishEvent() { if (Events.cur && Events.phase === 'run') { const ev = Events.cur; if (ev.type === 'race' || ev.type === 'slalom') Events.finish({ time: G.sim - Events.t0 + Events.penalty }); else Events.finish({ score: ev.type === 'bigair' ? Math.max(Events.best, Events.attemptPts) : P.score }); } },
  info() { return { state: G.state, mode: G.mode, ev: Events.cur && Events.cur.id, phase: Events.phase, x: +P.pos.x.toFixed(1), y: +P.pos.y.toFixed(1), z: +P.pos.z.toFixed(1), speed: +P.vel.length().toFixed(1), grounded: P.grounded, air: +P.airT.toFixed(2), ps: P.state, grind: !!P.grind, score: P.score, boost: +P.boost.toFixed(2), rank: Events.rank, combo: P.combo.n, above: +P.above.toFixed(1), maxAbove: +P.maxAbove.toFixed(1), tilt: Tilt.active, tiltPref: !!SET.tilt, tiltStatus: Tilt.status, steer: +ctl.steer.toFixed(2), steerF: +P.steerF.toFixed(2), sw: P.sw, swOff: +P.swOff.toFixed(2), slowmo: G.slowT > 0 }; },
};
boot();
})();
