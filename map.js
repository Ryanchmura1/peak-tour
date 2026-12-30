// Peak Tour - MAP v6 (window.MAP)
// Thunderhead Peak as one hand-authored 360-degree cone, twice the size of v5: the summit deck sits at x = z = 0
// (y ~ 2000) and every face falls away radially to a valley ring at r ~ 3100-3300, framed by forested rim hills and a
// ring of far peaks. Each face is its own district (plus sub-areas); traverses, cat-tracks, the High Road / Cloud Road
// and the Valley Loop link the faces together.
// Everything is authored data (polar coordinates: azimuth in degrees, 0 = +z, 90 = +x, and radius in metres).
// Seeded noise is only surface texture and forest/rock scatter inside authored regions.
// Heights live on a two-level grid: an 8 m coarse grid over the whole map plus 4 m fine tiles (64 m square) wherever
// something is built or carved (trails, roads, kickers, pipe, villages...). height() samples whichever covers (x, z).
(() => {
'use strict';

// ------------------------------------------------------------------ grid (coarse 8 m + sparse fine 4 m tiles)
const UP = 720;   // v15: the old mountain moved out (and down) by UP metres to make room for a glacier summit; authored radii keep their old
                  // meaning, so r = 0 is the old summit ring and r = -UP is the new peak (world radius = r + UP)
const EXT = 4800, MINX = -EXT, MAXX = EXT, MINZ = -EXT, MAXZ = EXT, CELL = 8, INV = 1 / CELL;
const NX = ((MAXX - MINX) / CELL | 0) + 1, NZ = ((MAXZ - MINZ) / CELL | 0) + 1, NC = NX * NZ;
const FT = 64, FTI = 1 / FT, FC = 4, FTN = 16, FTV = 17, FTS = FTV * FTV, NT = (MAXX - MINX) / FT, CPT = FT / CELL; // fine tile: 16 cells of 4 m
const TILE = new Int32Array(NT * NT).fill(-1);   // tile -> fine ordinal (or -1)
let FTX = null, FTZ = null, NFT = 0, N = NC;     // fine tile coords, count, total node count
let COV = null;                                   // coarse node fully inside fine tiles (skipped while sculpting)
const BASE_R = 3200 + UP, CLIP_R = 3800 + UP;   // world radii
let H = null, SURF = null, CLR = null, TW = null;
let READY = false;
const DECKS = []; const DBB = [1e9, 1e9, -1e9, -1e9];

const D2R = Math.PI / 180;
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
const hyp = (a, b) => Math.sqrt(a * a + b * b);
const ss = (a, b, x) => { let t = (x - a) / (b - a); t = t < 0 ? 0 : t > 1 ? 1 : t; return t * t * (3 - 2 * t); };
const pol = (a, r) => [(r + UP) * Math.sin(a * D2R), (r + UP) * Math.cos(a * D2R)];
const rOf = (x, z) => Math.sqrt(x * x + z * z) - UP;       // authored radius of a world point
const TK = r => Math.min(1.75, (r + UP) / Math.max(1, r));  // how much wider the same angle is now: areas keep their share of the mountain
const azOf = (x, z) => { let a = Math.atan2(x, z) / D2R; return a < 0 ? a + 360 : a; };
const adiff = (a, b) => { let d = ((a - b) % 360 + 540) % 360 - 180; return d; };
function rng(seed) { let s = seed >>> 0; return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
function hash2(i, j, seed) { let h = Math.imul(i, 374761393) + Math.imul(j, 668265263) + Math.imul(seed, 2246822519); h = Math.imul(h ^ (h >>> 13), 1274126177); return ((h ^ (h >>> 16)) >>> 0) / 4294967296; }
function vnoise(x, z, seed) {
  const i = Math.floor(x), j = Math.floor(z), fx = x - i, fz = z - j;
  const ux = fx * fx * (3 - 2 * fx), uz = fz * fz * (3 - 2 * fz);
  const a = hash2(i, j, seed), b = hash2(i + 1, j, seed), c = hash2(i, j + 1, seed), d = hash2(i + 1, j + 1, seed);
  return (a + (b - a) * ux + (c - a + (a - b + d - c) * ux) * uz) * 2 - 1;
}
function monotone(pts) {
  const n = pts.length, xs = pts.map(p => p[0]), ys = pts.map(p => p[1]), d = [], m = new Array(n);
  for (let i = 0; i < n - 1; i++) d[i] = (ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i]);
  m[0] = d[0]; m[n - 1] = d[n - 2];
  for (let i = 1; i < n - 1; i++) m[i] = d[i - 1] * d[i] <= 0 ? 0 : (d[i - 1] + d[i]) / 2;
  for (let i = 0; i < n - 1; i++) {
    if (d[i] === 0) { m[i] = m[i + 1] = 0; continue; }
    const a = m[i] / d[i], b = m[i + 1] / d[i], s = a * a + b * b;
    if (s > 9) { const t = 3 / Math.sqrt(s); m[i] = t * a * d[i]; m[i + 1] = t * b * d[i]; }
  }
  return x => {
    if (x <= xs[0]) return ys[0]; if (x >= xs[n - 1]) return ys[n - 1];
    let i = 0; while (x > xs[i + 1]) i++;
    const h = xs[i + 1] - xs[i], t = (x - xs[i]) / h, t2 = t * t, t3 = t2 * t;
    return (2 * t3 - 3 * t2 + 1) * ys[i] + (t3 - 2 * t2 + t) * h * m[i] + (-2 * t3 + 3 * t2) * ys[i + 1] + (t3 - t2) * h * m[i + 1];
  };
}

// sample the unified grid: fine tile if one covers (x, z), else the coarse grid
function sampleH(x, z) {
  const tx = (x - MINX) * FTI, tz = (z - MINZ) * FTI;
  if (tx >= 0 && tz >= 0 && tx < NT && tz < NT) {
    const ti = tx | 0, tj = tz | 0, t = TILE[tj * NT + ti];
    if (t >= 0) {
      const fx = (tx - ti) * FTN, fz = (tz - tj) * FTN;
      let ix = fx | 0, iz = fz | 0; if (ix > FTN - 1) ix = FTN - 1; if (iz > FTN - 1) iz = FTN - 1;
      const ux = fx - ix, uz = fz - iz, i = NC + t * FTS + iz * FTV + ix;
      const a = H[i], b = H[i + 1], c = H[i + FTV], d = H[i + FTV + 1];
      const top = a + (b - a) * ux;
      return top + (c + (d - c) * ux - top) * uz;
    }
  }
  let fx = (x - MINX) * INV, fz = (z - MINZ) * INV;
  if (fx < 0) fx = 0; else if (fx > NX - 1.0001) fx = NX - 1.0001;
  if (fz < 0) fz = 0; else if (fz > NZ - 1.0001) fz = NZ - 1.0001;
  const ix = fx | 0, iz = fz | 0, tx2 = fx - ix, tz2 = fz - iz, i = iz * NX + ix;
  const a = H[i], b = H[i + 1], c = H[i + NX], d = H[i + NX + 1];
  const top = a + (b - a) * tx2;
  return top + (c + (d - c) * tx2 - top) * tz2;
}
// nearest grid node (unified index)
function cellIdx(x, z) {
  const tx = (x - MINX) * FTI, tz = (z - MINZ) * FTI;
  if (tx >= 0 && tz >= 0 && tx < NT && tz < NT) {
    const ti = tx | 0, tj = tz | 0, t = TILE[tj * NT + ti];
    if (t >= 0) { const li = clamp(Math.round((tx - ti) * FTN), 0, FTN), lj = clamp(Math.round((tz - tj) * FTN), 0, FTN); return NC + t * FTS + lj * FTV + li; }
  }
  const i = clamp(Math.round((x - MINX) * INV), 0, NX - 1), j = clamp(Math.round((z - MINZ) * INV), 0, NZ - 1); return j * NX + i;
}
// visit every live node (coarse nodes not covered by fine tiles, then fine nodes) inside a box: fn(index, x, z)
function forBox(x0, z0, x1, z1, fn) {
  const i0 = Math.max(0, Math.ceil((x0 - MINX) * INV)), i1 = Math.min(NX - 1, Math.floor((x1 - MINX) * INV));
  const j0 = Math.max(0, Math.ceil((z0 - MINZ) * INV)), j1 = Math.min(NZ - 1, Math.floor((z1 - MINZ) * INV));
  for (let j = j0; j <= j1; j++) { const z = MINZ + j * CELL, row = j * NX; for (let i = i0; i <= i1; i++) { const c = row + i; if (COV[c]) continue; fn(c, MINX + i * CELL, z); } }
  if (!NFT) return;
  const ti0 = Math.max(0, Math.floor((x0 - MINX) * FTI)), ti1 = Math.min(NT - 1, Math.floor((x1 - MINX) * FTI));
  const tj0 = Math.max(0, Math.floor((z0 - MINZ) * FTI)), tj1 = Math.min(NT - 1, Math.floor((z1 - MINZ) * FTI));
  for (let tj = tj0; tj <= tj1; tj++) for (let ti = ti0; ti <= ti1; ti++) {
    const t = TILE[tj * NT + ti]; if (t < 0) continue;
    const bx = MINX + ti * FT, bz = MINZ + tj * FT, base = NC + t * FTS;
    const a0 = Math.max(0, Math.ceil((x0 - bx) / FC)), a1 = Math.min(FTN, Math.floor((x1 - bx) / FC));
    const b0 = Math.max(0, Math.ceil((z0 - bz) / FC)), b1 = Math.min(FTN, Math.floor((z1 - bz) / FC));
    for (let lj = b0; lj <= b1; lj++) { const z = bz + lj * FC, row = base + lj * FTV; for (let li = a0; li <= a1; li++) fn(row + li, bx + li * FC, z); }
  }
}
function forAll(fn) { forBox(MINX, MINZ, MAXX, MAXZ, fn); }
// mark fine tiles touched by a disc (call before allocate)
function markDisc(x, z, r) {
  const ti0 = Math.max(0, Math.floor((x - r - MINX) * FTI)), ti1 = Math.min(NT - 1, Math.floor((x + r - MINX) * FTI));
  const tj0 = Math.max(0, Math.floor((z - r - MINZ) * FTI)), tj1 = Math.min(NT - 1, Math.floor((z + r - MINZ) * FTI));
  for (let tj = tj0; tj <= tj1; tj++) for (let ti = ti0; ti <= ti1; ti++) {
    const cx = clamp(x, MINX + ti * FT, MINX + (ti + 1) * FT), cz = clamp(z, MINZ + tj * FT, MINZ + (tj + 1) * FT);
    if ((cx - x) * (cx - x) + (cz - z) * (cz - z) <= r * r) TILE[tj * NT + ti] = 0x7fffffff;
  }
}
function markSeg(ax, az, bx, bz, r) { const n = Math.max(1, Math.ceil(hyp(bx - ax, bz - az) / (FT * 0.5))); for (let k = 0; k <= n; k++) markDisc(lerp(ax, bx, k / n), lerp(az, bz, k / n), r); }
function allocGrid() {
  let n = 0; for (let k = 0; k < TILE.length; k++) if (TILE[k] !== -1) TILE[k] = n++; else TILE[k] = -1;
  NFT = n; N = NC + NFT * FTS;
  FTX = new Int16Array(NFT); FTZ = new Int16Array(NFT);
  for (let k = 0; k < TILE.length; k++) if (TILE[k] >= 0) { FTX[TILE[k]] = k % NT; FTZ[TILE[k]] = (k / NT) | 0; }
  COV = new Uint8Array(NC);
  const fine = (ti, tj) => ti >= 0 && tj >= 0 && ti < NT && tj < NT && TILE[tj * NT + ti] >= 0;
  for (let j = 0; j < NZ; j++) for (let i = 0; i < NX; i++) {
    const ti = Math.min(NT - 1, (i / CPT) | 0), tj = Math.min(NT - 1, (j / CPT) | 0);
    if (!fine(ti, tj)) continue;
    let all = true;
    if (i % CPT === 0 && i > 0 && !fine(ti - 1, tj)) all = false;
    if (j % CPT === 0 && j > 0 && !fine(ti, tj - 1)) all = false;
    if (i % CPT === 0 && j % CPT === 0 && i > 0 && j > 0 && !fine(ti - 1, tj - 1)) all = false;
    if (i === NX - 1 || j === NZ - 1) all = false;
    if (all) COV[j * NX + i] = 1;
  }
}
// after sculpting: make fine and coarse agree (shared nodes averaged, fine edges against coarse tiles made linear)
function syncGrid() {
  if (!NFT) return;
  const acc = new Float32Array(NC), cnt = new Uint8Array(NC);
  for (let t = 0; t < NFT; t++) {
    const base = NC + t * FTS, ci0 = FTX[t] * CPT, cj0 = FTZ[t] * CPT;
    for (let lj = 0; lj <= FTN; lj += 2) for (let li = 0; li <= FTN; li += 2) {
      const c = (cj0 + lj / 2) * NX + ci0 + li / 2, f = base + lj * FTV + li;
      if (!cnt[c]) { SURF[c] = SURF[f]; TW[c] = TW[f]; CLR[c] = CLR[f]; } else { TW[c] = Math.max(TW[c], TW[f]); CLR[c] = Math.min(CLR[c], CLR[f]); }
      acc[c] += H[f]; cnt[c]++;
    }
  }
  for (let c = 0; c < NC; c++) if (cnt[c]) H[c] = acc[c] / cnt[c];
  const fine = (ti, tj) => ti >= 0 && tj >= 0 && ti < NT && tj < NT ? TILE[tj * NT + ti] : -1;
  for (let t = 0; t < NFT; t++) {
    const base = NC + t * FTS, ci0 = FTX[t] * CPT, cj0 = FTZ[t] * CPT;
    for (let lj = 0; lj <= FTN; lj += 2) for (let li = 0; li <= FTN; li += 2) H[base + lj * FTV + li] = H[(cj0 + lj / 2) * NX + ci0 + li / 2];
  }
  // odd nodes on tile edges
  for (let t = 0; t < NFT; t++) {
    const base = NC + t * FTS, ti = FTX[t], tj = FTZ[t];
    for (const [dti, dtj, fli, flj, alongZ] of [[1, 0, FTN, -1, 1], [-1, 0, 0, -1, 1], [0, 1, -1, FTN, 0], [0, -1, -1, 0, 0]]) {
      const nb = fine(ti + dti, tj + dtj);
      for (let k = 1; k < FTN; k += 2) {
        const li = alongZ ? fli : k, lj = alongZ ? k : flj, f = base + lj * FTV + li;
        if (nb >= 0 && nb > t) {
          const oli = alongZ ? (fli === FTN ? 0 : FTN) : k, olj = alongZ ? k : (flj === FTN ? 0 : FTN), g = NC + nb * FTS + olj * FTV + oli;
          const v = (H[f] + H[g]) * 0.5; H[f] = H[g] = v;
        } else if (nb < 0) {
          const pa = alongZ ? f - FTV : f - 1, pb = alongZ ? f + FTV : f + 1; H[f] = (H[pa] + H[pb]) * 0.5;
        }
      }
    }
  }
}

// ------------------------------------------------------------------ districts (faces of the cone + sub-areas)
// az: centre azimuth of the face (deg), r0..r1: radial band, w: half-width in degrees for the sub-areas.
// x/z/r for the contract are derived.
const DISTRICTS = [
  { id: 'summit', name: 'Thunderhead Peak', az: 0, r0: -720, r1: -330, color: '#A9BCD8', tag: 'Start deck, weather station, the Thunder Mast, gondola top' },
  { id: 'crown', name: 'The Crown', az: 24, r0: -330, r1: 330, ring: true, color: '#8FD3EE', sub: true, w: 0, tag: 'The summit glacier: seracs, crevasses, ice arches and bare blue ice on every side' },
  { id: 'mach', name: 'Mach Alley', az: 161, r0: 330, r1: 3000, color: '#FF2E3B', sub: true, w: 8, tag: 'Dead straight, 46 m wide and stupidly fast, with the Sound Barrier at the end' },
  { id: 'bonk', name: 'Bonk City', az: 71, r0: 1480, r1: 3050, color: '#FF6FA8', sub: true, w: 10, tag: 'A plywood city built for tricks: pro jump line, jib alley, a giant superpipe and the Skyscraper' },
  { id: 'frostland', name: 'Frostland', az: 300, r0: 1180, r1: 3050, color: '#B98AE0', sub: true, w: 9, tag: 'Abandoned theme park: grind the rollercoaster, ride under the loops, mind the clowns' },
  { id: 'boneyard', name: 'The Boneyard', az: 210, r0: 1150, r1: 3050, color: '#C9B48A', sub: true, w: 8, tag: 'Something very big died here: ride through its ribs and out of its mouth' },
  { id: 'aurora', name: 'Aurora Gully', az: 336, r0: 600, r1: 2700, color: '#4FD6B0', sub: true, w: 6.5, tag: 'A natural halfpipe lined with glowing crystals' },
  { id: 'cloudnine', name: 'Cloud Nine', az: 356, r0: 560, r1: 1700, color: '#F2C230', sub: true, w: 14, tag: 'Big-air country: the Cloud Nine and Halo Gap megas on the north shoulder' },
  { id: 'park', name: 'The Yard', az: 4, r0: 1720, r1: 2760, color: '#C8372D', tag: 'Terrain park: jump line, rail garden, superpipe, The Cannon mega kicker, the Sky Wheel' },
  { id: 'village', name: 'Alpenglow Village', az: 50, r0: 960, r1: 2000, color: '#B8743F', tag: 'Alpine village streets, rooftop gaps, the chapel square' },
  { id: 'glacier', name: 'Skyfall Glacier', az: 82, r0: 300, r1: 1150, color: '#BFE6F2', sub: true, w: 16, tag: 'Blue ice, seracs and crevasse gaps under the summit' },
  { id: 'canyon', name: 'Slush Gulch', az: 95, r0: 1150, r1: 3000, color: '#E07B39', tag: 'Dirt canyon, rock arches, the Slush Dam spillway jump' },
  { id: 'quarry', name: 'Ironside Quarry', az: 119, r0: 2150, r1: 3150, color: '#8E7A6A', sub: true, w: 10, tag: 'Stepped quarry terraces, ledge drops, ore carts and the tipple bridge' },
  { id: 'array', name: 'Big Ear Array', az: 140, r0: 660, r1: 2500, color: '#4E8F8C', tag: 'Giant listening dishes on Signal Ridge, the observatory, The Big Ear' },
  { id: 'cliffs', name: 'Razorback Cliffs', az: 186, r0: 540, r1: 2800, color: '#7E8FB8', tag: 'Cliff bands, twin couloirs, the Razorback mega kicker' },
  { id: 'forest', name: 'Pinecrest Woods', az: 230, r0: 1040, r1: 2900, color: '#2F6B4F', tag: 'Tight glades, the timber railway trestle, the Lantern Tree' },
  { id: 'turbines', name: 'Turbine Ridge', az: 252, r0: 700, r1: 2900, color: '#9FB3C8', sub: true, w: 7, tag: 'Wind turbines along the west spur, the Turbine Launch' },
  { id: 'suburb', name: 'Cul-de-Sac Hills', az: 278, r0: 1800, r1: 3000, color: '#D9A933', tag: 'Rolling streets, lawns and pools, the downed Skyhook blimp' },
  { id: 'bowl', name: 'Icicle Bowl', az: 322, r0: 540, r1: 2300, color: '#6FB3D9', tag: 'Huge icy bowl, frozen falls, the Ice Cave slot' },
  { id: 'lake', name: 'Frostbite Lake', az: 322, r0: 2720, r1: 3560, color: '#BFE6F2', tag: 'Frozen lake, ice-fishing shacks, the Lake Lamp lighthouse' },
  { id: 'base', name: 'Bottom Town', az: 2, r0: 2760, r1: 3600, color: '#E3A93B', tag: 'Lodge, finish arena, grandstands, fireworks, gondola base' },
];
for (const d of DISTRICTS) {
  const rm = d.id === 'summit' ? -UP : (d.r0 + d.r1) / 2, [x, z] = pol(d.az, rm);
  d.x = Math.round(x); d.z = Math.round(z);
  d.r = d.id === 'summit' ? d.r1 + UP : Math.round(d.sub ? Math.max((d.r1 - d.r0) / 2, (rm + UP) * d.w * D2R) : Math.max((d.r1 - d.r0) / 2, (rm + UP) * 0.36));
}
const DBYID = {}; for (const d of DISTRICTS) DBYID[d.id] = d;
const FACES = DISTRICTS.filter(d => !d.sub && !/summit|base|lake/.test(d.id));
const SUBS = DISTRICTS.filter(d => d.sub);
function districtAt(x, z) {
  const r = rOf(x, z); if (r > CLIP_R - UP) return null;
  if (r < DBYID.summit.r1) return DBYID.summit;
  if (r < DBYID.crown.r1) return DBYID.crown;
  const a = azOf(x, z);
  if (r > 2760) {
    if (Math.abs(adiff(a, 2)) < 15) return DBYID.base;
    if (Math.abs(adiff(a, 320)) < 14) return DBYID.lake;
  }
  for (const d of SUBS) if (!d.ring && r >= d.r0 && r <= d.r1 && Math.abs(adiff(a, d.az)) < d.w) return d;
  let best = null, bd = 1e9;
  for (const d of FACES) { const k = Math.abs(adiff(a, d.az)); if (k < bd) { bd = k; best = d; } }
  return best;
}

// ------------------------------------------------------------------ paths
function cr(p0, p1, p2, p3, t) { return 0.5 * (2 * p1 + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t * t + (-p0 + 3 * p1 - 3 * p2 + p3) * t * t * t); }
// pts: [[x, z, e0, e1 ...]] ; defs: default values for extras; closed: loop
function mkPath(pts, step, defs, closed) {
  defs = defs || [];
  const X = [], Z = [], E = defs.map(() => []);
  const ex = (p, k) => (p[2 + k] != null ? p[2 + k] : defs[k]);
  const m = pts.length, segs = closed ? m : m - 1;
  const G = i => closed ? pts[((i % m) + m) % m] : pts[clamp(i, 0, m - 1)];
  for (let i = 0; i < segs; i++) {
    const p0 = G(i - 1), p1 = G(i), p2 = G(i + 1), p3 = G(i + 2);
    const len = hyp(p2[0] - p1[0], p2[1] - p1[1]), n = Math.max(1, Math.ceil(len / step));
    for (let k = 0; k < n; k++) {
      const t = k / n;
      X.push(cr(p0[0], p1[0], p2[0], p3[0], t)); Z.push(cr(p0[1], p1[1], p2[1], p3[1], t));
      for (let e = 0; e < defs.length; e++) E[e].push(lerp(ex(p1, e), ex(p2, e), t));
    }
  }
  const L = closed ? pts[0] : pts[m - 1]; X.push(L[0]); Z.push(L[1]); for (let e = 0; e < defs.length; e++) E[e].push(ex(L, e));
  const n = X.length, S = new Float32Array(n), DX = new Float32Array(n), DZ = new Float32Array(n);
  for (let i = 1; i < n; i++) S[i] = S[i - 1] + hyp(X[i] - X[i - 1], Z[i] - Z[i - 1]);
  for (let i = 0; i < n; i++) {
    let a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1);
    if (closed && i === 0) a = n - 2; if (closed && i === n - 1) b = 1;
    let dx = X[b] - X[a], dz = Z[b] - Z[a]; const l = hyp(dx, dz) || 1; DX[i] = dx / l; DZ[i] = dz / l;
  }
  return { X, Z, E, S, DX, DZ, n, len: S[n - 1], pts, closed: !!closed };
}
function pathAt(P, s) {
  s = clamp(s, 0, P.len);
  let lo = 0, hi = P.n - 1;
  while (hi - lo > 1) { const m = (lo + hi) >> 1; if (P.S[m] <= s) lo = m; else hi = m; }
  const t = (s - P.S[lo]) / Math.max(1e-6, P.S[hi] - P.S[lo]);
  const dx = lerp(P.DX[lo], P.DX[hi], t), dz = lerp(P.DZ[lo], P.DZ[hi], t), l = hyp(dx, dz) || 1;
  return { x: lerp(P.X[lo], P.X[hi], t), z: lerp(P.Z[lo], P.Z[hi], t), dx: dx / l, dz: dz / l, hd: Math.atan2(dx, dz), i: lo, s,
    w: P.E[0] ? lerp(P.E[0][lo], P.E[0][hi], t) : 0 };
}
function nearestS(P, x, z) { let bs = 0, bd = 1e18; for (let i = 0; i < P.n; i++) { const d = (P.X[i] - x) ** 2 + (P.Z[i] - z) ** 2; if (d < bd) { bd = d; bs = P.S[i]; } } return { s: bs, d: Math.sqrt(bd) }; }
// first point on a path at radius r from the summit (radial trails run outward)
function sAtR(P, r) { for (let i = 1; i < P.n; i++) { const r1 = rOf(P.X[i], P.Z[i]); if (r1 >= r) { const r0 = rOf(P.X[i - 1], P.Z[i - 1]); const t = (r - r0) / Math.max(1e-6, r1 - r0); return lerp(P.S[i - 1], P.S[i], clamp(t, 0, 1)); } } return P.len; }
function atR(P, r) { return pathAt(P, sAtR(P, r)); }
function atPol(P, a, r) { const [x, z] = pol(a, r); return pathAt(P, nearestS(P, x, z).s); }
function smooth1(arr, S, radius, closed) {
  if (radius <= 0) return Float32Array.from(arr);
  const n = arr.length, step = Math.max(1, S[n - 1] / Math.max(1, n - 1)), r = Math.max(1, Math.round(radius / step / 2));
  let a = Float32Array.from(arr);
  for (let pass = 0; pass < 2; pass++) {
    const b = new Float32Array(n);
    if (closed) { const m = n - 1; for (let i = 0; i < n; i++) { let s = 0; for (let k = -r; k <= r; k++) s += a[((i + k) % m + m) % m]; b[i] = s / (2 * r + 1); } }
    else { // running sum
      let s = 0, c = 0, lo = 0, hi = -1;
      for (let i = 0; i < n; i++) {
        const nl = Math.max(0, i - r), nh = Math.min(n - 1, i + r);
        while (hi < nh) { hi++; s += a[hi]; c++; }
        while (lo < nl) { s -= a[lo]; lo++; c--; }
        b[i] = s / c;
      }
    }
    a = b;
  }
  return a;
}
// limit convex (crest) curvature of a profile so riders stay glued at speed: radius >= R metres.
// Exact and O(n): g = lower convex hull of (h + s^2 / 2R) minus s^2 / 2R, the highest profile <= h whose crests are
// no sharper than R. Lowers crest points only (cuts the crest), never raises the trail.
function limitCrests(h, S, R) {
  const n = h.length; if (n < 3) return h;
  const k = 1 / (2 * R), F = new Float64Array(n), hull = new Int32Array(n); let m = 0;
  for (let i = 0; i < n; i++) F[i] = h[i] + S[i] * S[i] * k;
  for (let i = 0; i < n; i++) {
    while (m >= 2) { const a = hull[m - 2], b = hull[m - 1]; if ((F[b] - F[a]) * (S[i] - S[a]) >= (F[i] - F[a]) * (S[b] - S[a])) m--; else break; }
    hull[m++] = i;
  }
  for (let q = 0; q < m - 1; q++) {
    const a = hull[q], b = hull[q + 1], d = S[b] - S[a] || 1;
    for (let i = a; i <= b; i++) { const v = F[a] + (F[b] - F[a]) * (S[i] - S[a]) / d - S[i] * S[i] * k; if (v < h[i]) h[i] = v; }
  }
  return h;
}

// ------------------------------------------------------------------ the cone: radial profile + spurs
const PROF = monotone([[-720, 2446], [-628, 2440], [-530, 2402], [-400, 2320], [-200, 2190], [0, 2068], [160, 1972], [300, 1885], [440, 1762], [600, 1634], [900, 1441], [1200, 1256], [1600, 1012], [2000, 779], [2400, 551], [2760, 339], [2960, 206], [3120, 124], [3280, 84], [3440, 78], [3570, 106], [3700, 189], [3840, 306], [4000, 411], [4600, 546]]);
// spurs radiating from the summit between the faces: [azimuth, amplitude, width, fade-out radius, saddles [[r, depthFrac, width]]]
const SPURS = [
  [26, 58, 126, 2500, []],
  [72, 78, 144, 2600, [[1470, 0.75, 140]]],
  [116, 58, 126, 2400, [[1560, 0.8, 140]]],
  [140, 108, 216, 2600, [[1550, 0.97, 190]]],     // Signal Ridge (the Big Ear Array spur)
  [164, 68, 126, 2500, [[1680, 0.8, 140]]],
  [208, 78, 144, 2600, [[2210, 0.8, 160]]],
  [252, 84, 150, 2800, [[1840, 0.7, 150]]],       // Turbine Ridge
  [298, 98, 162, 2700, [[1920, 0.8, 160]]],       // Icicle Bowl west wall
  [344, 88, 162, 2600, [[2060, 0.55, 170]]],      // Halo spur (Icicle Bowl east wall, Cloud Nine)
];
function baseH(x, z) {
  const r = rOf(x, z), a = azOf(x, z);
  // slightly out-of-round cone so the faces differ in length and pitch
  const rr = (r + UP) * (1 + 0.03 * Math.sin((2 * a + 40) * D2R) + 0.026 * Math.cos((3 * a + 110) * D2R)) - UP;
  let h = PROF(rr);
  const rise = ss(140, 640, r);
  for (let k = 0; k < SPURS.length; k++) {
    const sp = SPURS[k], dA = Math.abs(adiff(a, sp[0])); if (dA > 40) continue;
    const d = dA * D2R * (r + UP), w = sp[2] * 1.25 * (0.55 + 0.45 * ss(300, 1800, r));
    if (d > w * 2.2) continue;
    let amp = sp[1] * rise * (1 - ss(sp[3] - 900, sp[3], r));
    for (const [sr, sd, sw] of sp[4]) amp *= 1 - sd * Math.exp(-(((r - sr) / sw) ** 2));
    const q = d / w, crest = Math.exp(-q * 1.9);
    h += amp * (0.55 * crest + 0.45 * Math.exp(-q * q * 1.6));
    // rocky teeth along the upper crests
    if (r < 1800 && crest > 0.3) { const n = 1 - Math.abs(vnoise(x / 60, z / 60, 51 + k)); h += amp * 0.28 * (crest - 0.3) * (n * n * 2 - 0.6) * (1 - ss(1000, 1800, r)); }
  }
  // rim hills beyond the valley ring rise into forested foothills, with authored lumps
  if (r > 3400) h += ss(3400, 3800, r) * (70 * Math.sin((a * 5 + 30) * D2R) * Math.sin((a * 3 + 70) * D2R) + 40 * Math.sin((a * 11 + 10) * D2R));
  return h;
}

// sculpt features applied after the macro profile
const bench = (a, r, dr, dt, tilt, edge, extra) => Object.assign({ t: 'bench', a, r, dr, dt, tilt, edge: Math.max(0.75, edge || 0) }, extra || {});
const MACRO = [
  // Thunderhead Peak: rocky horns in the gaps between the drop-ins
  { t: 'peak', p: [91, 222 - UP], r: 96, h: 92, arms: 3, phase: 0.4, crag: 0.45 },
  { t: 'peak', p: [135, 216 - UP], r: 104, h: 104, arms: 3, phase: 1.9, crag: 0.45 },
  { t: 'peak', p: [316, 214 - UP], r: 78, h: 70, arms: 3, phase: 2.6, crag: 0.45 },
  { t: 'peak', p: [172, 236 - UP], r: 54, h: 50, arms: 3, phase: 0.9, crag: 0.5 },
  { t: 'peak', p: [257, 226 - UP], r: 58, h: 54, arms: 3, phase: 2.2, crag: 0.5 },
  { t: 'peak', p: [24, 236 - UP], r: 52, h: 46, arms: 3, phase: 1.4, crag: 0.5 },
  // the Crown: nunataks (rock teeth) breaking through the glacier
  { t: 'peak', p: [91, 60], r: 120, h: 84, arms: 3, phase: 0.2, crag: 0.5 }, { t: 'peak', p: [135, -60], r: 130, h: 96, arms: 4, phase: 1.2, crag: 0.5 },
  { t: 'peak', p: [36, -20], r: 110, h: 70, arms: 3, phase: 2.2, crag: 0.5 }, { t: 'peak', p: [235, 90], r: 86, h: 58, arms: 3, phase: 0.7, crag: 0.5 },
  { t: 'peak', p: [257, 30], r: 90, h: 64, arms: 3, phase: 1.7, crag: 0.5 }, { t: 'peak', p: [316, 40], r: 118, h: 78, arms: 4, phase: 2.7, crag: 0.5 }, { t: 'peak', p: [172, 90], r: 100, h: 66, arms: 3, phase: 0.3, crag: 0.5 },
  { t: 'peak', p: [208, 860], r: 230, h: 76, arms: 4, phase: 1.1, crag: 0.3, name: 'Static Spire' },
  { t: 'peak', p: [104, 520], r: 150, h: 50, arms: 4, phase: 2.9, crag: 0.35, name: 'Serac Knob' },
  // Skyfall Glacier: a broad, smooth ice apron under the summit
  bench(84, 760, 300, 280, 0.5, 0.65),
  // The Yard bench (terrain park) and the Cloud Nine shoulder
  bench(0, 2200, 350, 660, 0.2, 0.55),
  bench(350, 1250, 260, 200, 0.42, 0.6),
  // Alpenglow Village bench
  bench(50, 1400, 300, 480, 0.26, 0.5),
  // Signal Ridge crest (dish field) + observatory knoll
  bench(140, 1460, 500, 200, 0.36, 0.45),
  { t: 'bump', p: [136, 860], rx: 100, rz: 100, h: 18 },
  // Ironside Quarry: three stepped terraces
  bench(119, 2340, 80, 260, 0.12, 0.62), bench(119, 2600, 80, 290, 0.12, 0.62), bench(119, 2860, 80, 320, 0.12, 0.62),
  // Razorback Cliffs: two stacked benches (cliff bands below them)
  bench(186, 1120, 150, 380, 0.26, 0.5),
  bench(186, 1760, 160, 460, 0.24, 0.5),
  // Pinecrest Woods glade bench
  bench(230, 1920, 260, 480, 0.32, 0.5),
  // Cul-de-Sac Hills: broad low bench with long rolling cross-ridges
  bench(276, 2500, 460, 560, 0.17, 0.5),
  // Bonk City: one long, even bench so the jump line has a steady pitch
  bench(71, 2200, 640, 420, 0.42, 0.45),
  { t: 'arcridge', a0: 258, a1: 296, r: 2370, w: 70, h: 8 }, { t: 'arcridge', a0: 258, a1: 296, r: 2630, w: 70, h: 9 },
  { t: 'bump', p: [290, 2380], rx: 140, rz: 140, h: 24 },                 // Blimp Hill
  // Icicle Bowl: a big cirque under the summit
  { t: 'bowl', a: 322, r: 1040, dr: 500, dt: 460, d: 100, rim: 40 },
  { t: 'bump', p: [314, 580], rx: 140, rz: 120, h: 44 },                  // headwall above the frozen falls
  // Bottom Town flats and the valley hamlets
  bench(2, 3200, 220, 560, 0.03, 0.45),
  bench(98, 3220, 140, 280, 0.04, 0.5), bench(150, 3230, 140, 240, 0.04, 0.5), bench(236, 3220, 140, 280, 0.04, 0.5),
  // rim lumps so the valley edge is never a perfect circle
  { t: 'bump', p: [30, 3700], rx: 280, rz: 240, h: 90 }, { t: 'bump', p: [75, 3640], rx: 240, rz: 280, h: 70 }, { t: 'bump', p: [170, 3660], rx: 320, rz: 240, h: 100 },
  { t: 'bump', p: [215, 3720], rx: 260, rz: 300, h: 80 }, { t: 'bump', p: [258, 3680], rx: 300, rz: 240, h: 95 }, { t: 'bump', p: [345, 3720], rx: 240, rz: 280, h: 85 },
  { t: 'bump', p: [125, 3740], rx: 200, rz: 200, h: 60 }, { t: 'bump', p: [295, 3700], rx: 240, rz: 220, h: 70 },
];

// ------------------------------------------------------------------ authored trails (polar points [az, r, width?])
// crest: minimum convex radius (m) of the carved profile, so you only leave the ground off real lips
const polPts = list => list.map(p => { const [x, z] = pol(p[0], p[1]); return p.length > 2 ? [x, z, p[2]] : [x, z]; });
const TRAIL_DEFS = [
  { id: 'main', name: 'Grand Tour', difficulty: 1, width: 32, surf: 6, smooth: 70, bankK: 14, minSlope: 0.05, crest: 240, color: '#C8372D',
    from: 'summit', to: 'base', blurb: 'The groomed highway: off the deck, down Alpenglow Main Street, past The Yard to the Bottom Town finish.',
    pts: [[8, 112], [14, 280], [22, 440], [30, 600], [38, 760], [44, 900], [49, 1060], [48, 1200, 24], [47, 1320, 20], [46, 1460, 20], [46, 1580, 22], [43, 1720, 32], [36, 1860], [28, 1980], [20, 2100], [14, 2240], [11, 2400], [9, 2560], [6, 2700], [3, 2840], [1, 2980], [2, 3100], [2, 3180, 50]] },
  { id: 'skyline', name: 'Cloud Nine Line', difficulty: 3, width: 28, surf: 6, smooth: 50, bankK: 10, minSlope: 0.06, crest: 200, color: '#F2C230',
    from: 'summit', to: 'base', blurb: 'Big air all the way down: the Cloud Nine kicker on the shoulder, then The Cannon at the end of The Yard.',
    pts: [[-6, 112], [-10, 300], [-13, 500], [-15, 680], [-15, 940], [-15, 1160], [-14, 1400], [-12, 1640], [-9, 1860], [-7, 2080], [-6, 2280], [-6, 2500], [-5, 2720], [-3, 2920], [-1, 3080], [1, 3170]] },
  { id: 'halo', name: 'Halo Line', difficulty: 3, width: 26, surf: 6, smooth: 50, bankK: 10, minSlope: 0.06, crest: 200, color: '#FFE08A',
    from: 'summit', to: 'park', blurb: 'Straight down the north shoulder: the Halo Gap mega, then right into the top of The Yard.',
    pts: [[1, 112], [2, 320], [3, 560], [4, 800], [5, 1040], [5, 1260], [4, 1480], [3, 1680], [4, 1820]] },
  { id: 'park', name: 'Yard Line', difficulty: 2, width: 26, surf: 6, smooth: 36, bankK: 10, minSlope: 0.05, crest: 140, color: '#E58C76',
    from: 'park', to: 'base', blurb: 'The Yard jump line: four tabletops from small to extra large, then the rail garden.',
    pts: [[4, 1880], [3, 1980], [2, 2080], [1, 2180], [1, 2280], [2, 2380], [4, 2480], [5, 2580], [6, 2660]] },
  { id: 'rails', name: 'Rail Garden', difficulty: 1, width: 22, surf: 6, smooth: 36, bankK: 8, minSlope: 0.05, crest: 160, color: '#3E7CC4',
    from: 'park', to: 'base', blurb: 'A mellow lane of boxes, flat rails and a long kinked rail beside the jump line.',
    pts: [[10, 1900], [10, 2020], [10.5, 2140], [11, 2260], [11, 2380], [10, 2500], [9, 2620], [8, 2700]] },
  { id: 'rooftop', name: 'Chimney Sweep', difficulty: 2, width: 16, surf: 6, smooth: 26, bankK: 10, minSlope: 0.04, crest: 120, color: '#B8743F',
    from: 'village', to: 'park', blurb: 'Behind Main Street: house gaps over the alpine roofs and a long flat rail.',
    pts: [[57, 1080], [59, 1220], [60, 1360], [59, 1500], [57, 1640], [52, 1760], [44, 1850]] },
  { id: 'glacier', name: 'Skyfall Glacier', difficulty: 2, width: 26, surf: 2, smooth: 60, bankK: 12, minSlope: 0.06, crest: 200, color: '#6FB3D9',
    from: 'summit', to: 'canyon', blurb: 'Fast blue ice between the seracs, round the Serac Knob and down into the head of Slush Gulch.',
    pts: [[70, 112], [72, 300], [76, 480], [82, 640], [88, 780], [91, 900], [91, 1000], [90, 1060]] },
  { id: 'ridge', name: 'Signal Ridge', difficulty: 2, width: 28, surf: 6, smooth: 60, bankK: 12, minSlope: 0.05, crest: 220, color: '#4E8F8C',
    from: 'summit', to: 'base', blurb: 'Along the Big Ear Array crest between the giant dishes, then the Big Ear Launch off the end of the ridge.',
    pts: [[112, 112], [120, 320], [128, 540], [134, 740], [137, 940], [140, 1160], [141, 1360], [140, 1560], [140, 1760], [140, 1920], [139, 2120], [136, 2320], [130, 2520], [123, 2720], [116, 2920], [111, 3110]] },
  { id: 'gulch', name: 'Slush Gulch Rush', difficulty: 2, width: 22, surf: 3, smooth: 40, bankK: 16, minSlope: 0.04, crest: 160, color: '#E07B39',
    from: 'canyon', to: 'base', blurb: 'Dirt and slush down the canyon floor, under the arches, across the frozen reservoir and off the Slush Dam.',
    pts: [[90, 1060], [93, 1200], [95, 1360], [96, 1520], [95, 1720], [92, 1920], [93, 2120], [95, 2320], [96, 2500], [96, 2660], [96, 2840], [97, 3000], [98, 3130]] },
  { id: 'quarry', name: 'Quarry Line', difficulty: 2, width: 24, surf: 3, smooth: 50, bankK: 12, minSlope: 0.05, crest: 160, color: '#8E7A6A',
    from: 'array', to: 'base', blurb: 'Off the Sunside Traverse and down the stepped quarry: terrace hips, ledge drops and under the tipple bridge.',
    pts: [[116, 1620], [117, 1800], [118, 1980], [119, 2160], [120, 2340], [121, 2520], [120, 2700], [119, 2880], [118, 3040], [117, 3140]] },
  { id: 'pratfall', name: 'Razorback Freeride', difficulty: 3, width: 26, surf: 1, smooth: 36, bankK: 8, minSlope: 0.06, crest: 160, color: '#2B1B17',
    from: 'summit', to: 'base', blurb: 'Powder between the twin couloirs, the Razorback mega kicker, then the Knife Edge cliff drop.',
    pts: [[186, 112], [185, 300], [186, 520], [187, 740], [186, 940], [186, 1120], [186, 1300], [186, 1480], [185, 1680], [186, 1860], [187, 2040], [189, 2240], [192, 2480], [196, 2720], [200, 2920], [203, 3110]] },
  { id: 'tinsel', name: 'Pinecrest Glades', difficulty: 2, width: 16, surf: 0, smooth: 28, bankK: 12, minSlope: 0.04, crest: 140, color: '#3F7D5C',
    from: 'summit', to: 'base', blurb: 'Off the summit into tight glades, stump jumps, ducking under the timber railway trestle.',
    pts: [[224, 112, 28], [226, 320, 28], [229, 560, 26], [233, 800, 22], [235, 1040, 18], [233, 1240, 14], [229, 1440, 14], [231, 1640, 14], [236, 1840, 14], [234, 2040, 14], [229, 2240, 14], [231, 2440, 14], [235, 2640, 14], [237, 2860, 16], [238, 3100, 20]] },
  { id: 'turbine', name: 'Turbine Ridge', difficulty: 2, width: 26, surf: 6, smooth: 60, bankK: 12, minSlope: 0.05, crest: 220, color: '#9FB3C8',
    from: 'summit', to: 'base', blurb: 'Ride the spine of the west spur under the spinning wind turbines, then the Turbine Launch.',
    pts: [[246, 230], [249, 480], [251, 760], [252, 1040], [252, 1320], [252, 1600], [252.5, 1880], [253, 2160], [254, 2440], [255, 2720], [256, 2960], [256, 3140]] },
  { id: 'culdesac', name: 'Cul-de-Sac Cruise', difficulty: 1, width: 28, surf: 6, smooth: 60, bankK: 14, minSlope: 0.05, crest: 240, color: '#D9A933',
    from: 'summit', to: 'base', blurb: 'Long cruiser down the west face into the Hills: street gaps, picket fences, past the downed blimp.',
    pts: [[268, 112], [270, 320], [272, 560], [274, 800], [277, 1040], [279, 1280], [277, 1520], [274, 1760], [273, 1960], [275, 2160], [278, 2360], [277, 2560], [274, 2760], [272, 2960], [271, 3184]] },
  { id: 'chutes', name: 'Cornice Chutes', difficulty: 3, width: 20, surf: 1, smooth: 30, bankK: 8, minSlope: 0.08, crest: 120, color: '#7E8FB8',
    from: 'summit', to: 'bowl', blurb: 'Off the cornice, between the rock ribs, under the frozen falls into Icicle Bowl.',
    pts: [[300, 112], [299, 260], [297, 420], [298, 580], [303, 740], [309, 900], [315, 1040]] },
  { id: 'icicle', name: 'Icicle Plunge', difficulty: 2, width: 26, surf: 6, smooth: 64, bankK: 16, minSlope: 0.05, crest: 220, color: '#3E7CC4',
    from: 'summit', to: 'lake', blurb: 'Down the middle of Icicle Bowl, through the Ice Cave slot and out onto Frostbite Lake.',
    pts: [[332, 112], [328, 300], [324, 520], [320, 740], [318, 960], [321, 1180], [323, 1380], [322, 1540, 16], [320, 1700, 12], [320, 1840, 14], [322, 1980], [324, 2180], [322, 2400], [320, 2620], [319, 2800], [320, 2980], [320, 3140]] },
  // v15: five new top-to-bottom runs in the space between the old faces, and the three lanes of Bonk City
  { id: 'mach', name: 'Terminal Velocity', difficulty: 2, width: 46, surf: 6, smooth: 120, bankK: 10, minSlope: 0.14, crest: 460, color: '#FF2E3B',
    from: 'summit', to: 'base', blurb: 'The speed run: 46 metres wide, nearly straight, summit to valley, boost pads all the way to the Sound Barrier.',
    pts: [[158, 112], [159, 400], [161, 800], [163, 1200], [163, 1700], [161.5, 2200], [160.5, 2700], [160.5, 2960], [160.5, 3140]] },
  { id: 'strip', name: 'Uptown Express', difficulty: 2, width: 32, surf: 6, smooth: 70, bankK: 12, minSlope: 0.06, crest: 260, color: '#FF9AC4',
    from: 'summit', to: 'bonk', blurb: 'Fast groomer off the sunny side of the Crown straight into the top of Bonk City.',
    pts: [[56, 112], [57, 400], [60, 700], [65, 1000], [69, 1250], [70, 1500]] },
  { id: 'bonk', name: 'Bonk City Main', difficulty: 3, width: 34, surf: 6, smooth: 44, bankK: 10, minSlope: 0.06, crest: 160, color: '#FF6FA8',
    from: 'bonk', to: 'base', blurb: 'The pro line: five jumps that keep getting bigger, then the Skyscraper.',
    pts: [[70, 1510], [71, 1750], [71, 2000], [71, 2250], [71, 2500], [71, 2750], [71, 3000], [71, 3140]] },
  { id: 'bonkjib', name: 'Jib Alley', difficulty: 2, width: 24, surf: 6, smooth: 40, bankK: 8, minSlope: 0.06, crest: 160, color: '#22C7F0',
    from: 'bonk', to: 'base', blurb: 'Rails, boxes, buses and walls between the plywood blocks. Never stop grinding.',
    pts: [[71, 1560], [74, 1700], [75.5, 1880], [76, 2100], [76, 2350], [75.5, 2600], [74, 2800], [72, 2960]] },
  { id: 'bonkpipe', name: 'Pipeline', difficulty: 2, width: 22, surf: 6, smooth: 40, bankK: 8, minSlope: 0.06, crest: 200, color: '#5BE14A',
    from: 'bonk', to: 'base', blurb: 'Down the 460 metre Bonk Superpipe and back out onto the jump line.',
    pts: [[69.5, 1560], [67.5, 1690], [66.5, 1820], [66.5, 2000], [66.5, 2200], [66.5, 2340], [67.5, 2480], [70, 2640]] },
  { id: 'coaster', name: 'Frostland Express', difficulty: 2, width: 28, surf: 6, smooth: 60, bankK: 14, minSlope: 0.06, crest: 220, color: '#B98AE0',
    from: 'summit', to: 'base', blurb: 'Off the Crown and through the gates of Frostland, over, under and along the old rollercoaster.',
    pts: [[285, 112], [287, 350], [290, 600], [295, 850], [299, 1050], [301, 1300], [300, 1550], [299, 1800], [300, 2050], [301, 2300], [300, 2550], [299, 2800], [300, 3000], [301, 3130]] },
  { id: 'bones', name: 'Bone Run', difficulty: 2, width: 28, surf: 0, smooth: 56, bankK: 14, minSlope: 0.06, crest: 200, color: '#C9B48A',
    from: 'summit', to: 'base', blurb: 'Round the Static Spire, through the ribs, along the spine and out between the teeth.',
    pts: [[205, 112], [207, 350], [212, 620], [215, 860], [213, 1080], [210, 1350], [208.5, 1650], [209, 1950], [210, 2250], [209, 2550], [208.5, 2850], [209, 3120]] },
  { id: 'aurora', name: 'Aurora Gully', difficulty: 3, width: 24, surf: 2, smooth: 56, bankK: 14, minSlope: 0.06, crest: 200, color: '#4FD6B0',
    from: 'summit', to: 'base', blurb: 'A natural halfpipe on blue ice, wall to wall crystals. They glow at night.',
    pts: [[343, 112], [342, 350], [340, 600], [337, 850], [335, 1100], [335, 1350], [336, 1600], [336, 1850], [337, 2100], [338, 2350], [339, 2650], [340, 2900], [341, 3120]] },
  // linking traverses / cat-tracks
  { id: 'highroad', name: 'High Road', difficulty: 1, width: 20, surf: 6, smooth: 50, bankK: 10, minSlope: 0.02, crest: 120, color: '#FFFFFF', cat: true,
    from: 'village', to: 'array', blurb: 'High cat-track round the sunny shoulder: Alpenglow over the glacier foot to the top of the Big Ear Array.',
    pts: [[42, 860], [52, 900], [62, 930], [72, 950], [82, 960], [94, 960], [106, 950], [118, 930], [130, 900], [136, 880]] },
  { id: 'cloudroad', name: 'Cloud Road', difficulty: 1, width: 20, surf: 6, smooth: 50, bankK: 10, minSlope: 0.02, crest: 120, color: '#D8C6A3', cat: true,
    from: 'bowl', to: 'cliffs', blurb: 'High cat-track round the shady shoulder: Icicle Bowl rim over Turbine Ridge to the top of Razorback Cliffs.',
    pts: [[306, 1000], [296, 970], [286, 950], [276, 935], [264, 925], [252, 925], [240, 935], [228, 950], [216, 970], [204, 990], [194, 1000]] },
  { id: 'jester', name: 'Frost Link', difficulty: 1, width: 20, surf: 6, smooth: 50, bankK: 10, minSlope: 0.025, crest: 120, color: '#BFE6F2', cat: true,
    from: 'bowl', to: 'park', blurb: 'Cat-track from the Ice Cave exit under the Cloud Nine shoulder to the top of The Yard.',
    pts: [[328, 1880], [334, 1930], [341, 1975], [348, 2010], [355, 2040], [-1, 2070], [3, 2110]] },
  { id: 'eastcat', name: 'Sunside Traverse', difficulty: 1, width: 18, surf: 6, smooth: 50, bankK: 10, minSlope: 0.02, crest: 120, color: '#E8413C', cat: true,
    from: 'village', to: 'cliffs', blurb: 'Round the sunny side: Alpenglow across the head of Slush Gulch, over Signal Saddle through the dishes, to Razorback Cliffs.',
    pts: [[58, 1380], [68, 1436], [80, 1484], [92, 1520], [104, 1544], [116, 1560], [128, 1558], [140, 1550], [152, 1590], [164, 1680], [173, 1800], [178, 1900], [180, 2000]] },
  { id: 'westcat', name: 'Shadowside Traverse', difficulty: 1, width: 18, surf: 6, smooth: 50, bankK: 10, minSlope: 0.02, crest: 120, color: '#8E9B4A', cat: true,
    from: 'bowl', to: 'cliffs', blurb: 'Round the shady side: Icicle Bowl through the Hills, over Turbine Ridge and through the woods to the foot of the cliffs.',
    pts: [[324, 1936], [314, 1960], [304, 1984], [294, 2004], [282, 2020], [270, 2036], [258, 2064], [246, 2104], [234, 2144], [222, 2184], [210, 2220], [199, 2256], [191, 2290]] },
  { id: 'lowline', name: 'Lowline', difficulty: 1, width: 20, surf: 6, smooth: 50, bankK: 10, minSlope: 0.015, crest: 120, color: '#E3A93B', cat: true,
    from: 'park', to: 'canyon', blurb: 'Low cat-track from the bottom of The Yard past the lower village and the quarry rim to the Slush Dam.',
    pts: [[14, 2720], [24, 2700], [34, 2690], [44, 2690], [54, 2700], [64, 2720], [74, 2740], [84, 2770], [90, 2800], [95, 2860]] },
  { id: 'loop', name: 'Valley Loop', difficulty: 1, width: 26, surf: 6, smooth: 80, bankK: 8, crest: 160, color: '#F6F0E1', cat: true, closed: true,
    from: 'base', to: 'base', blurb: 'The ring road round the foot of the mountain: every base village, the dam outflow, the quarry gate and right across Frostbite Lake.',
    pts: [[0, 3200], [15, 3180], [30, 3170], [45, 3160], [60, 3170], [75, 3180], [90, 3200], [105, 3200], [120, 3184], [135, 3180], [150, 3200], [165, 3184], [180, 3170], [195, 3160], [210, 3170], [225, 3190], [240, 3200], [255, 3180], [270, 3160], [285, 3156], [300, 3144], [315, 3130], [330, 3140], [345, 3180]] },
];
// v15: every summit run starts on the new peak and drops across the Crown glacier before it meets its old line
for (const t of TRAIL_DEFS) if (t.from === 'summit' && t.pts[0][1] >= 0) {
  const [a, r0, w0] = t.pts[0], w = (w0 || t.width) + 6, sg = Math.round(a) % 2 ? 1 : -1;
  t.pts.unshift([a, r0 - UP, w], [a, -430, w], [a + sg * 1.5, -230, w], [a + sg, -40, w]);
}
for (const t of TRAIL_DEFS) t.xz = polPts(t.pts);

const ROAD_DEFS = [
  { id: 'main_st', name: 'Main Street', width: 20, onTrail: 'main', pts: [[48, 1200], [47, 1320], [46, 1460], [46, 1580]] },
  { id: 'larch', name: 'Larch Lane', width: 14, pts: [[38, 1384], [43, 1390], [49, 1395], [55, 1398], [61, 1396]] },
  { id: 'chapel_row', name: 'Chapel Row', width: 12, pts: [[40, 1170], [44, 1180], [52, 1186], [58, 1180], [63, 1166]] },
  { id: 'maple', name: 'Maple Avenue', width: 14, pts: [[264, 2240], [270, 2244], [277, 2248], [284, 2244], [291, 2236]] },
  { id: 'birch', name: 'Birch Court', width: 14, pts: [[265, 2500], [271, 2504], [278, 2508], [285, 2504], [291, 2496]] },
  { id: 'cedar', name: 'Cedar Place', width: 14, pts: [[266, 2770], [272, 2774], [278, 2776], [285, 2772], [291, 2764]] },
  { id: 'view_rd', name: 'Summit View Road', width: 12, pts: [[291, 2236], [292, 2370], [291, 2496], [291, 2630], [291, 2764]] },
  { id: 'haul_rd', name: 'Haul Road', width: 14, pts: [[124, 3150], [125, 3020], [126, 2880], [127, 2740], [127, 2600], [126, 2470], [125, 2360]] },
  { id: 'lodge_rd', name: 'Lodge Road', width: 14, pts: [[-16, 3330], [-8, 3344], [0, 3350], [8, 3348], [16, 3336]] },
];
for (const r of ROAD_DEFS) r.xz = polPts(r.pts);
const ROAD_PADS = [ // flattened circles [az, r, radius, surf, tilt]
  [47, 1396, 50, 4, 0.2],                             // Alpenglow plaza (tilted with the bench)
  [264, 2240, 24, 4], [265, 2500, 24, 4], [266, 2770, 24, 4],   // cul-de-sacs
  [13, 3304, 70, 4],                                  // parking lot
  [2, 3196, 90, 6],                                   // finish arena
  [0, -UP, 80, 6],                                    // summit start deck
  [40, 184 - UP, 24, 6], [30, 1600, 26, 4], [20, 3200, 28, 4], // gondola top / mid / base
  [312, 700, 22, 6], [316, 3100, 26, 4],              // west gondola top / base
  [136, 860, 36, 0],                                  // observatory knoll
  [98, 3224, 44, 4], [236, 3224, 40, 4], [150, 3230, 34, 4], [125, 3010, 46, 3], // hamlet squares, quarry yard
].map(([a, r, rad, surf, tilt]) => { const [x, z] = pol(a, r); return { x, z, r: rad, surf, tilt: tilt || 0 }; });

// canyons: [az, r, depth, floorWidth]
const CANYON_DEFS = [
  { id: 'gulch', name: 'Slush Gulch', wall: 34, minSlope: 0.04, surf: 3, pts: [[95, 1400, 0, 28], [96, 1540, 1, 30], [96, 1640, 24, 30], [95, 1740, 40, 32], [92, 1960, 52, 36], [93, 2160, 56, 36], [95, 2360, 50, 44], [96, 2520, 42, 64], [96, 2656, 36, 84]] },
  { id: 'iceslot', name: 'Ice Cave', wall: 10, minSlope: 0.08, surf: 2, pts: [[322, 1480, 0, 16], [321, 1580, 14, 14], [320, 1700, 18, 12], [320, 1810, 14, 14], [321, 1900, 0, 18]] },
  { id: 'couloirL', name: 'East Couloir', wall: 16, minSlope: 0.25, surf: 1, pts: [[170, 340, 0, 12], [171, 500, 16, 12], [172, 700, 18, 14], [173, 860, 10, 14], [174, 980, 0, 16]] },
  { id: 'couloirR', name: 'West Couloir', wall: 16, minSlope: 0.25, surf: 1, pts: [[202, 340, 0, 12], [201, 500, 16, 12], [200, 700, 18, 14], [199, 860, 10, 14], [198, 980, 0, 16]] },
  { id: 'creek', name: 'Creek Gully', wall: 16, minSlope: 0.06, surf: 0, pts: [[245, 1280, 0, 12], [244, 1520, 10, 14], [243, 1800, 12, 16], [245, 1980, 8, 14], [245, 2092, 0, 16]] },
  { id: 'crevA', name: 'Crevasse', wall: 5, minSlope: 0.01, surf: 2, contour: true, pts: [[66, 560, 0, 3], [68, 562, 9, 3], [71, 566, 11, 3], [73, 570, 0, 3]] },
  { id: 'crevB', name: 'Crevasse', wall: 5, minSlope: 0.01, surf: 2, contour: true, pts: [[94, 690, 0, 3], [96, 694, 10, 3], [99, 700, 12, 3], [102, 706, 0, 3]] },
  { id: 'crevC', name: 'Crevasse', wall: 5, minSlope: 0.01, surf: 2, contour: true, pts: [[76, 860, 0, 3], [78.5, 864, 10, 3], [81, 868, 0, 3]] },
];
CANYON_DEFS.push({ id: 'auroragully', name: 'Aurora Gully', of: 'aurora', wall: 30, minSlope: 0.06, surf: 2, pts: [[0, 1010, 0, 22], [0, 1160, 9, 24], [0, 1400, 15, 26], [0, 1680, 16, 26], [0, 1840, 7, 24], [0, 1930, 0, 24]] });
// the Crown: crevasses across the open ice between the runs (never across a run)
[[37, -230, 11], [35, 130, 8], [92, -190, 15], [91, 215, 9], [135, -210, 17], [136, 160, 15], [172, -90, 6], [172, 235, 6], [195, 60, 5], [215, 170, 4], [235, -120, 7], [257, -130, 7], [257, 190, 6], [276, 40, 5], [293, 170, 4], [316, -150, 11], [316, 200, 11], [24, 300, 6]].forEach(([a, r, h], i) =>
  CANYON_DEFS.push({ id: 'crown' + i, name: 'Crevasse', wall: 7, minSlope: 0.01, surf: 2, contour: true, crev: true, pts: [[a - h, r, 0, 4], [a - h * 0.55, r + 9, 12, 5], [a - h * 0.1, r - 6, 17, 6], [a + h * 0.45, r + 8, 13, 5], [a + h, r - 4, 0, 4]] }));
for (const c of CANYON_DEFS) c.xz = c.pts.map(p => { const [x, z] = pol(p[0], p[1]); return [x, z, p[2], p[3]]; });

function segDist(px, pz, ax, az, bx, bz) {
  const ex = bx - ax, ez = bz - az, l2 = ex * ex + ez * ez || 1;
  const t = clamp(((px - ax) * ex + (pz - az) * ez) / l2, 0, 1);
  return hyp(px - ax - ex * t, pz - az - ez * t);
}
// polar box helper: visit cells inside an annular sector (with margin)
function forSector(a, r, dr, dt, fn) {
  const R = r + dr, da = dt / Math.max(1, r + UP) / D2R * 1.05; let x0 = 1e9, z0 = 1e9, x1 = -1e9, z1 = -1e9;
  for (const rr of [Math.max(-UP, r - dr), r, r + dr]) for (let k = 0; k <= 8; k++) { const [x, z] = pol(a - da + 2 * da * k / 8, rr); x0 = Math.min(x0, x); z0 = Math.min(z0, z); x1 = Math.max(x1, x); z1 = Math.max(z1, z); }
  forBox(x0 - 8, z0 - 8, x1 + 8, z1 + 8, (c, x, z) => {
    const u = rOf(x, z) - r, v = adiff(azOf(x, z), a) * D2R * (r + UP);
    if (Math.abs(u) > dr || Math.abs(v) > dt) return; fn(c, x, z, u, v);
  });
  return R;
}
function applyMacro(f) {
  if (f.t === 'peak') {
    const [px, pz] = pol(f.p[0], f.p[1]), R = f.r, arms = f.arms || 4, ph = f.phase || 0, crag = f.crag != null ? f.crag : 0.25;
    forBox(px - R, pz - R, px + R, pz + R, (c, x, z) => {
      const dx = x - px, dz = z - pz, d = hyp(dx, dz) / R; if (d >= 1) return;
      const th = Math.atan2(dz, dx), arm = 1 + 0.38 * Math.cos(arms * th + ph) + 0.12 * Math.cos((arms * 2 + 1) * th + ph * 1.7);
      const rid = 1 - Math.abs(vnoise(x / 30, z / 30, 31));
      H[c] += f.h * Math.pow(1 - d, 1.35 + 0.5 * (1 - arm)) * (0.85 + 0.15 * arm) * (1 + crag * (rid * rid - 0.4));
    });
  } else if (f.t === 'bump') {
    const [px, pz] = pol(f.p[0], f.p[1]), R = Math.max(f.rx, f.rz);
    forBox(px - R, pz - R, px + R, pz + R, (c, x, z) => {
      const r = hyp((x - px) / f.rx, (z - pz) / f.rz); if (r < 1) H[c] += f.h * 0.5 * (1 + Math.cos(Math.PI * r));
    });
  } else if (f.t === 'bench') { // radial bench: flattened to a plane tilted outward, following the contour (polar frame)
    const [cx, cz] = pol(f.a, f.r), h0 = sampleH(cx, cz), e = f.edge, dt = f.dt * TK(f.r);
    forSector(f.a, f.r, f.dr, dt, (c, x, z, u, v) => {
      const q = hyp(u / f.dr, v / dt); if (q >= 1) return;
      const w = 1 - ss(1 - e, 1, q); H[c] = lerp(H[c], h0 - f.tilt * u, w);
    });
  } else if (f.t === 'bowl') {
    const dt = f.dt * TK(f.r);
    forSector(f.a, f.r, f.dr * 1.6, dt * 1.6, (c, x, z, u, v) => {
      const q = hyp(u / f.dr, v / dt);
      if (q < 1) H[c] -= f.d * (1 - q * q) * (1 - q * q);
      if (q < 1.6) H[c] += f.rim * Math.exp(-(((q - 1) / 0.22) ** 2)) * (u < f.dr * 0.35 ? 1 : 0.35);
    });
  } else if (f.t === 'arcridge') {
    const am = (f.a0 + f.a1) / 2, half = (f.a1 - f.a0) / 2 * D2R * (f.r + UP);
    forSector(am, f.r, f.w, half + 40, (c, x, z, u, v) => {
      const d = Math.abs(u); if (d >= f.w) return;
      const endF = ss(half + 40, half, Math.abs(v));
      H[c] += f.h * 0.5 * (1 + Math.cos(Math.PI * d / f.w)) * endF;
    });
  } else if (f.t === 'ridge') {
    const [ax, az] = f.a, [bx, bz] = f.b;
    forBox(Math.min(ax, bx) - f.w, Math.min(az, bz) - f.w, Math.max(ax, bx) + f.w, Math.max(az, bz) + f.w, (c, x, z) => {
      const d = segDist(x, z, ax, az, bx, bz); if (d < f.w) { let k = 0.5 * (1 + Math.cos(Math.PI * d / f.w)); if (f.p) k = Math.pow(k, 1 / f.p); H[c] += f.h * k; }
    });
  }
}

// ------------------------------------------------------------------ carving (trails / roads)
let BD, BS, BV; const TOUCH = [];
function rasterPath(P, R, stride) {
  TOUCH.length = 0; stride = stride || 3;
  for (let k0 = 0; k0 < P.n - 1; k0 += stride) {
    const k = k0, k1 = Math.min(P.n - 1, k0 + stride), sp = k1 - k0;
    const ax = P.X[k], az = P.Z[k], bx = P.X[k1], bz = P.Z[k1];
    const ex = bx - ax, ez = bz - az, l2 = ex * ex + ez * ez || 1e-6, rr = typeof R === 'function' ? R(k) : R, il = 1 / Math.sqrt(l2);
    forBox(Math.min(ax, bx) - rr, Math.min(az, bz) - rr, Math.max(ax, bx) + rr, Math.max(az, bz) + rr, (c, x, z) => {
      const t = clamp(((x - ax) * ex + (z - az) * ez) / l2, 0, 1), qx = x - ax - ex * t, qz = z - az - ez * t;
      const d = Math.sqrt(qx * qx + qz * qz);
      if (d > rr || d >= BD[c]) return;
      if (BD[c] === Infinity) TOUCH.push(c);
      BD[c] = d; BS[c] = k + t * sp;
      BV[c] = (ex * il) * (z - az) - (ez * il) * (x - ax);
    });
  }
}
function resetRaster() { for (let q = 0; q < TOUCH.length; q++) BD[TOUCH[q]] = Infinity; TOUCH.length = 0; }

function carve(P, o) {
  const n = P.n, W = P.E[0], C = new Uint8Array(n).fill(1);
  let hc = new Float32Array(n);
  for (let i = 0; i < n; i++) hc[i] = sampleH(P.X[i], P.Z[i]);
  if (o.noCarve) for (const [cx, cz, r] of o.noCarve) for (let i = 0; i < n; i++) if (hyp(P.X[i] - cx, P.Z[i] - cz) < r) C[i] = 0;
  for (let i = 0; i < n; i++) if (!C[i]) { // bridge over no-carve runs
    let a = i - 1; while (a >= 0 && !C[a]) a--; let b = i + 1; while (b < n && !C[b]) b++;
    if (a >= 0 && b < n) hc[i] = lerp(hc[a], hc[b], (P.S[i] - P.S[a]) / (P.S[b] - P.S[a]));
  }
  let hs = smooth1(hc, P.S, o.smooth, P.closed);
  if (o.minSlope != null && !P.closed) {
    for (let i = 1; i < n; i++) hs[i] = Math.min(hs[i], hs[i - 1] - o.minSlope * (P.S[i] - P.S[i - 1]));
    hs = smooth1(hs, P.S, 10);
    for (let i = 1; i < n; i++) hs[i] = Math.min(hs[i], hs[i - 1] - o.minSlope * 0.5 * (P.S[i] - P.S[i - 1]));
  }
  if (o.crest) hs = limitCrests(hs, P.S, o.crest);
  // banking from signed curvature
  let K = new Float32Array(n);
  for (let i = 1; i < n - 1; i++) { const c = P.DX[i - 1] * P.DZ[i + 1] - P.DZ[i - 1] * P.DX[i + 1]; K[i] = c / Math.max(1, P.S[i + 1] - P.S[i - 1]); }
  K = smooth1(K, P.S, 30);
  const bankK = o.bankK || 0, bankMax = o.bankMax || 0.28;
  const shK = o.shK != null ? o.shK : 0.7, shMin = o.shMin != null ? o.shMin : 10;
  const maxHalf = Math.max(...W) / 2;
  rasterPath(P, maxHalf + Math.max(shMin, maxHalf * shK) + 2);
  for (let q = 0; q < TOUCH.length; q++) {
    const c = TOUCH[q], d = BD[c], si = BS[c], k = si | 0, k2 = Math.min(k + 1, n - 1), t = si - k;
    const halfw = lerp(W[k], W[k2], t) / 2, sh = Math.max(shMin, halfw * shK);
    if (d > halfw + sh) continue;
    const carveHere = C[k] && C[k2];
    CLR[c] = Math.min(CLR[c], d - halfw);
    if (!carveHere) continue;
    const bank = -clamp(lerp(K[k], K[k2], t) * bankK, -bankMax, bankMax);
    const v = clamp(BV[c], -(halfw + 4), halfw + 4);
    const target = lerp(hs[k], hs[k2], t) + bank * v;
    const w = 1 - ss(halfw, halfw + sh, d);
    H[c] += (target - H[c]) * w;
    if (w > TW[c]) TW[c] = w;
    if (o.surf != null && w > 0.55) SURF[c] = o.surf;
  }
  resetRaster();
  P.hs = hs; P.C = C;
}

function carveCanyon(P, def) {
  const n = P.n, D = P.E[0], FW = P.E[1];
  let hc = new Float32Array(n);
  for (let i = 0; i < n; i++) hc[i] = sampleH(P.X[i], P.Z[i]);
  hc = smooth1(hc, P.S, 30);
  for (let i = 0; i < n; i++) hc[i] -= D[i];
  for (let i = n - 2; i >= 0; i--) hc[i] = Math.max(hc[i], hc[i + 1] + (def.minSlope || 0.03) * (P.S[i + 1] - P.S[i]));
  hc = smooth1(hc, P.S, 12);
  for (let i = n - 2; i >= 0; i--) hc[i] = Math.max(hc[i], hc[i + 1] + (def.minSlope || 0.03) * 0.7 * (P.S[i + 1] - P.S[i]));
  const wallW = def.wall, maxR = Math.max(...FW) / 2 + wallW + 4;
  rasterPath(P, maxR);
  for (let q = 0; q < TOUCH.length; q++) {
    const c = TOUCH[q], si = BS[c], k = si | 0, k2 = Math.min(k + 1, n - 1), t = si - k;
    const e = BD[c] - lerp(FW[k], FW[k2], t) / 2, dep = lerp(D[k], D[k2], t);
    if (dep < 0.5) continue;
    const target = lerp(hc[k], hc[k2], t) + (dep * 1.25 + 3) * ss(0, wallW, e);
    if (target < H[c]) {
      H[c] = target;
      if (e < wallW * 0.85 && def.surf != null) SURF[c] = def.surf;
      if (e < 0) TW[c] = Math.max(TW[c], 0.8);
    }
    if (e < 2) CLR[c] = Math.min(CLR[c], e - 2);
  }
  resetRaster();
  P.floor = hc;
}

// ------------------------------------------------------------------ set pieces sculpted after trails
// small/medium kickers: profile along local u (u = 0 at the lip), lateral v, added on top of the terrain
function kickProf(f, u) {
  const L = f.L, Hh = f.H;
  if (f.gap) {
    let y = 0;
    if (u >= -L && u <= 0) y = Hh * Math.pow((u + L) / L, 1.6);
    else if (u > 0 && u < 4) y = Hh * (1 - ss(0, 4, u));
    const G = f.gap, Hl = f.Hl || Hh;
    if (u > G - 8 && u <= G) y = Math.max(y, Hl * ss(G - 8, G, u));
    else if (u > G && u < G + f.land) y = Math.max(y, Hl * (1 - ss(G, G + f.land, u)));
    return y;
  }
  if (u < -L) return 0;
  if (u <= 0) return Hh * Math.pow((u + L) / L, 1.6);
  const T = f.T || 0;
  if (T === 0) { const bk = Math.max(6, Hh * 1.3); return u < bk ? Hh * (1 - ss(0, bk, u)) : 0; }
  if (u <= T) return Hh;
  if (u <= T + f.land) return Hh * (1 - ss(T, T + f.land, u));
  return 0;
}
function applyKicker(f) {
  const s = Math.sin(f.hd), co = Math.cos(f.hd), hw = f.w / 2;
  const reach = f.L + (f.gap ? f.gap + f.land : (f.T || 0) + (f.land || f.H * 1.3 + 6)) + 10, R = reach + hw + 10;
  forBox(f.x - R, f.z - R, f.x + R, f.z + R, (c, x, z) => {
    const dx = x - f.x, dz = z - f.z, u = dx * s + dz * co, v = dx * co - dz * s;
    if (u < -f.L - 2 || u > reach) return;
    const hwu = u > 2 ? hw + 4 : hw, av = Math.abs(v);
    if (av > hwu + 6) return;
    const wv = 1 - ss(hwu, hwu + 6, av), y = kickProf(f, u);
    if (y <= 0) return;
    H[c] += y * wv;
    if (wv > 0.5 && y > 0.15) { SURF[c] = f.surf != null ? f.surf : 6; CLR[c] = Math.min(CLR[c], -2); TW[c] = 1; }
  });
}
// MEGA kicker (v6): a hand-shaped big-air jump built into the mountain, sized for real gravity.
// approach eases from the natural slope to a moderate grade gA -> kicker (lip Hk, lip angle lipDeg above horizontal)
// -> a built-up table (grade gT) to the knuckle at G -> rounded knuckle -> landing (slope sL, length LL, chosen so it
// rejoins the natural slope) -> runout. u = 0 at the lip.
const MEGA_G = 11;  // design gravity (m/s^2) for the air-time numbers we publish
function megaProfile(f) {
  const s = Math.sin(f.hd), co = Math.cos(f.hd);
  const A = f.A, L = f.L, G = f.G, KN = f.KN || 12, BK = 3;
  const U1 = Math.ceil(G + KN / 2 + 140 + 80), n = A + U1 + 1, iu = u => clamp(Math.round(u + A), 0, n - 1);
  const T = new Float32Array(n);
  for (let i = 0; i < n; i++) { const u = i - A; T[i] = sampleH(f.x + s * u, f.z + co * u); }
  const Ts = smooth1(T, Float32Array.from({ length: n }, (_, i) => i), 30);
  const slopeOver = (u0, u1) => (Ts[iu(u0)] - Ts[iu(u1)]) / (u1 - u0);
  const g0 = clamp(slopeOver(-A, -A + 30), 0.03, 1.2);                       // natural slope where the run-in starts
  const gA = clamp(slopeOver(-L - 40, 0), f.gAmin != null ? f.gAmin : 0.15, f.gAmax || 0.46);
  const gNat = clamp(slopeOver(G, G + 90), 0.05, 0.9);                         // natural slope under the landing
  const gT = f.gT != null ? f.gT : clamp(gNat * 0.4, 0.06, 0.24);              // table grade
  const sL = clamp(Math.max(gNat + 0.12, f.sLmin || 0.5), 0.45, 0.76);
  let gS = g0;
  const slopeTo = (LL, u) => {
    if (u <= -A + 40) return lerp(g0, gS, ss(-A, -A + 40, u));
    if (u <= -L - 50) return gS;
    if (u <= -L - 10) return lerp(gS, gA, ss(-L - 50, -L - 10, u));
    if (u <= 0) return gA;
    if (u <= G - KN / 2) return gT;
    if (u <= G + KN / 2) return lerp(gT, sL, ss(G - KN / 2, G + KN / 2, u));
    if (u <= G + KN / 2 + LL) return sL;
    return lerp(sL, gNat, ss(G + KN / 2 + LL, G + KN / 2 + LL + 40, u));
  };
  // run-in: start on the natural snow, end with the lip base on the natural snow (cut or fill only in between)
  { let lo = 0, hi = 0.9; for (let it = 0; it < 30; it++) { gS = (lo + hi) / 2; let y = Ts[0]; for (let i = 1; i <= A; i++) y -= slopeTo(90, i - A - 0.5); if (y > Ts[A] + (f.lift != null ? f.lift : 4)) lo = gS; else hi = gS; } }
  const integ = LL => { const B = new Float32Array(n); B[0] = Ts[0]; for (let i = 1; i < n; i++) B[i] = B[i - 1] - slopeTo(LL, i - A - 0.5); return B; };
  // choose the landing length so the runout meets the natural slope again
  let LL = f.LL || 90, B = null;
  if (!f.LL) { let best = 1e9; for (let cand = 30; cand <= 140; cand += 5) { const Bc = integ(cand), k = iu(G + KN / 2 + cand + 40), dev = Math.abs(Bc[k] - Ts[k]); if (dev < best) { best = dev; LL = cand; B = Bc; } } }
  if (!B) B = integ(LL);
  const E = Math.min(U1, Math.round(G + KN / 2 + LL + 80));
  const p = Math.max(1.25, (Math.tan(f.lipDeg * D2R) + gA) * L / f.Hk);
  const K = new Float32Array(n);
  for (let i = 0; i < n; i++) { const u = i - A; K[i] = u < -L ? 0 : u <= 0 ? f.Hk * Math.pow((u + L) / L, p) : u < BK ? f.Hk * (1 - ss(0, BK, u)) : 0; }
  const DEV = new Float32Array(n); let maxDev = 0;
  for (let i = 0; i < n; i++) { DEV[i] = Math.abs(T[i] - B[i] - K[i]); if (i > 20 && i < A + E - 20) maxDev = Math.max(maxDev, DEV[i]); }
  const lipY = B[A] + K[A];
  Object.assign(f, { _P: B, _K: K, _DEV: DEV, _n: n, E, gA, gR: gNat, sL, LL, BK, gS: +gS.toFixed(2), g0: +g0.toFixed(2), gT, maxDev: Math.round(maxDev), lipY, landY: B[iu(G + 12)] });
  f.lipAngle = Math.round(Math.atan((K[A] - K[A - 2]) / 2 - gA) / D2R);
  // flight check at a few take-off speeds (real gravity): where you land, hang time, height over the ground below
  const ang = Math.atan((K[A] - K[A - 1]) - gA);
  const fly = v => {
    const vx = v * Math.cos(ang), vy = v * Math.sin(ang); let t = 0, x = 0, y = lipY, top = 0, peak = lipY;
    for (let k = 0; k < 800; k++) {
      t += 0.01; x = vx * t; y = lipY + vy * t - 0.5 * MEGA_G * t * t; peak = Math.max(peak, y);
      const gy = B[iu(x)] + K[iu(x)]; top = Math.max(top, y - gy);
      if (x > 2 && y <= gy) break;
    }
    return { v, t: +t.toFixed(2), x: Math.round(x), over: +top.toFixed(1), peak: +(peak - lipY).toFixed(1) };
  };
  f.flights = [16, 18, 20, 22, 25].map(fly);
  // design speed: lands ~12 m past the knuckle
  let dv = 18; for (let v = 12; v <= 30; v += 0.5) { if (fly(v).x >= G + 12) { dv = v; break; } }
  const df = fly(dv); f.designSpeed = dv; f.airTime = df.t; f.peakOver = df.over; f.landAt = df.x;
  f.traj = u => { const vx = dv * Math.cos(ang), vy = dv * Math.sin(ang), t = u / vx; return lipY + vy * t - 0.5 * MEGA_G * t * t; };
  return f;
}
function applyMega(f) {
  megaProfile(f);
  const s = Math.sin(f.hd), co = Math.cos(f.hd), hw = f.w / 2, A = f.A, E = f.E, BK = f.BK;
  const Rb = A + E + 80;
  forBox(f.x - Rb, f.z - Rb, f.x + Rb, f.z + Rb, (c, x, z) => {
    const dx = x - f.x, dz = z - f.z, u = dx * s + dz * co, v = dx * co - dz * s, av = Math.abs(v);
    if (u < -A || u > E) return;
    const i = clamp(Math.round(u + A), 0, f._n - 1), sh = clamp(f._DEV[i] * 1.8, 24, 80);
    const wide = hw + 8 + 26 * ss(f.G - 10, f.G + 30, u) + (u > 0 && u < f.G ? 6 : 0);   // table + landing fan out wider than the kicker
    if (av > wide + sh) return;
    const wu = ss(-A, -A + 40, u) * ss(E, E - 60, u);
    const wb = (1 - ss(wide, wide + sh, av)) * wu;
    const wk = 1 - ss(hw, hw + 2.5, av);
    const tgt = f._P[i] + f._K[i] * wk;
    H[c] = lerp(H[c], tgt, wb);
    if (wb > 0.5) { SURF[c] = 6; TW[c] = 1; }
    if (wb > 0.2) CLR[c] = Math.min(CLR[c], av - wide);
  });
}
function applyPipe(f) {
  const s = Math.sin(f.hd), co = Math.cos(f.hd), half = f.floor / 2, R = f.R, Hp = f.H, deck = 7;
  const ex = f.x + s * f.len, ez = f.z + co * f.len;
  const hA = sampleH(f.x, f.z) - 1, hB = sampleH(ex, ez) - 1;
  const outer = half + R + deck, Rb = outer + 16 + f.len;
  forBox(f.x - Rb, f.z - Rb, f.x + Rb, f.z + Rb, (c, x, z) => {
    const dx = x - f.x, dz = z - f.z, u = dx * s + dz * co, v = Math.abs(dx * co - dz * s);
    if (u < -24 || u > f.len + 24 || v > outer + 16) return;
    const b = lerp(hA, hB, clamp(u / f.len, 0, 1));
    const taper = ss(0, 30, u) * ss(f.len, f.len - 22, u);
    const d = v - half;
    let wall = d <= 0 ? 0 : d < R ? Math.min(Hp, R - Math.sqrt(Math.max(0, R * R - d * d))) : Hp;
    if (d >= R) wall = Hp;
    const tgt = b + wall * taper;
    const w = (1 - ss(outer, outer + 16, v)) * ss(-24, 0, u) * ss(f.len + 24, f.len, u);
    H[c] = lerp(H[c], tgt, w);
    if (w > 0.6) { SURF[c] = 6; CLR[c] = Math.min(CLR[c], -2); TW[c] = 1; }
  });
  f.y0 = hA; f.y1 = hB;
}
function applyQP(f) {
  const s = Math.sin(f.hd), co = Math.cos(f.hd), R = f.R, Hq = f.H, deck = f.deck || 6;
  const dQ = Math.sqrt(Math.max(0, R * R - (R - Hq) * (R - Hq)));
  const b = sampleH(f.x, f.z), hw = f.w / 2, Rb = Math.max(hw + 12, dQ + deck + 30);
  forBox(f.x - Rb, f.z - Rb, f.x + Rb, f.z + Rb, (c, x, z) => {
    const dx = x - f.x, dz = z - f.z, u = dx * s + dz * co, v = Math.abs(dx * co - dz * s);
    if (u < -28 || u > dQ + deck + 14 || v > hw + 10) return;
    const wall = u <= 0 ? 0 : u < dQ ? R - Math.sqrt(Math.max(0, R * R - u * u)) : Hq;
    const w = ss(-28, 0, u) * (1 - ss(dQ + deck, dQ + deck + 14, u)) * (1 - ss(hw, hw + 10, v));
    const tgt = b + wall;
    H[c] = lerp(H[c], u > dQ ? Math.max(H[c], tgt) : tgt, w);
    if (w > 0.6) { SURF[c] = 6; CLR[c] = Math.min(CLR[c], -2); TW[c] = 1; }
  });
  f.deckU = dQ; f.y = b;
}
function applyCliff(f) {
  const [ax, az] = f.a, [bx, bz] = f.b, ex = bx - ax, ez = bz - az, len = hyp(ex, ez);
  const ux = ex / len, uz = ez / len; let nx = -uz, nz = ux;
  if (nx * f.down[0] + nz * f.down[1] < 0) { nx = -nx; nz = -nz; }
  const band = f.band || 3, reach = f.reach || 30, taper = f.taper || 14;
  forBox(Math.min(ax, bx) - reach - taper, Math.min(az, bz) - reach - taper, Math.max(ax, bx) + reach + taper, Math.max(az, bz) + reach + taper, (c, x, z) => {
    const px = x - ax, pz = z - az, u = px * ux + pz * uz, v = px * nx + pz * nz;
    if (u < -taper || u > len + taper || Math.abs(v) > reach) return;
    const endF = ss(-taper, 0, u) * ss(len + taper, len, u);
    const g = ss(-band, band, v) - 0.5, env = 1 - ss(band, reach, Math.abs(v));
    H[c] -= f.drop * g * env * endF;
    if (f.surf != null && Math.abs(v) < band + 2 && endF > 0.3) SURF[c] = f.surf;
    if (Math.abs(v) < band + 1 && endF > 0.3) TW[c] = Math.max(TW[c], 0.7);
  });
}
function applyPad(p) {
  const h0 = p.h != null ? p.h : sampleH(p.x, p.z), e = p.edge || 8, R = p.r + e, tilt = p.tilt || 0, rc = hyp(p.x, p.z);
  forBox(p.x - R, p.z - R, p.x + R, p.z + R, (c, x, z) => {
    const d = hyp(x - p.x, z - p.z); if (d >= R) return;
    let w = 1 - ss(p.r, R, d); if (p.keepTrails) w *= 1 - TW[c];
    H[c] = lerp(H[c], h0 - tilt * (hyp(x, z) - rc), w);
    if (p.surf != null && d < p.r) SURF[c] = p.surf;
    if (p.tw && d < p.r) TW[c] = 1;
    CLR[c] = Math.min(CLR[c], d - p.r);
  });
}

// ------------------------------------------------------------------ v8 course features (SSX-style): sculpted after the trails
// Every feature lives in a trail's own frame (s along the centre line, v across it; v > 0 = side(q, +off)).
// visit every live node within maxOff of the trail between s0 and s1: fn(c, x, z, s, v, q) where q = pathAt at s
function forPathBand(Pth, s0, s1, maxOff, fn) {
  s0 = clamp(s0, 0, Pth.len); s1 = clamp(s1, 0, Pth.len); if (s1 - s0 < 1) return;
  const n = Math.max(2, Math.ceil((s1 - s0) / 3)), Q = [];
  for (let k = 0; k <= n; k++) Q.push(pathAt(Pth, lerp(s0, s1, k / n)));
  let x0 = 1e9, z0 = 1e9, x1 = -1e9, z1 = -1e9;
  for (const q of Q) { x0 = Math.min(x0, q.x); z0 = Math.min(z0, q.z); x1 = Math.max(x1, q.x); z1 = Math.max(z1, q.z); }
  forBox(x0 - maxOff, z0 - maxOff, x1 + maxOff, z1 + maxOff, (c, x, z) => {
    let bd = 1e18, bk = -1, bt = 0;
    for (let k = 0; k < n; k++) {
      const a = Q[k], b = Q[k + 1], ex = b.x - a.x, ez = b.z - a.z, l2 = ex * ex + ez * ez || 1e-6;
      const t = clamp(((x - a.x) * ex + (z - a.z) * ez) / l2, 0, 1), qx = a.x + ex * t - x, qz = a.z + ez * t - z, d = qx * qx + qz * qz;
      if (d < bd) { bd = d; bk = k; bt = t; }
    }
    if (bd > maxOff * maxOff) return;
    const a = Q[bk], b = Q[bk + 1], s = lerp(a.s, b.s, bt);
    // ignore nodes beyond the ends (perpendicular foot clamped at an end)
    if ((bk === 0 && bt <= 0 && s0 > 0.5) || (bk === n - 1 && bt >= 1 && s1 < Pth.len - 0.5)) {
      const q = bt <= 0 ? a : b, along = (x - q.x) * q.dx + (z - q.z) * q.dz;
      if (Math.abs(along) > 0.5) return;
    }
    const dx = lerp(a.dx, b.dx, bt), dz = lerp(a.dz, b.dz, bt), qx = lerp(a.x, b.x, bt), qz = lerp(a.z, b.z, bt);
    const v = (x - qx) * dz - (z - qz) * dx;
    fn(c, x, z, s, v, a);
  });
}
const mark = (c, surf) => { TW[c] = 1; if (CLR[c] > -2) CLR[c] = -2; if (surf != null) SURF[c] = surf; };
// rollers: a smooth cosine bump right across the trail (never a launcher: gentle crest, max face ~20 deg)
function applyRoller(f) {
  const Pth = PATHS[f.trail];
  forPathBand(Pth, f.s - f.L, f.s + f.L, f.hw + 10, (c, x, z, s, v) => {
    const u = (s - f.s) / f.L; if (Math.abs(u) >= 1) return;
    const lat = 1 - ss(f.hw, f.hw + 10, Math.abs(v));
    if (lat <= 0) return;
    H[c] += f.H * 0.5 * (1 + Math.cos(Math.PI * u)) * lat;
    if (lat > 0.5) mark(c);
  });
}
// banks: wall rides (one side) and snow-shed tunnels (both sides, near vertical). profile across from the wall foot e = |v| - inset:
// quarter circle of radius R up to height H, flat top of width top, then a back slope of width back. Ends taper over tap metres.
function bankY(f, e) {
  if (e <= 0) return 0;
  const R = f.R, Hh = f.H, eH = Hh < R ? Math.sqrt(R * R - (R - Hh) * (R - Hh)) : R;
  if (e < eH) return Math.min(Hh, R - Math.sqrt(Math.max(0, R * R - e * e)));
  const eb = eH + f.top; return e <= eb ? Hh : Hh * (1 - ss(eb, eb + f.back, e));
}
function applyBank(f) {
  const Pth = PATHS[f.trail], tap = f.tap || 14, reach = f.inset + f.R + f.top + f.back + 2, eTop = (f.H < f.R ? Math.sqrt(f.R * f.R - (f.R - f.H) ** 2) : f.R) + f.top;
  const t0 = f.tap0 === 0 ? 0 : tap, t1 = f.tap1 === 0 ? 0 : tap, sd0 = f.seed || 0;
  forPathBand(Pth, f.s0 - t0, f.s1 + t1, reach + 2, (c, x, z, s, v) => {
    const sd = v >= 0 ? 1 : -1; if (!f.both && sd !== f.side) return;
    const along = (t0 ? ss(f.s0 - t0, f.s0, s) : 1) * (t1 ? ss(f.s1 + t1, f.s1, s) : 1); if (along <= 0) return;
    const vary = f.berm ? 1 + 0.28 * Math.sin(s / 23 + sd0) + 0.12 * Math.sin(s / 9.3 + sd0 * 2) : 1;
    const e = Math.abs(v) - f.inset; if (e <= 0) return;
    const y = bankY(f, e) * along * vary; if (y <= 0.02) return;
    H[c] += y;
    if (e < eTop + 2) { if (f.berm) { TW[c] = Math.max(TW[c], 0.7); if (CLR[c] > -1) CLR[c] = -1; } else mark(c, f.surf != null ? f.surf : 6); }
    else if (CLR[c] > 0) CLR[c] = 0;
  });
}
// spine: a long rounded ridge down the middle of a trail, splitting it into two lanes (transfer / spine rail)
function applySpine(f) {
  const Pth = PATHS[f.trail], tap = 14;
  forPathBand(Pth, f.s0 - tap, f.s1 + tap, Math.abs(f.off) + f.hw + 4, (c, x, z, s, v) => {
    const along = ss(f.s0 - tap, f.s0, s) * ss(f.s1 + tap, f.s1, s); if (along <= 0) return;
    const d = Math.abs(v - f.off); if (d >= f.hw) return;
    H[c] += f.H * 0.5 * (1 + Math.cos(Math.PI * d / f.hw)) * along; mark(c);
  });
}
// trench: dug across the trail between a gap kicker's lip and its landing (u0..u1 along the kicker heading)
function applyTrench(f) {
  const s = Math.sin(f.hd), co = Math.cos(f.hd), hw = f.w / 2, R = f.u1 + hw + 12;
  forBox(f.x - R, f.z - R, f.x + R, f.z + R, (c, x, z) => {
    const dx = x - f.x, dz = z - f.z, u = dx * s + dz * co, v = Math.abs(dx * co - dz * s);
    if (u < f.u0 - 6 || u > f.u1 + 6 || v > hw + 8) return;
    const k = ss(f.u0 - 5, f.u0 + 1, u) * ss(f.u1 + 5, f.u1 - 1, u) * (1 - ss(hw, hw + 8, v));
    H[c] -= f.D * k; if (k > 0.3) mark(c);
  });
}
// pillows / lumps: rounded snow mounds (off the main line in freeride zones)
function applyLump(f) {
  const R = f.r;
  forBox(f.x - R, f.z - R, f.x + R, f.z + R, (c, x, z) => {
    const d = hyp(x - f.x, z - f.z) / R; if (d >= 1) return;
    H[c] += f.H * Math.pow(1 - d * d, 1.6); if (CLR[c] > 1) CLR[c] = 1;
  });
}
// ribs and gullies: the spur-and-gully texture of a real mountain face, radial and gently curving, faded where a trail runs
// over them so you only ever get cut banks and natural side walls, never a wall across a run
function applyRib(f) {
  const att = f.att, step = 20, seg = 160;
  for (let ra = f.r0; ra < f.r1; ra += seg) {
    const rb = Math.min(f.r1, ra + seg); let x0 = 1e9, z0 = 1e9, x1 = -1e9, z1 = -1e9;
    for (const rr of [ra, rb]) { const t = (rr - f.r0) / (f.r1 - f.r0), ac = f.a + f.bend * t * t * (3 - 2 * t) + f.wig * Math.sin(t * 9 + f.a), da = (f.w + 4) / (rr + UP) / D2R; for (const aa of [ac - da, ac, ac + da]) { const [x, z] = pol(aa, rr); x0 = Math.min(x0, x); z0 = Math.min(z0, z); x1 = Math.max(x1, x); z1 = Math.max(z1, z); } }
    forBox(x0 - 8, z0 - 8, x1 + 8, z1 + 8, (c, x, z) => {
      const r = rOf(x, z); if (r < ra || r >= rb) return;
      const t = (r - f.r0) / (f.r1 - f.r0), ac = f.a + f.bend * t * t * (3 - 2 * t) + f.wig * Math.sin(t * 9 + f.a);
      const d = Math.abs(adiff(azOf(x, z), ac)) * D2R * (r + UP); if (d >= f.w) return;
      const a = att[clamp(Math.round((r - f.r0) / step), 0, att.length - 1)]; if (a <= 0) return;
      const env = ss(f.r0, f.r0 + 260, r) * ss(f.r1, f.r1 - 340, r); if (env <= 0) return;
      const k = 0.5 * (1 + Math.cos(Math.PI * d / f.w));
      H[c] += f.h * Math.pow(k, f.p || 1) * env * a * (0.8 + 0.2 * vnoise(x / 90, z / 90, 61));
    });
  }
}

// ------------------------------------------------------------------ authored data containers
const PATHS = {}, ROADS = {}, CANYONS = {};
const SETPIECES = [];      // kickers / megas / pipe / qp / cliffs applied after trails
const PROPS = [];          // hand placed props {type,x,z,rot,opts,pad,clear,dy,y}
const SCATTER = [];        // instanced vegetation/rocks {type,variant,x,z,rot,s}
const RINGS = [], BOOSTS = [], LIGHTS = [];
const LANDMARKS = [];      // {name, type, x, z, y?} for the drop-in map
let EVENTS = [], SPAWNS = [], TRAILS_OUT = [], SECRETS = [];
const FOUND = new Set();   // secrets found so far (the game tells us; the map only shows those)
const DECK_DEFS = [];      // bridges riders can ride over
const GONDOLA = { name: 'Thunderhead Gondola', stations: [pol(40, 184 - UP), pol(36, 420), pol(30, 1600), pol(20, 3200)], towers: [], line: [] };
const GONDOLA_W = { name: 'Icicle Chair', stations: [pol(316, 3100), pol(312, 700)], towers: [], line: [], chair: true };
const GONDOLAS = [GONDOLA, GONDOLA_W];
const TRAIN = { a0: 204, a1: 262, r: 2300, pts: [], bridges: [] };
const PADS_LATE = [];      // pads applied after canyons (reservoir, lake)

const faceTo = (x, z, tx, tz) => Math.atan2(-(tx - x), -(tz - z));
const faceUp = (x, z) => faceTo(x, z, 0, 0);
const PHASH = new Map(), PHC = 32; let PMAXC = 3;
const hkey = (i, j) => (i + 2000) * 8192 + (j + 2000);
let COURSE_MODE = false;
function P(type, x, z, rot, opts, extra) {
  const p = Object.assign({ type, x, z, rot: rot || 0, opts: opts || {}, pad: 0, clear: 3, dy: 0, course: COURSE_MODE }, extra || {}); PROPS.push(p);
  const k = hkey(Math.floor(x / PHC), Math.floor(z / PHC)); let a = PHASH.get(k); if (!a) PHASH.set(k, a = []); a.push(p); PMAXC = Math.max(PMAXC, p.clear || 3);
  return p;
}
function PA(type, a, r, rot, opts, extra) { const [x, z] = pol(a, r); return P(type, x, z, rot == null ? faceUp(x, z) : rot, opts, extra); }

let THASH = null; const THC = 48;
function buildTrailHash() {
  THASH = new Map();
  for (const id in PATHS) { const Pth = PATHS[id]; for (let i = 0; i < Pth.n; i += 2) { const k = hkey(Math.floor(Pth.X[i] / THC), Math.floor(Pth.Z[i] / THC)); let a = THASH.get(k); if (!a) THASH.set(k, a = []); a.push(Pth.X[i], Pth.Z[i], Pth.E[0][i] / 2, id); } }
}
function nearTrail(x, z, margin, skip) {
  if (!THASH) buildTrailHash();
  const R = margin + 26, i0 = Math.floor((x - R) / THC), i1 = Math.floor((x + R) / THC), j0 = Math.floor((z - R) / THC), j1 = Math.floor((z + R) / THC);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) {
    const a = THASH.get(hkey(i, j)); if (!a) continue;
    for (let k = 0; k < a.length; k += 4) {
      if (skip && skip.indexOf(a[k + 3]) >= 0) continue;
      const w = a[k + 2] + margin, dx = a[k] - x, dz = a[k + 1] - z;
      if (dx * dx + dz * dz < w * w) return true;
    }
  }
  for (const f of SETPIECES) if (f.t === 'mega' || f.t === 'pipe') {
    const s = Math.sin(f.hd), co = Math.cos(f.hd), u = (x - f.x) * s + (z - f.z) * co, v = Math.abs((x - f.x) * co - (z - f.z) * s);
    const u0 = f.t === 'mega' ? -f.A : -20, u1 = f.t === 'mega' ? f.G + 140 : f.len + 20, hw = f.t === 'mega' ? f.w / 2 + 16 : f.floor / 2 + f.R + 10;
    if (u > u0 && u < u1 && v < hw + margin) return true;
  }
  return false;
}
let RHASH = null; const RHC = 64;
function nearRoad(x, z, margin, skipOnTrail) {
  if (!RHASH) { RHASH = new Map(); for (const id in ROADS) { const R = ROADS[id], on = !!(ROAD_DEFS.find(r => r.id === id) || {}).onTrail; for (let i = 0; i < R.n; i += 2) { const k = hkey(Math.floor(R.X[i] / RHC), Math.floor(R.Z[i] / RHC)); let a = RHASH.get(k); if (!a) RHASH.set(k, a = []); a.push(R.X[i], R.Z[i], R.E[0][i] / 2, on ? 1 : 0); } } }
  const Rr = margin + 30, i0 = Math.floor((x - Rr) / RHC), i1 = Math.floor((x + Rr) / RHC), j0 = Math.floor((z - Rr) / RHC), j1 = Math.floor((z + Rr) / RHC);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) { const a = RHASH.get(hkey(i, j)); if (!a) continue; for (let k = 0; k < a.length; k += 4) { if (skipOnTrail && a[k + 3]) continue; const w = a[k + 2] + margin, dx = a[k] - x, dz = a[k + 1] - z; if (dx * dx + dz * dz < w * w) return true; } }
  for (const p of ROAD_PADS) if (hyp(p.x - x, p.z - z) < p.r + margin) return true;
  return false;
}
function nearCanyon(x, z, margin) {
  for (const id in CANYONS) { const C = CANYONS[id], def = C.def; if (!C.bb) { let a = 1e9, b = 1e9, c = -1e9, d = -1e9, m = 0; for (let i = 0; i < C.n; i++) { a = Math.min(a, C.X[i]); c = Math.max(c, C.X[i]); b = Math.min(b, C.Z[i]); d = Math.max(d, C.Z[i]); m = Math.max(m, C.E[1][i]); } C.bb = [a, b, c, d, m / 2 + def.wall]; } const bm = C.bb[4] + margin; if (x < C.bb[0] - bm || x > C.bb[2] + bm || z < C.bb[1] - bm || z > C.bb[3] + bm) continue; for (let i = 0; i < C.n; i += 2) { if (C.E[0][i] < 1) continue; const w = C.E[1][i] / 2 + def.wall + margin; if ((C.X[i] - x) ** 2 + (C.Z[i] - z) ** 2 < w * w) return true; } }
  return false;
}
function nearProp(x, z, r) {
  const R = r + PMAXC, i0 = Math.floor((x - R) / PHC), i1 = Math.floor((x + R) / PHC), j0 = Math.floor((z - R) / PHC), j1 = Math.floor((z + R) / PHC);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) { const a = PHASH.get(hkey(i, j)); if (a) for (const p of a) if (hyp(p.x - x, p.z - z) < r + (p.clear || 3)) return true; }
  return false;
}
const freeSpot = (x, z, m) => !nearTrail(x, z, m) && !nearRoad(x, z, m * 0.6) && !nearCanyon(x, z, 2) && !nearProp(x, z, m);
function placeAlong(path, s0, s1, step, offset, fn) {
  for (let s = s0; s <= s1; s += step) {
    const q = pathAt(path, s);
    for (const side of [-1, 1]) { const nx = q.dz * side, nz = -q.dx * side; fn(q.x + nx * offset, q.z + nz * offset, q, side, s); }
  }
}
const onR = (id, r) => atR(PATHS[id], r);
const side = (q, off) => [q.x + q.dz * off, q.z - q.dx * off];

// ------------------------------------------------------------------ authoring: set pieces
function kickerOn(trail, r, o) {
  const q = onR(trail, r);
  const f = Object.assign({ t: 'kicker', x: q.x, z: q.z, hd: q.hd, w: Math.min(q.w * 0.7, 24), L: 14, H: 3, T: 0, land: 20, trail }, o);
  SETPIECES.push(f); return f;
}
function megaOn(trail, r, o) {
  const q = onR(trail, r);
  const f = Object.assign({ t: 'mega', x: q.x, z: q.z, hd: q.hd, trail, w: 28, Hk: 5, L: 18, lipDeg: 32, G: 28, A: 130 }, o);
  SETPIECES.push(f); return f;
}
function cliffLine(a0, a1, r, drop, o) { // curved cliff band following the contour, falling outward
  const n = Math.max(1, Math.ceil((a1 - a0) * D2R * (r + UP) / 110));
  for (let k = 0; k < n; k++) {
    const aa = lerp(a0, a1, k / n), ab = lerp(a0, a1, (k + 1) / n), am = (aa + ab) / 2;
    SETPIECES.push(Object.assign({ t: 'cliff', a: pol(aa, r), b: pol(ab, r), down: [Math.sin(am * D2R), Math.cos(am * D2R)], drop, band: 3.5, reach: 30, taper: 10, name: o && o.name }, o || {}));
  }
}
function cliffAcross(trail, r, drop, half, o) {
  const q = onR(trail, r), nx = q.dz, nz = -q.dx;
  SETPIECES.push(Object.assign({ t: 'cliff', a: [q.x - nx * half, q.z - nz * half], b: [q.x + nx * half, q.z + nz * half], down: [q.dx, q.dz], drop, band: 2.5, reach: 22 }, o));
}
function authorSetPieces() {
  // --- MEGA kickers, sized for real gravity: lips 4.5-6 m, 24-34 m to the knuckle, ~2.5-3 s of air at the design speed
  megaOn('skyline', 1200, { name: 'Cloud Nine', Hk: 5, G: 28 });
  megaOn('halo', 1250, { name: 'Halo Gap', Hk: 5.5, G: 30, w: 30 });
  megaOn('skyline', 2510, { name: 'The Cannon', Hk: 6, G: 34, w: 32, cannon: true });
  megaOn('ridge', 1916, { name: 'Big Ear Launch', Hk: 5.5, G: 32, w: 30 });
  megaOn('pratfall', 1300, { name: 'Razorback Mega', Hk: 5, G: 28, w: 28 });
  megaOn('gulch', 2676, { name: 'Spillway', Hk: 4.5, G: 24, A: 70, lipDeg: 28, w: 26, gAmin: 0.04, gAmax: 0.16, lift: 2, dam: true });
  megaOn('turbine', 2200, { name: 'Turbine Launch', Hk: 5, G: 30, w: 28 });
  // v15: the new runs
  megaOn('mach', 2420, { name: 'Sound Barrier', Hk: 6, G: 44, w: 42, A: 150, lipDeg: 30 });
  megaOn('bonk', 2620, { name: 'Skyscraper', Hk: 6.5, G: 38, w: 34, lipDeg: 34 });
  megaOn('coaster', 1960, { name: 'Clown Cannon', Hk: 5, G: 30, w: 28 });
  megaOn('bones', 2060, { name: 'Jawbreaker', Hk: 5, G: 28, w: 28 });
  for (const [r, H, L, T, land, w, nm] of [[1650, 3.4, 15, 10, 24, 22, 'Street Legal'], [1800, 4, 17, 12, 26, 22, 'Second Storey'], [1960, 4.6, 19, 13, 28, 24, 'Penthouse'], [2130, 5, 21, 14, 30, 24, 'Crane Game'], [2310, 5.4, 22, 16, 32, 26, 'City Limits'], [2880, 4.2, 17, 12, 26, 24, 'Last Orders'], [3010, 4.6, 19, 13, 28, 24, 'Night Bus']]) kickerOn('bonk', r, { H, L, T, land, w, name: nm, theme: 'park' });
  kickerOn('coaster', 1240, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Turnstile Hop' }); kickerOn('coaster', 2620, { H: 3.4, L: 15, T: 12, land: 24, w: 22, name: 'Exit Through The Gift Shop' });
  kickerOn('bones', 1230, { H: 3, L: 14, T: 10, land: 22, w: 22, surf: 0, name: 'Knuckle Dragger' }); kickerOn('bones', 2700, { H: 3.2, L: 15, T: 12, land: 24, w: 22, surf: 0, name: 'Tailbone' });
  kickerOn('aurora', 2080, { H: 3.4, L: 15, T: 12, land: 26, w: 20, name: 'Northern Light' }); kickerOn('aurora', 2520, { H: 3.2, L: 15, T: 12, land: 24, w: 20, name: 'Solar Flare' });
  kickerOn('strip', 420, { H: 3, L: 14, T: 10, land: 24, w: 24, surf: 2, name: 'Sunny Side Up' }); kickerOn('strip', 1080, { H: 3.4, L: 15, T: 12, land: 26, w: 24, name: 'Uptown Drop' });
  // --- cliffs and drops
  cliffAcross('chutes', 430, 9, 30, { surf: 1, name: 'Cornice Drop', reach: 26 });
  cliffLine(176, 197, 964, 13, { name: 'Razorback Band', surf: 1 });
  cliffLine(184.5, 199, 1936, 19, { name: 'Knife Edge Drop', surf: 1 });
  cliffLine(307, 315, 660, 24, { name: 'Frozen Falls', surf: 2, band: 5, reach: 34 });
  cliffLine(151.5, 157, 2080, 15, { name: 'Dish Drop' });
  cliffLine(262, 268, 2910, 8, { name: 'Lawn Ledge' });
  cliffLine(225, 230, 2536, 7, { name: 'Pinecone Ledge' });
  cliffLine(80, 88, 2040, 14, { name: 'Lookout Ledge' });
  cliffLine(18, 26, 1120, 16, { name: 'Sunburst Cliffs' });
  cliffLine(352, 358, 900, 12, { name: 'Halo Ledges' });
  cliffLine(96, 102, 440, 12, { name: 'Serac Wall', surf: 2 });
  cliffLine(256, 259, 1500, 10, { name: 'Spinner Ledge' });
  cliffLine(110, 115, 2440, 7, { name: 'Terrace Ledge' }); cliffLine(124, 129, 2700, 7, { name: 'Terrace Ledge' });
  cliffAcross('main', 1612, 3.5, 18, { name: 'Town Hall Steps' });
  cliffAcross('icicle', 1924, 4, 22, { name: 'Cave Exit Drop' });
  // --- Grand Tour
  kickerOn('main', 600, { H: 2.4, L: 12, T: 6, land: 18, w: 24, name: 'Peak Popper' });
  kickerOn('main', 960, { H: 3.6, L: 16, T: 14, land: 26, w: 24, name: 'Gondola Gap' });
  kickerOn('main', 1520, { H: 1.6, L: 9, T: 0, w: 16, name: 'Main Street Hop' });
  kickerOn('main', 2000, { H: 3.2, L: 15, T: 12, land: 24, w: 24, name: 'Stump Hop' });
  kickerOn('main', 2420, { H: 3, L: 14, T: 10, land: 22, w: 24, name: 'Yard Gate' });
  kickerOn('main', 2860, { H: 3.6, L: 16, T: 14, land: 28, w: 26, name: 'Last Call' });
  // --- Signal Ridge
  kickerOn('ridge', 600, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Shoulder Shot' });
  kickerOn('ridge', 1280, { H: 3.2, L: 15, T: 12, land: 24, w: 22, name: 'Dish Hop' });
  kickerOn('ridge', 2360, { H: 2.6, L: 12, T: 8, land: 20, w: 22, name: 'Signal Pop' });
  kickerOn('ridge', 2660, { H: 3.4, L: 16, T: 14, land: 26, w: 22, name: 'Spur Booter' });
  // --- Icicle Plunge
  kickerOn('icicle', 760, { H: 2.6, L: 12, T: 6, land: 20, w: 20, name: 'Rimshot' });
  kickerOn('icicle', 1120, { H: 3, L: 14, T: 8, land: 22, w: 20, name: 'Bowl Hip' });
  kickerOn('icicle', 2400, { H: 3.2, L: 15, T: 12, land: 24, w: 20, name: 'Lakeside Launch' });
  // --- Chimney Sweep: house gaps
  for (const [r, nm] of [[1236, 'Gable Gap'], [1400, 'Chimney Gap'], [1564, 'Rooftop Rocket']]) {
    const f = kickerOn('rooftop', r, { L: 16, H: 4, gap: 24, Hl: 3.2, land: 26, w: 15, name: nm }); f.house = true;
  }
  // --- Pinecrest Glades
  kickerOn('tinsel', 1300, { H: 1.6, L: 9, T: 0, w: 10, surf: 0, name: 'Stump Jump' });
  kickerOn('tinsel', 1540, { H: 1.8, L: 10, T: 0, w: 10, surf: 0, name: 'Stump Jump II' });
  kickerOn('tinsel', 2120, { H: 2.2, L: 10, T: 6, land: 16, w: 11, surf: 0, name: 'Lantern Hop' });
  kickerOn('tinsel', 2620, { H: 1.8, L: 10, T: 0, w: 10, surf: 0, name: 'Log Hop' });
  // --- Skyfall Glacier
  kickerOn('glacier', 420, { H: 2.6, L: 13, T: 8, land: 20, w: 20, surf: 2, name: 'Ice Ramp' });
  kickerOn('glacier', 760, { H: 2.2, L: 11, T: 0, w: 18, surf: 2, name: 'Serac Hop' });
  // --- Turbine Ridge
  kickerOn('turbine', 700, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Spin Cycle' });
  kickerOn('turbine', 1400, { H: 3.2, L: 15, T: 12, land: 24, w: 22, name: 'Gust Hop' });
  kickerOn('turbine', 2720, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Tailwind' });
  // --- Halo Line / Cloud Nine Line
  kickerOn('halo', 640, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Halo Hop' });
  kickerOn('skyline', 1800, { H: 3.2, L: 15, T: 12, land: 24, w: 22, name: 'Sky Hop' });
  // --- Quarry Line: step-downs off the terrace edges
  kickerOn('quarry', 2410, { H: 2.4, L: 12, T: 0, w: 18, surf: 3, name: 'Terrace Drop' });
  kickerOn('quarry', 2670, { H: 2.4, L: 12, T: 0, w: 18, surf: 3, name: 'Terrace Drop II' });
  kickerOn('quarry', 2120, { H: 2.6, L: 12, T: 8, land: 20, w: 18, surf: 3, name: 'Ore Hop' });
  // --- The Yard jump line
  kickerOn('park', 1980, { H: 2.6, L: 13, T: 8, land: 20, w: 18, name: 'Small Fry' });
  kickerOn('park', 2110, { H: 3.4, L: 15, T: 10, land: 22, w: 20, name: 'Medium Rare' });
  kickerOn('park', 2240, { H: 4.4, L: 18, T: 12, land: 26, w: 22, name: 'Big Deal' });
  kickerOn('park', 2380, { H: 5, L: 21, T: 14, land: 30, w: 22, name: 'Main Event' });
  { const [x, z] = pol(19, 1950); SETPIECES.push({ t: 'pipe', x, z, hd: 19 * D2R, len: 300, floor: 18, R: 10, H: 9, name: 'Yard Superpipe' }); }
  { const [x, z] = pol(66.5, 1830); SETPIECES.push({ t: 'pipe', x, z, hd: 66.5 * D2R, len: 460, floor: 20, R: 12, H: 11, name: 'Bonk Superpipe' }); }
  { const [x, z] = pol(15, 2600); SETPIECES.push({ t: 'qp', x, z, hd: 15 * D2R, w: 46, R: 9, H: 7, deck: 6, name: 'Yard Quarterpipe' }); }
  { const [x, z] = pol(67.6, 2900); SETPIECES.push({ t: 'qp', x, z, hd: 67.6 * D2R, w: 54, R: 10, H: 8, deck: 6, name: 'Bonk Quarterpipe' }); }
  for (const [a, r, h] of [[-2.5, 1990, 1.8], [-2.5, 2090, 2.2], [-2.5, 2190, 2], [-2.5, 2290, 2.4]]) { const [x, z] = pol(a, r); SETPIECES.push({ t: 'kicker', x, z, hd: a * D2R, w: 12, L: 10, H: h, T: 4, land: 14, name: 'Side Hit' }); }
  // --- Cul-de-Sac Cruise
  kickerOn('culdesac', 1000, { H: 3, L: 14, T: 10, land: 22, w: 24, name: 'Snowbank Hit' });
  kickerOn('culdesac', 1600, { H: 2.6, L: 12, T: 8, land: 20, w: 24, name: 'Driveway Gap' });
  kickerOn('culdesac', 2320, { H: 3.2, L: 15, T: 12, land: 24, w: 22, name: 'Mailbox Launcher' });
  kickerOn('culdesac', 2670, { H: 3, L: 14, T: 10, land: 22, w: 22, name: 'Picket Pop' });
  // --- Slush Gulch: dirt kickers on the floor
  kickerOn('gulch', 1440, { H: 2.6, L: 12, T: 8, land: 18, w: 16, surf: 3, name: 'Slush Hump' });
  kickerOn('gulch', 1860, { H: 2.4, L: 11, T: 6, land: 18, w: 16, surf: 3, name: 'Arch Hop' });
  kickerOn('gulch', 2220, { H: 2.8, L: 12, T: 8, land: 20, w: 16, surf: 3, name: 'Cart Jump' });
  // --- Valley Loop hits
  for (const [a, nm] of [[52, 'Loop Hop'], [112, 'Quarry Gate Hop'], [172, 'Valley Hop'], [256, 'Ring Road Rocket'], [296, 'Lakeshore Hop']]) {
    const Pth = PATHS.loop, q = atPol(Pth, a, 3180);
    SETPIECES.push({ t: 'kicker', x: q.x, z: q.z, hd: q.hd, w: 18, L: 12, H: 2.4, T: 8, land: 18, name: nm });
  }
}

// ------------------------------------------------------------------ authoring: props per district
function authorProps() {
  const R = rng(7331);
  // ===== Thunderhead Peak (summit)
  P('weather_station', 0, 0, Math.PI * 0.15, { seed: 1 }, { clear: 13 });
  { const p = PA('radio_tower', 205, 50 - UP, 0, { seed: 2, height: 64 }, { clear: 6, landmark: 'Thunder Mast' }); p.beacon = '#E8413C'; }
  P('gondola_station', ...GONDOLA.stations[0], faceTo(...GONDOLA.stations[0], ...GONDOLA.stations[1]) + Math.PI, { seed: 4, variant: 0 }, { clear: 16 });
  { const q = onR('main', 140 - UP); P('banner_arch', q.x, q.z, q.hd, { text: 'PEAK TOUR', length: 34 }, { clear: 2, noCollide: true }); }
  for (const t of TRAIL_DEFS) {
    if (t.cat || t.from !== 'summit') continue;
    const P0 = PATHS[t.id], q = pathAt(P0, Math.max(10, sAtR(P0, 96 - UP) + 8)), [x, z] = side(q, q.w / 2 + 3);
    P('sign', x, z, q.hd + Math.PI, { text: t.name.toUpperCase() + (t.difficulty >= 3 ? ' ◆◆' : t.difficulty === 2 ? ' ◆' : ' ●') }, { clear: 1 });
  }
  for (let a = 15; a < 360; a += 30) { const [x, z] = pol(a, 70 - UP); if (!nearTrail(x, z, 1)) P('flag', x, z, 0, { seed: a, color: ['#C8372D', '#F2C230', '#3E7CC4'][(a / 30 | 0) % 3] }, { clear: 1 }); }
  for (const [a, r, s] of [[60, 240, 1.8], [150, 236, 1.6], [246, 244, 1.7], [95, 280, 1.4], [200, 280, 1.5], [285, 260, 1.3], [345, 280, 1.4], [168, 420, 1.6], [318, 410, 1.8], [120, 360, 1.5], [230, 380, 1.5]]) {
    const [x, z] = pol(a, r); if (!nearTrail(x, z, 4)) P('cliff_rock', x, z, R() * 6, { seed: a * 3 + r, scale: s }, { clear: 8 });
  }
  PA('snowman', 80, 66 - UP, null, { seed: 5 }); PA('snowman', 250, 68 - UP, null, { seed: 6 });
  PA('crowd', 95, 66 - UP, null, { count: 10, seed: 9 }, { clear: 5 });
  PA('snowcat', 130, 60 - UP, null, { seed: 7 }, { clear: 6 });
  // ===== Skyfall Glacier
  for (const [a, r, s] of [[66, 420, 2.2], [92, 420, 2.6], [64, 700, 2.4], [100, 600, 2.8], [72, 900, 2], [98, 860, 2.4], [84, 520, 1.8], [104, 760, 2.2], [60, 560, 1.6], [96, 1000, 1.8]]) {
    const [x, z] = pol(a, r); if (!nearTrail(x, z, 8) && !nearCanyon(x, z, 6)) P('ice_crystal', x, z, R() * 6, { seed: a * 7 + r, scale: s * 2.2 }, { clear: 7 * s });
  }
  PA('sign', 72, 250, null, { text: 'SKYFALL GLACIER' });
  { const q = onR('glacier', 560), [x, z] = side(q, q.w / 2 + 4); P('sign', x, z, q.hd + Math.PI, { text: 'CREVASSES - STAY ON TRAIL' }); }
  { const p = PA('cabin_log', 108, 980, null, { seed: 31 }, { pad: 8, clear: 9, landmark: 'Glacier Hut' }); p.beacon = '#FFD27A'; }
  // ===== Icicle Bowl
  for (const [a, r, v] of [[312, 940, 0], [330, 940, 1], [315, 1200, 2], [332, 1280, 3], [308, 1120, 4], [336, 1120, 5], [326, 840, 6], [317, 1400, 7], [304, 1340, 0], [338, 1460, 1]]) {
    const [x, z] = pol(a, r); if (!nearTrail(x, z, 6)) P('ice_sculpture', x, z, faceTo(x, z, ...pol(322, 1040)), { seed: 20 + v, variant: v }, { clear: 6 });
  }
  { const [x, z] = pol(311, 680); P('frozen_waterfall', x, z, faceUp(x, z) + Math.PI, { seed: 30, scale: 1.8 }, { clear: 14 }); }
  { const q = onR('icicle', 1556); P('cave_entrance', q.x, q.z, q.hd, { seed: 31, scale: 1.3 }, { clear: 4, noCollide: true }); }
  { const q = onR('icicle', 1870); P('cave_entrance', q.x, q.z, q.hd + Math.PI, { seed: 32, scale: 1.2 }, { clear: 4, noCollide: true }); }
  PA('ice_sculpture', 341, 1200, null, { seed: 2003, variant: 2, scale: 3.2 }, { clear: 10, landmark: 'The Ice Titan' });
  PA('sign', 316, 600, null, { text: 'ICICLE BOWL' });
  { const q = onR('icicle', 1490), [x, z] = side(q, 14); P('sign', x, z, q.hd + Math.PI, { text: 'ICE CAVE →' }); }
  P('gondola_station', ...GONDOLA_W.stations[1], faceTo(...GONDOLA_W.stations[1], ...GONDOLA_W.stations[0]) + Math.PI, { seed: 43, variant: 1 }, { clear: 14 });
  // ===== Frostbite Lake + Lake Landing hamlet
  { const p = PA('lighthouse', 322, 3410, null, { seed: 40 }, { pad: 10, clear: 10, landmark: 'Lake Lamp' }); p.beacon = '#FFD27A'; }
  for (const [a, r] of [[316, 3000], [323, 3060], [318, 3220], [329, 3170], [312, 3110], [326, 3300], [314, 3330]]) { const [x, z] = pol(a, r); if (!nearTrail(x, z, 4)) P('cabin_log', x, z, R() * 6, { seed: a + r, scale: 0.55 }, { clear: 5, onIce: true }); }
  for (const [a, r] of [[303, 3220], [298, 3280], [306, 3300], [300, 3160], [309, 3380], [295, 3200], [301, 3340]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P('house_wood', x, z, faceTo(x, z, ...pol(320, 3120)), { seed: 41 + a, variant: a & 3 }, { pad: 8, clear: 9 }); }
  P('gondola_station', ...GONDOLA_W.stations[0], faceTo(...GONDOLA_W.stations[0], ...GONDOLA_W.stations[1]), { seed: 44, variant: 2 }, { clear: 14 });
  PA('sign', 314, 2900, null, { text: 'FROSTBITE LAKE' });
  // ===== Alpenglow Village
  const MS = ROADS.main_st, SQ = ROADS.larch, CR = ROADS.chapel_row, plaza = ROAD_PADS[0];
  { const q = pathAt(MS, 10); P('banner_arch', q.x, q.z, q.hd, { text: 'ALPENGLOW', length: 26 }, { clear: 2, noCollide: true }); }
  let hi = 0;
  const house = (x, z, rot, extraClear) => { const type = (hi++ % 3 === 1) ? 'house_wood' : 'house_gingerbread'; P(type, x, z, rot, { seed: 100 + hi, variant: hi % 4 }, { pad: 8, clear: 9 + (extraClear || 0) }); };
  placeAlong(MS, 14, MS.len - 6, 22, 25, (x, z, q) => {
    if (hyp(x - plaza.x, z - plaza.z) < plaza.r + 12 || nearestS(SQ, x, z).d < 22 || nearTrail(x, z, 6, ['main', 'rooftop'])) return;
    house(x, z, faceTo(x, z, q.x, q.z) + (R() - 0.5) * 0.12);
  });
  placeAlong(MS, 24, MS.len - 6, 36, 46, (x, z, q) => {
    if (hyp(x - plaza.x, z - plaza.z) < plaza.r + 30 || nearestS(SQ, x, z).d < 22 || nearTrail(x, z, 8, ['main']) || nearProp(x, z, 8)) return;
    house(x, z, faceTo(x, z, q.x, q.z) + (R() - 0.5) * 0.25);
  });
  for (const RD of [SQ, CR]) placeAlong(RD, 12, RD.len - 6, 30, 18, (x, z, q) => {
    if (nearestS(MS, x, z).d < 26 || hyp(x - plaza.x, z - plaza.z) < plaza.r + 14 || nearTrail(x, z, 6) || nearProp(x, z, 8)) return;
    house(x, z, faceTo(x, z, q.x, q.z) + (R() - 0.5) * 0.12);
  });
  for (const [a, r] of [[36, 1200], [40, 1280], [38, 1520], [64, 1240], [66, 1520], [62, 1660], [54, 1720], [33, 1640], [68, 1320], [42, 1160], [56, 1160], [70, 1440], [30, 1440], [34, 1560], [72, 1560], [44, 1760]]) {
    const [x, z] = pol(a, r); if (!freeSpot(x, z, 8)) continue;
    house(x, z, faceUp(x, z) + (R() - 0.5) * 0.4);
  }
  { const t = pol(47 + 4, 1396); P('church_bigtop', t[0], t[1], faceTo(t[0], t[1], plaza.x, plaza.z), { seed: 140 }, { pad: 16, clear: 18, landmark: 'Alpenglow Chapel' }); }
  for (const a of [150, 172, 194, 216, -36, -14, 8, 30]) {
    const rad = a * D2R, x = plaza.x + Math.cos(rad) * 34, z = plaza.z + Math.sin(rad) * 34;
    if (!nearTrail(x, z, 1, ['main'])) P('shop_stall', x, z, faceTo(x, z, plaza.x, plaza.z), { seed: 150 + a, variant: (a + 360) % 4 }, { clear: 4 });
  }
  P('pine_snowy', plaza.x - 26, plaza.z + 18, 0, { seed: 160, scale: 2.6 }, { clear: 6 });
  { const hd = pathAt(MS, nearestS(MS, plaza.x, plaza.z).s).hd; P('rail_flat', ...side({ x: plaza.x, z: plaza.z, dx: Math.sin(hd), dz: Math.cos(hd) }, -15), hd, { length: 14 }, { clear: 2 }); P('rail_candy', ...side({ x: plaza.x, z: plaza.z, dx: Math.sin(hd), dz: Math.cos(hd) }, 15), hd, { length: 14 }, { clear: 2 }); }
  for (let s = 24; s < MS.len - 6; s += 40) { const q = pathAt(MS, s); P('string_lights', q.x, q.z, q.hd, { length: 28, seed: s }, { clear: 0, noCollide: true }); }
  for (let s = 8, k = 0; s < MS.len; s += 26, k++) { const q = pathAt(MS, s), [x, z] = side(q, (k % 2 ? 1 : -1) * 12.5); if (hyp(x - plaza.x, z - plaza.z) < plaza.r - 4) continue; P('lamp_post', x, z, q.hd, { seed: k }, { clear: 1 }); }
  for (const RD of [SQ, CR]) for (let s = 8, k = 0; s < RD.len; s += 44, k++) { const q = pathAt(RD, s), [x, z] = side(q, (k % 2 ? 1 : -1) * 9.5); if (!nearTrail(x, z, 1)) P('lamp_post', x, z, q.hd, { seed: k + 50 }, { clear: 1 }); }
  { const q = onR('main', 1570); P('rail_candy', ...side(q, 7), q.hd, { length: 16 }, { clear: 1 }); }
  PA('water_tower', 66, 1400, null, { seed: 170 }, { pad: 7, clear: 8 });
  PA('billboard', 38, 1080, null, { text: 'SEND IT' }, { clear: 8 });
  P('gondola_station', ...GONDOLA.stations[1], faceTo(...GONDOLA.stations[1], ...GONDOLA.stations[2]) + Math.PI, { seed: 41, variant: 1 }, { clear: 16 });
  for (const f of SETPIECES) if (f.house) {
    const u = f.gap * 0.45, x = f.x + Math.sin(f.hd) * u, z = f.z + Math.cos(f.hd) * u;
    P('house_gingerbread', x, z, f.hd + Math.PI, { seed: 180 + (x | 0), variant: Math.abs(x | 0) % 4, scale: 0.9 }, { clear: 0, gapHouse: true });
  }
  { const q = onR('rooftop', 1690); P('rail_flat', q.x, q.z, q.hd, { length: 22 }, { clear: 1 }); }
  // lower village hamlet by the Lowline
  for (const [a, r] of [[40, 2560], [46, 2590], [52, 2560], [44, 2520], [50, 2630], [56, 2600]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) house(x, z, faceUp(x, z) + (R() - 0.5) * 0.4); }
  // ===== Slush Gulch + Slush Dam
  const GC = CANYONS.gulch;
  for (const r of [1700, 1920, 2120, 2300, 2430]) { const q = atR(GC, r); P('rock_arch', q.x, q.z, q.hd, { seed: r, scale: 1.5 }, { clear: 0, arch: true }); }
  for (let s = 60, k = 0; s < GC.len - 80; s += 80, k++) { const q = pathAt(GC, s), [x, z] = side(q, (k % 2 ? 1 : -1) * 11); if (!nearTrail(x, z, 1)) P('mine_cart', x, z, q.hd + (R() - 0.5) * 0.6, { seed: 900 + k }, { clear: 2 }); }
  { const f = SETPIECES.find(s => s.dam); const p = P('dam', f.x, f.z, f.hd, { seed: 960, width: 150, gap: f.w + 6, height: 36 }, { clear: 0, damOf: f, landmark: 'Slush Dam' }); p.beacon = '#F2C230'; }
  PA('sign', 90, 1120, null, { text: 'SLUSH GULCH' });
  PA('water_tower', 104, 1280, null, { seed: 951 }, { pad: 7, clear: 8 });
  PA('cabin_log', 86, 1800, null, { seed: 952 }, { pad: 7, clear: 8 }); PA('cabin_log', 103, 2360, null, { seed: 953 }, { pad: 7, clear: 8 });
  for (const [a, r] of [[92, 3280], [100, 3300], [106, 3260], [94, 3160], [104, 3170], [90, 3220], [108, 3330]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P('house_wood', x, z, faceTo(x, z, ...pol(98, 3224)), { seed: 970 + a, variant: a & 3 }, { pad: 8, clear: 9 }); }
  PA('water_tower', 110, 3310, null, { seed: 980 }, { pad: 7, clear: 8 });
  // ===== Ironside Quarry
  PA('sign', 116, 1720, null, { text: 'IRONSIDE QUARRY' });
  for (const [a, r] of [[114, 2330], [124, 2350], [112, 2600], [126, 2610], [115, 2860], [123, 2880]]) {
    const [x, z] = pol(a, r); if (!freeSpot(x, z, 5)) continue;
    P('mine_cart', x, z, (a + 90) * D2R, { seed: (x | 0) + 3 }, { clear: 2 }); P('boulder', x + 6, z + 3, R() * 6, { seed: (z | 0) + 5, scale: 1.4 }, { clear: 4 });
  }
  for (const [a, r, s] of [[116, 2470, 1.6], [122, 2480, 1.3], [118, 2740, 1.5], [113, 2760, 1.2], [125, 2990, 1.4]]) { const [x, z] = pol(a, r); if (!nearTrail(x, z, 6)) P('cliff_rock', x, z, R() * 6, { seed: a * 11 + r, scale: s }, { clear: 7 }); }
  { const p = PA('water_tower', 128, 2960, null, { seed: 985 }, { pad: 7, clear: 8, landmark: 'Ironside Tipple' }); p.beacon = '#F2C230'; }
  for (const [a, r] of [[121, 3040], [128, 3060], [123, 3090]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 6)) P('garage', x, z, faceUp(x, z), { seed: 986 + a, variant: 1, scale: 1.6 }, { pad: 8, clear: 9 }); }
  PA('snowcat', 126, 2990, null, { seed: 987, variant: 1 }, { clear: 6 });
  PA('bus', 122, 3000, null, { seed: 988, variant: 1 }, { clear: 6 });
  { const q = onR('quarry', 2560); P('bridge_wood', ...side(q, 0), q.hd + Math.PI / 2, { length: 60, depth: 12, seed: 989 }, { clear: 0, noCollide: true, dy: 9 }); }
  // ===== Big Ear Array
  { const p = PA('observatory', 136, 860, null, { seed: 990 }, { pad: 0, clear: 18, landmark: 'Thunderhead Observatory' }); p.beacon = '#FFD27A'; }
  for (const [a, r, s, k] of [[129, 1120, 1.0, 0], [151, 1200, 1.2, 1], [129, 1400, 1.4, 2], [152, 1520, 1.0, 3], [130, 1700, 1.6, 4], [151, 1800, 1.3, 5], [124, 1960, 1.1, 6], [154, 2240, 1.2, 7], [128, 2260, 1.0, 8], [146, 980, 0.9, 9]]) {
    const [x, z] = pol(a, r); const rot = faceTo(x, z, ...pol(a + (a < 140 ? -40 : 40), r + 600));
    const p = P('radar_dish', x, z, rot, { seed: 1000 + k, variant: k % 3, scale: s }, { pad: 12 * s, clear: 14 * s, landmark: k === 4 ? 'Big Ear Array' : null }); p.beacon = '#E8413C';
  }
  { const [x, z] = pol(151, 2200); const p = P('radar_dish', x, z, faceTo(x, z, ...pol(130, 2800)), { seed: 1010, variant: 1, scale: 2.4 }, { pad: 26, clear: 30, landmark: 'The Big Ear' }); p.beacon = '#E8413C'; }
  for (const [a, r, t] of [[146, 1300, 'garage'], [134, 1580, 'house_suburb'], [147, 1640, 'garage'], [134, 1080, 'garage'], [148, 2000, 'garage']]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 6)) P(t, x, z, faceUp(x, z), { seed: 1020 + r, variant: 2 }, { pad: 6, clear: 7 }); }
  PA('sign', 135, 1000, null, { text: 'BIG EAR ARRAY' });
  { const q = onR('ridge', 1700), [x, z] = side(q, 19); P('sign', x, z, q.hd + Math.PI, { text: 'BIG EAR LAUNCH ◆◆' }); }
  for (const [a, r] of [[146, 3260], [154, 3280], [150, 3170], [158, 3220]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P('house_suburb', x, z, faceTo(x, z, ...pol(150, 3230)), { seed: 1030 + a, variant: a % 5 }, { pad: 8, clear: 9 }); }
  // ===== Razorback Cliffs
  { const p = PA('radio_tower', 208, 860, null, { seed: 1100, height: 48 }, { clear: 6, landmark: 'Static Spire' }); p.beacon = '#E8413C'; }
  PA('sign', 183, 840, null, { text: 'CLIFF AHEAD ◆◆' }); PA('sign', 189, 1840, null, { text: 'KNIFE EDGE DROP' });
  PA('crowd', 176, 2020, null, { count: 14, seed: 1101 }, { clear: 4 });
  PA('sign', 186, 640, null, { text: 'RAZORBACK CLIFFS' });
  // ===== Pinecrest Woods
  for (const [a, r, rr] of [[222, 1720, 0.6], [242, 1400, -0.9], [226, 2480, 0.2], [244, 2200, -1.4], [220, 2000, 0.5], [238, 2700, 1.1], [218, 2700, -0.3]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P('cabin_log', x, z, rr, { seed: a + r }, { pad: 7, clear: 9 }); }
  PA('sign', 233, 1200, null, { text: 'PINECREST WOODS' });
  { const p = PA('pine_snowy', 241, 1810, 0, { seed: 1200, scale: 6 }, { clear: 10, landmark: 'The Lantern Tree' }); p.bigTree = true; }
  for (let k = 0; k < 5; k++) PA('string_lights', 241, 1810, k * 0.63, { length: 22 - k * 3.6, seed: 1210 + k }, { clear: 0, noCollide: true, dy: 6 + k * 7 });
  for (const [a, r] of [[236, 3260], [230, 3280], [242, 3300], [238, 3170], [228, 3200]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P(a === 242 ? 'house_wood' : 'cabin_log', x, z, faceTo(x, z, ...pol(236, 3224)), { seed: 1220 + a }, { pad: 8, clear: 9 }); }
  // timber railway along the contour, with trestles over the glade run and Turbine Ridge
  for (let a = TRAIN.a0; a <= TRAIN.a1 + 0.01; a += 1) TRAIN.pts.push(pol(a, TRAIN.r));
  for (const id of ['tinsel', 'turbine', 'bones']) { const Pth = PATHS[id], q = atR(Pth, TRAIN.r); TRAIN.bridges.push({ a: azOf(q.x, q.z), len: 50 }); }
  for (let a = TRAIN.a0; a < TRAIN.a1 - 0.5; a += 1) {
    const am = a + 0.5; if (TRAIN.bridges.some(b => Math.abs(adiff(am, b.a)) * D2R * (TRAIN.r + UP) < b.len / 2 + 6)) continue;
    const [x0, z0] = pol(a, TRAIN.r), [x1, z1] = pol(a + 1, TRAIN.r), x = (x0 + x1) / 2, z = (z0 + z1) / 2;
    P('train_track', x, z, Math.atan2(x1 - x0, z1 - z0), { length: hyp(x1 - x0, z1 - z0) + 0.4 }, { clear: 0, noCollide: true, track: [x0, z0, x1, z1] });
  }
  for (const b of TRAIN.bridges) { const [x, z] = pol(b.a, TRAIN.r); P('bridge_wood', x, z, (b.a + 90) * D2R, { length: b.len, depth: 14, seed: 190 + (b.a | 0) }, { clear: 0, trainBridge: b, noCollide: true }); }
  { const q = onR('tinsel', TRAIN.r - 40), [x, z] = side(q, 10); P('sign', x, z, q.hd + Math.PI, { text: 'LOW TRESTLE - DUCK!' }); }
  // ===== Turbine Ridge
  for (const [r, k] of [[820, 0], [1080, 1], [1300, 2], [1560, 3], [1760, 4], [2000, 5], [2460, 6], [2640, 7]]) {
    const P0 = PATHS.turbine, q = atR(P0, r), sd = k % 2 ? 1 : -1, [x, z] = side(q, sd * (q.w / 2 + 26));
    if (nearTrail(x, z, 6, ['turbine'])) continue;
    const p = P('wind_turbine', x, z, faceTo(x, z, ...pol(150, 6000)), { seed: 1250 + k, height: 54 + (k % 3) * 6 }, { pad: 0, clear: 8, landmark: k === 3 ? 'Turbine Ridge' : null }); p.beacon = '#E8413C';
  }
  PA('sign', 249, 520, null, { text: 'TURBINE RIDGE' });
  // ===== The Yard (terrain park)
  { const q = onR('park', 1900); P('banner_arch', q.x, q.z, q.hd, { text: 'THE YARD', length: 32 }, { noCollide: true }); }
  { const q = onR('rails', 1916); P('banner_arch', q.x, q.z, q.hd, { text: 'RAIL GARDEN', length: 26 }, { noCollide: true }); }
  { const f = SETPIECES.find(s => s.cannon), u = -f.A + 20; P('banner_arch', f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u, f.hd, { text: 'THE CANNON', length: f.w + 8 }, { noCollide: true }); }
  { const p = PA('ferris_wheel', -20, 2180, (-20 + 90) * D2R, { seed: 1300 }, { pad: 16, clear: 22, landmark: 'The Sky Wheel' }); p.beacon = '#F2C230'; }
  for (const [a, r, s] of [[14, 1900, 1.2], [-14, 1960, 0.9], [24, 2480, 1.1], [-12, 2360, 1], [15, 2300, 0.9], [-17, 2500, 1]])
    { const [x, z] = pol(a, r); if (freeSpot(x, z, 14)) P('circus_tent', x, z, faceTo(x, z, ...pol(0, 2200)), { seed: (x | 0) + (z | 0), scale: s, variant: k2(a) }, { pad: 14, clear: 15 }); }
  for (const f of SETPIECES) if (f.t === 'kicker' && f.H >= 2.5 && !f.natural) P('kicker_deco', f.x - Math.sin(f.hd) * f.L / 2, f.z - Math.cos(f.hd) * f.L / 2, f.hd, { seed: f.z | 0, variant: Math.abs(f.z | 0) % 2, width: f.w + 1, length: f.L, height: f.H }, { clear: 0, noCollide: true, onKicker: f });
  for (const f of SETPIECES) if (f.t === 'mega') P(ARTHAS('mega_kicker_deco') ? 'mega_kicker_deco' : 'kicker_deco', f.x, f.z, f.hd, { seed: f.x | 0, variant: 0, width: f.w + 2, length: f.L, height: f.Hk, text: f.name.toUpperCase() }, { clear: 0, noCollide: true, onMega: f });
  // Rail Garden: v8 lays it as a course (see COURSES.rails)
  for (const [a, r, len, type] of [[-1, 2430, 16, 'rail_flat'], [1.2, 2464, 16, 'rail_candy'], [0, 2524, 22, 'rail_flat'], [3.5, 2480, 14, 'rail_candy'], [7, 2060, 14, 'rail_flat'], [7, 2180, 16, 'rail_candy']]) {
    const [x, z] = pol(a, r); if (!nearTrail(x, z, 1, ['park', 'main', 'rails'])) P(type, x, z, a * D2R, { length: len }, { clear: 1 });
  }
  for (const f of SETPIECES) if (f.t === 'pipe') {
    if (ARTHAS('superpipe_deco')) { const u = f.len / 2; P('superpipe_deco', f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u, f.hd, { length: f.len - 40, width: f.floor + 2 * f.R + 6 }, { clear: 0, noCollide: true, onPipeDeck: 1 }); }
    else for (let u = 30; u <= f.len - 30; u += 34) for (const sd of [-1, 1]) { const ox = Math.cos(f.hd) * sd * 25, oz = -Math.sin(f.hd) * sd * 25; P('flag', f.x + Math.sin(f.hd) * u + ox, f.z + Math.cos(f.hd) * u + oz, 0, { seed: u + sd, color: sd > 0 ? '#C8372D' : '#F2C230' }, { clear: 1, onPipeDeck: sd }); }
    for (const sd of [-1, 1]) { const u = 150, x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * 34, z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * 34; P('crowd', x, z, faceTo(x, z, f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u), { count: 14, seed: 210 + sd }, { clear: 4 }); }
    const u = 4; P('banner_arch', f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u, f.hd, { text: f.name.toUpperCase(), length: 46 }, { noCollide: true }); }
  { const f = SETPIECES.find(s => s.t === 'qp'); P('quarterpipe_face', f.x, f.z, f.hd, { seed: 200, scale: 1.1 }, { clear: 0, onQP: f }); }
  { const f = SETPIECES.find(s => s.cannon); for (const sd of [-1, 1]) { const u = f.G + 50, x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * (f.w / 2 + 40), z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * (f.w / 2 + 40); P('grandstand', x, z, faceTo(x, z, f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u), { seed: 213 + sd }, { pad: 10, clear: 10 }); }
    for (const sd of [-1, 1]) { const x = f.x + Math.cos(f.hd) * sd * (f.w / 2 + 12), z = f.z - Math.sin(f.hd) * sd * (f.w / 2 + 12); P('fireworks_launcher', x, z, 0, { seed: 215 + sd }, { clear: 2 }); P('crowd', x - Math.sin(f.hd) * 10, z - Math.cos(f.hd) * 10, faceTo(x, z, f.x, f.z), { count: 12, seed: 217 + sd }, { clear: 4 }); } }
  for (const [a, r, t] of [[-8, 2000, 'HOT COCOA'], [12, 2000, 'WAFFLES'], [-10, 2480, 'TACOS'], [13, 2560, 'BOARD SHOP']]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 4)) P('shop_stall', x, z, faceTo(x, z, ...pol(0, 2200)), { seed: (x | 0) + (z | 0), variant: 2, text: t }, { clear: 4 }); }
  for (const [a, r] of [[-4, 1920], [6, 1920], [-6, 2520], [10, 2520], [16, 2200], [-16, 2240]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 3)) P('lawn_inflatable', x, z, faceTo(x, z, ...pol(0, 2200)), { seed: (x | 0) + (z | 0), variant: Math.abs((x | 0) + (z | 0)) % 4, scale: 2.2 }, { clear: 4 }); }
  for (let r = 1950; r <= 2500; r += 70) { const q = onR('park', r); P('string_lights', q.x, q.z, q.hd, { length: 32, seed: r }, { clear: 0, noCollide: true }); }
  PA('bus', 24, 2000, null, { seed: 1210, variant: 2 }, { clear: 6 });
  PA('snowcat', -6, 1880, null, { seed: 1211 }, { clear: 6 });
  for (let r = 1940; r <= 2500; r += 50) for (const a of [-9.5, 14]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 2)) P('flag', x, z, 0, { seed: r * 3 + a, color: ['#C8372D', '#F2C230', '#3E7CC4'][(r / 50 | 0) % 3] }, { clear: 1 }); }
  // ===== Cloud Nine
  PA('sign', 352, 640, null, { text: 'CLOUD NINE ◆◆' });
  { const f = megaAtName('Halo Gap'); if (f) for (const sd of [-1, 1]) { const u = f.G + 30, x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * (f.w / 2 + 34), z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * (f.w / 2 + 34); P('crowd', x, z, faceTo(x, z, f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u), { count: 12, seed: 230 + sd }, { clear: 4 }); } }
  { const p = PA('radio_tower', 356, 1500, null, { seed: 231, height: 40 }, { clear: 6, landmark: 'Cloud Nine Mast' }); p.beacon = '#E8413C'; }
  // ===== Cul-de-Sac Hills
  let si = 0;
  for (const rid of ['maple', 'birch', 'cedar']) {
    const RD = ROADS[rid];
    placeAlong(RD, 16, RD.len - 6, 44, 25, (x, z, q, sd) => {
      if (nearTrail(x, z, 10) || nearProp(x, z, 10) || nearRoad(x, z, 12)) return;
      si++;
      const face = faceTo(x, z, q.x, q.z);
      P('house_suburb', x, z, face, { seed: 300 + si, variant: si % 5 }, { pad: 8, clear: 9 });
      const ax = q.dx, az = q.dz, gx = x + ax * 13, gz = z + az * 13;
      if (!nearTrail(gx, gz, 6)) {
        P('garage', gx, gz, face, { seed: 400 + si }, { pad: 5, clear: 5 });
        const [cx, cz] = side(q, sd * 13); if (R() < 0.6) P('car', lerp(gx, cx + ax * 13, 0.55), lerp(gz, cz + az * 13, 0.55), face, { seed: 500 + si, variant: si % 4 }, { clear: 3 });
      }
      const [fx, fz] = side(q, sd * 13.5); P('picket_fence', fx - ax * 4, fz - az * 4, face, { seed: si, length: 12, variant: si % 2 }, { clear: 0 });
      const [mx, mz] = side(q, sd * 9); P('mailbox', mx - ax * 6, mz - az * 6, face, { seed: si }, { clear: 0 });
      if (R() < 0.3) P('lawn_inflatable', x - ax * 9 + (q.x - x) * 0.3, z - az * 9 + (q.z - z) * 0.3, face, { seed: 600 + si, variant: si % 4 }, { clear: 3 });
      const bx = x - (q.x - x) * 0.75, bz = z - (q.z - z) * 0.75;
      if (R() < 0.45 && !nearTrail(bx, bz, 8)) P('pool_frozen', bx, bz, face, { seed: 700 + si }, { pad: 7, clear: 7 });
    });
    for (let s = 10, k = 0; s < RD.len; s += 64, k++) { const q = pathAt(RD, s), [x, z] = side(q, (k % 2 ? 1 : -1) * 9); if (!nearTrail(x, z, 1) && !nearProp(x, z, 1)) P('lamp_post', x, z, q.hd, { seed: 800 + k }, { clear: 1 }); }
  }
  { const p = PA('blimp_wreck', 290, 2380, (290 + 70) * D2R, { seed: 1400 }, { clear: 26, landmark: 'The Skyhook Blimp' }); p.beacon = '#E8413C'; }
  PA('sign', 274, 1920, null, { text: 'CUL-DE-SAC HILLS' });
  PA('lawn_inflatable', 262, 2360, null, { seed: 2002, variant: 1, scale: 4 }, { clear: 10, landmark: 'The Giant Yeti' });
  PA('bus', 258, 2264, null, { seed: 800 }, { clear: 6 });
  // ===== Bottom Town
  PA('lodge', -10, 3400, null, { seed: 1000 }, { pad: 24, clear: 26, landmark: 'Bottom Town Lodge' });
  { const c = pol(2, 3196); for (const [du, dv] of [[-50, -58], [-50, 58], [24, -62], [24, 62]]) { const a0 = 2 * D2R, x = c[0] + Math.sin(a0) * du + Math.cos(a0) * dv, z = c[1] + Math.cos(a0) * du - Math.sin(a0) * dv; P('grandstand', x, z, faceTo(x, z, c[0] + Math.sin(a0) * du, c[1] + Math.cos(a0) * du), { seed: (x | 0) + (z | 0) }, { pad: 10, clear: 10 }); }
    for (const [du, dv] of [[-70, -36], [-70, 36], [48, -80], [48, 80], [64, -30], [64, 30]]) { const a0 = 2 * D2R, x = c[0] + Math.sin(a0) * du + Math.cos(a0) * dv, z = c[1] + Math.cos(a0) * du - Math.sin(a0) * dv; P('fireworks_launcher', x, z, 0, { seed: (x | 0) * 3 + (z | 0) }, { clear: 2 }); }
    for (const [du, dv] of [[-30, -84], [-30, 84], [70, -60], [70, 60]]) { const a0 = 2 * D2R, x = c[0] + Math.sin(a0) * du + Math.cos(a0) * dv, z = c[1] + Math.cos(a0) * du - Math.sin(a0) * dv; P('floodlight', x, z, faceTo(x, z, ...c), { seed: (x | 0) + 7 }, { clear: 2 }); } }
  { const q = onR('main', 3090); P('banner_arch', q.x, q.z, q.hd, { text: 'BOTTOM TOWN', length: 40 }, { noCollide: true }); for (const sd of [-1, 1]) { const [x, z] = side(q, sd * 26); P('crowd', x, z, faceTo(x, z, q.x, q.z), { count: 18, seed: 1010 + sd }, { clear: 4 }); } }
  { const c = pol(13, 3304); for (let du = -40, k = 0; du <= 40; du += 12) for (const dv of [-18, 18]) { k++; if (R() < 0.8) { const a0 = 13 * D2R; P('car', c[0] + Math.sin(a0) * du + Math.cos(a0) * dv, c[1] + Math.cos(a0) * du - Math.sin(a0) * dv, a0 + (dv > 0 ? Math.PI / 2 : -Math.PI / 2), { seed: 1100 + k, variant: k % 4 }, { clear: 3 }); } } }
  PA('bus', 20, 3360, (20 + 90) * D2R, { seed: 1200 }, { clear: 6 }); PA('bus', 8, 3376, (8 + 90) * D2R, { seed: 1201, variant: 1 }, { clear: 6 });
  P('gondola_station', ...GONDOLA.stations[2], faceTo(...GONDOLA.stations[2], ...GONDOLA.stations[1]), { seed: 42, variant: 2 }, { clear: 16 });
  const LR = ROADS.lodge_rd;
  placeAlong(LR, 12, LR.len - 8, 26, 19, (x, z, q) => { if (rOf(x, z) < 3360 || nearProp(x, z, 9)) return; P('house_wood', x, z, faceTo(x, z, q.x, q.z), { seed: 1300 + (x | 0), variant: Math.abs(x | 0) & 3 }, { pad: 8, clear: 9 }); });
  for (let s = 6, k = 0; s < LR.len; s += 34, k++) { const q = pathAt(LR, s), [x, z] = side(q, -9); P('lamp_post', x, z, q.hd, { seed: 1350 + k }, { clear: 1 }); }
  for (const [a, r] of [[-22, 3300], [-26, 3360], [-18, 3420], [24, 3420], [28, 3360], [-30, 3250]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 8)) P(a < 0 ? 'house_wood' : 'cabin_log', x, z, faceUp(x, z) + Math.PI, { seed: 1360 + a }, { pad: 8, clear: 9 }); }
  PA('water_tower', -24, 3300, null, { seed: 1400 }, { pad: 7, clear: 8 });
  PA('billboard', -9, 3120, null, { text: 'FINISH!' }, { clear: 8 });
  PA('snowcat', 18, 3260, null, { seed: 1401 }, { clear: 6 });
  for (const [a, r] of [[-5, 3120], [8, 3130], [-14, 3240], [15, 3250]]) { const [x, z] = pol(a, r); if (freeSpot(x, z, 1)) P('flag', x, z, 0, { seed: a * 7, color: '#3E7CC4' }, { clear: 1 }); }
  // ===== Valley Loop: lamp posts all the way round
  { const LP = PATHS.loop; for (let s = 20, k = 0; s < LP.len - 10; s += 220, k++) { const q = pathAt(LP, s), [x, z] = side(q, (k % 2 ? 1 : -1) * 16); if (nearTrail(x, z, 2, ['loop']) || nearRoad(x, z, 2) || nearProp(x, z, 3)) continue; P('lamp_post', x, z, q.hd, { seed: 1500 + k }, { clear: 1 }); } }
  // ===== landmark snowman near the gondola line
  PA('snowman', 30, 760, null, { seed: 2001, scale: 5 }, { clear: 10, landmark: 'Big Frosty' });
  // ===== trail marker poles and snow fences on fast bends
  // trail edges: v8 marks every run with continuous edge poles (dressCourses)
  for (const id of ['main', 'ridge', 'culdesac', 'icicle', 'turbine', 'halo']) {
    const Pth = PATHS[id];
    for (let s = 60; s < Pth.len - 60; s += 14) {
      const a = pathAt(Pth, s - 14), b = pathAt(Pth, s + 14), turn = a.dx * b.dz - a.dz * b.dx;
      if (Math.abs(turn) < 0.12) continue;
      const q = pathAt(Pth, s), sd = turn > 0 ? -1 : 1, [x, z] = side(q, sd * (q.w / 2 + 6));
      if (nearRoad(x, z, 6) || nearCanyon(x, z, 2) || nearProp(x, z, 4) || nearTrail(x, z, 2, [id])) continue;
      P('fence', x, z, q.hd + Math.PI / 2, { seed: s | 0, length: 10 }, { clear: 2, noCollide: true });
    }
  }
  for (const r of [1300, 1540]) { const q = onR('tinsel', r); for (const sd of [-1, 1]) { const [x, z] = side(q, sd * 9); P('dead_tree', x, z, q.hd + Math.PI / 2, { seed: r + sd }, { clear: 0, noCollide: true, log: true }); } }
  // ===== bridges (rideable decks)
  for (const d of DECK_DEFS) P('bridge_wood', d.x, d.z, d.hd, { length: Math.round(d.len / (d.w / 5)), depth: 10, seed: 950, scale: d.w / 5 }, { clear: 0, deckBridge: d });
}
const megaAtName = name => SETPIECES.find(f => f.t === 'mega' && f.name === name);
const k2 = a => Math.abs(Math.round(a)) % 2;
let ARTTYPES = null; const ARTHAS = t => !!(ARTTYPES && ARTTYPES.has(t));

// ------------------------------------------------------------------ authoring: scatter regions (forests, rocks)
// regions in polar form: {a, r, dr, dt, step, types:[[type, weight]], scale:[a,b], margin, maxSlope}
const SCATTER_REGIONS = [
  // Pinecrest Woods (dense)
  { a: 230, r: 2000, dr: 860, dt: 700, step: 13, types: [['pine', 5], ['pine_snowy', 4], ['dead_tree', 0.4], ['bush', 0.6]], scale: [0.9, 1.6], margin: 5, maxSlope: 0.95 },
  { a: 210, r: 2500, dr: 440, dt: 320, step: 17, types: [['pine', 3], ['pine_snowy', 2], ['bush', 0.5]], scale: [0.9, 1.5], margin: 6 },
  { a: 256, r: 1800, dr: 520, dt: 260, step: 22, types: [['pine_snowy', 3], ['pine', 2]], scale: [0.9, 1.4], margin: 8 },
  // village woods, park edges
  { a: 50, r: 1760, dr: 320, dt: 600, step: 19, types: [['pine_snowy', 3], ['pine', 2], ['bush', 0.5]], scale: [0.9, 1.4], margin: 6 },
  { a: 70, r: 1240, dr: 240, dt: 240, step: 22, types: [['pine_snowy', 3], ['dead_tree', 0.3]], scale: [0.8, 1.3], margin: 6 },
  { a: 0, r: 2700, dr: 240, dt: 760, step: 20, types: [['pine', 2], ['pine_snowy', 2]], scale: [0.9, 1.4], margin: 8 },
  { a: 30, r: 2400, dr: 360, dt: 280, step: 19, types: [['pine', 2], ['pine_snowy', 2], ['bush', 0.6]], scale: [0.9, 1.4], margin: 7 },
  { a: -30, r: 2300, dr: 500, dt: 320, step: 19, types: [['pine', 2], ['pine_snowy', 2]], scale: [0.9, 1.4], margin: 7 },
  // suburb yards and edges
  { a: 276, r: 2520, dr: 460, dt: 660, step: 28, types: [['pine', 2], ['pine_snowy', 2], ['bush', 2]], scale: [0.7, 1.2], margin: 5 },
  { a: 300, r: 2400, dr: 400, dt: 240, step: 18, types: [['pine', 3], ['pine_snowy', 2], ['dead_tree', 0.4]], scale: [0.9, 1.5], margin: 6 },
  // canyon rim scrub, quarry
  { a: 95, r: 2000, dr: 840, dt: 600, step: 21, types: [['dead_tree', 2], ['bush', 2], ['pine', 1.2], ['rock', 1.5], ['boulder', 0.7]], scale: [0.8, 1.4], margin: 5 },
  { a: 119, r: 2600, dr: 520, dt: 300, step: 26, types: [['rock', 3], ['boulder', 1.5], ['dead_tree', 1], ['bush', 1]], scale: [0.8, 1.6], margin: 6 },
  // Signal Ridge flanks (sparse, wind-blasted)
  { a: 140, r: 1800, dr: 700, dt: 520, step: 28, types: [['pine_snowy', 2], ['rock', 1], ['dead_tree', 0.5]], scale: [0.8, 1.3], margin: 10 },
  // Razorback lower slopes
  { a: 190, r: 2500, dr: 440, dt: 520, step: 19, types: [['pine_snowy', 3], ['pine', 2], ['rock', 0.5]], scale: [0.9, 1.5], margin: 6 },
  // v15: the Crown icefall all the way round, woods along Bonk City, Frostland, the Boneyard and Aurora Gully
  { a: 0, r: -60, dr: 380, dt: 3000, step: 32, types: [['serac', 4], ['ice_crystal', 1.4], ['rock', 0.5], ['cliff_rock', 0.4]], scale: [0.8, 2.3], margin: 9 },
  { a: 82, r: 2300, dr: 700, dt: 240, step: 19, types: [['pine_snowy', 3], ['pine', 3], ['bush', 0.5]], scale: [0.9, 1.6], margin: 8 },
  { a: 61, r: 2350, dr: 620, dt: 200, step: 20, types: [['pine_snowy', 3], ['pine', 3]], scale: [0.9, 1.5], margin: 9 },
  { a: 300, r: 2100, dr: 900, dt: 420, step: 21, types: [['dead_tree', 2], ['pine_snowy', 2.4], ['pine', 1], ['bush', 0.6]], scale: [0.8, 1.5], margin: 9 },
  { a: 210, r: 1900, dr: 760, dt: 330, step: 22, types: [['dead_tree', 3], ['rock', 1.4], ['boulder', 0.7], ['pine_snowy', 1]], scale: [0.9, 1.7], margin: 8 },
  { a: 338, r: 2450, dr: 620, dt: 330, step: 18, types: [['pine_snowy', 4], ['pine', 2]], scale: [1, 1.8], margin: 8 },
  { a: 163, r: 2550, dr: 560, dt: 420, step: 20, types: [['pine_snowy', 3], ['pine', 2]], scale: [0.9, 1.6], margin: 12 },
  { a: 172, r: 1500, dr: 700, dt: 260, step: 30, types: [['rock', 2], ['pine_snowy', 2], ['boulder', 1]], scale: [0.8, 1.6], margin: 12 },
  // alpine rocks and ice
  { a: 0, r: 480, dr: 400, dt: 1520, step: 38, types: [['rock', 3], ['boulder', 1], ['cliff_rock', 0.5]], scale: [0.9, 1.8], margin: 6 },
  { a: 322, r: 1120, dr: 600, dt: 520, step: 32, types: [['ice_crystal', 3], ['rock', 1], ['boulder', 0.5]], scale: [0.8, 1.8], margin: 6 },
  { a: 84, r: 720, dr: 380, dt: 320, step: 30, types: [['ice_crystal', 4], ['rock', 1]], scale: [1, 2.2], margin: 6 },
  { a: 186, r: 1200, dr: 720, dt: 480, step: 30, types: [['rock', 2], ['boulder', 1], ['cliff_rock', 0.6]], scale: [0.8, 1.5], margin: 6 },
  { a: 352, r: 1200, dr: 500, dt: 400, step: 36, types: [['rock', 2], ['boulder', 1], ['pine_snowy', 1]], scale: [0.8, 1.5], margin: 8 },
];
// the forest belt in the valley and on the rim hills, all the way round
const BELT = { r0: 3260, r1: 3800, step: 24, types: [['pine', 3], ['pine_snowy', 3], ['dead_tree', 0.2]], scale: [1.1, 2], margin: 7, maxSlope: 1.1 };

// ------------------------------------------------------------------ v8 COURSES (SSX On Tour style)
// Every run is a designed course: a hand-written sequence of hits laid along the trail at an arcade rhythm (something to
// hit every ~3-5 s at speed), alternate lines that split off and rejoin, section identities with their own dressing, a
// clearly marked edge, and sculpted natural terrain around it. Feature tokens:
//   RO rollers | K1 K2 K3 kickers | H< H> hips | W< W> wall rides | SP spine + spine rail | GAP gap over a trench
//   TUN snow-shed tunnel | BUS CNT CAR half-buried ride-on boxes | BX box | RD down rail (RD2 pair) | RK kinked rail
//   RB rainbow rail | RL long rail | LOG log / pipe rail | GAN gantry (ride under) | CYD container corridor
//   BST boost pad + ring line | LIP wind lip | DROP ledge drop | PIL pillow field beside the run
// A trailing < or > picks the lane (left / right); mirrored on every second pass through the sequence.

// ---- alternate lines: split off a parent run and rejoin it further down
const ALT_DEFS = [
  { id: 'gondola_cut', name: 'Gondola Cut', parent: 'main', r0: 560, r1: 1040, side: -1, off: 62, width: 22, difficulty: 2, theme: 'park', color: '#FF8A3D',
    blurb: 'Rail line under the gondola: down rails, a kinked rail and a rainbow, back into the Grand Tour above the village.', seq: ['RD<', 'RK>', 'BX<', 'RB>', 'RD2', 'RL<'], gap: 34 },
  { id: 'container_yard', name: 'Container Yard', parent: 'main', r0: 2560, r1: 3000, side: 1, off: 64, width: 24, difficulty: 2, theme: 'industrial', color: '#4E8F8C',
    blurb: 'Through the stacked containers above Bottom Town: container boxes, a corridor and the Bus Gap.', seq: ['CYD', 'CNT', { k: 'GAP', name: 'Bus Gap', fill: 'bus' }, 'RD>', 'CNT'], gap: 40 },
  { id: 'cloud_gap', name: 'Gap Alley', parent: 'skyline', r0: 1420, r1: 1960, side: -1, off: 60, width: 24, difficulty: 3, theme: 'park', color: '#F2C230',
    blurb: 'A string of gaps beside the Cloud Nine Line: trench gaps, a step-down and a hip back in.', seq: [{ k: 'GAP', name: 'Cloud Gap', fill: 'containers' }, 'RO', { k: 'GAP', name: 'Double Trouble', fill: 'none' }, 'H>'], gap: 46 },
  { id: 'dish_garden', name: 'Dish Garden', parent: 'ridge', r0: 2200, r1: 2760, side: 1, off: 66, width: 24, difficulty: 2, theme: 'industrial', color: '#6FB3D9',
    blurb: 'Off the end of Signal Ridge through the maintenance yard: pipes, boxes and the cable-trench gap.', seq: ['GAN', 'LOG>', 'CNT', 'RK<', { k: 'GAP', name: 'Cable Trench', fill: 'pipes' }, 'BX>'], gap: 36 },
  { id: 'service_tunnel', name: 'Service Tunnel', parent: 'turbine', r0: 1560, r1: 2080, side: -1, off: 62, width: 22, difficulty: 2, theme: 'industrial', color: '#9FB3C8',
    blurb: 'Under the wind farm: through the service tunnel, out across the pipe rails and back onto Turbine Ridge.', seq: ['RD>', { k: 'TUN', name: 'Service Tunnel', len: 90 }, 'LOG<', 'W>', 'BX<'], gap: 36 },
  { id: 'backyards', name: 'Backyard Line', parent: 'culdesac', r0: 2180, r1: 2700, side: 1, off: 60, width: 22, difficulty: 2, theme: 'suburb', color: '#E58C76',
    blurb: 'Fence rails, buried cars and the pool-to-garage gap behind the houses.', seq: ['RL<', 'CAR', { k: 'GAP', name: 'Garage Gap', fill: 'cars' }, 'RD>', 'CAR'], gap: 34 },
  { id: 'ice_wall', name: 'Ice Wall', parent: 'icicle', r0: 2000, r1: 2520, side: -1, off: 62, width: 24, difficulty: 3, theme: 'ice', color: '#BFE6F2',
    blurb: 'Blue-ice walls on both sides: wall ride left, wall ride right, then a spine over the moraine.', seq: ['W<', 'W>', 'SP', 'W<', 'K2'], gap: 30 },
  { id: 'pillow_line', name: 'Pillow Line', parent: 'pratfall', r0: 2240, r1: 2760, side: 1, off: 58, width: 24, difficulty: 3, surf: 1, theme: 'backcountry', color: '#7E8FB8',
    blurb: 'Deep powder pillows, a wind lip and a ledge drop beside the Razorback Freeride.', seq: ['PIL', 'LIP', 'DROP', 'PIL', 'LIP'], gap: 40 },
  { id: 'log_run', name: 'Log Run', parent: 'tinsel', r0: 1880, r1: 2380, side: -1, off: 44, width: 14, difficulty: 2, surf: 0, theme: 'forest', color: '#8A5A3B',
    blurb: 'Tight tree line with log rails, berms and a stump drop.', seq: ['LOG', 'W>', 'LOG<', 'W<', 'K1'], gap: 30 },
  { id: 'serac_slot', name: 'Serac Slot', parent: 'glacier', r0: 300, r1: 720, side: 1, off: 50, width: 22, difficulty: 3, surf: 2, theme: 'ice', color: '#6FB3D9',
    blurb: 'Between the seracs: ice walls and a serac gap.', seq: ['W>', { k: 'GAP', name: 'Serac Gap', fill: 'ice' }, 'W<'], gap: 30 },
  { id: 'quarry_cut', name: 'Conveyor Line', parent: 'quarry', r0: 2000, r1: 2460, side: -1, off: 52, width: 20, difficulty: 2, surf: 3, theme: 'industrial', color: '#8E7A6A',
    blurb: 'Under the old conveyor: pipe rails, an ore-cart box and a container corridor.', seq: ['LOG>', 'CYD', 'BX<', 'CNT'], gap: 34 },
];
// ---- secret lines: unmarked loops off the main runs. Two small gold flags at the turn-off are the only hint.
const SECRET_DEFS = [
  { id: 'cathedral', name: 'The Blue Cathedral', parent: 'strip', r0: -230, r1: 250, side: 1, off: 84, theme: 'ice', surf: 2, note: 'an ice cave the ski patrol denies' },
  { id: 'penguins', name: 'Penguin Parliament', parent: 'ridge', r0: 220, r1: 720, side: -1, off: 100, theme: 'ice', note: 'the motion carries' },
  { id: 'shrine', name: 'The Red Gates', parent: 'culdesac', r0: 280, r1: 800, side: 1, off: 100, theme: 'backcountry', note: 'bow, then send it' },
  { id: 'yeti', name: "Yeti's Man Cave", parent: 'mach', r0: 480, r1: 1000, side: -1, off: 110, theme: 'backcountry', note: 'he is not mad, just disappointed' },
  { id: 'moontub', name: 'Moon Tub', parent: 'tinsel', r0: 1230, r1: 1760, side: 1, off: 110, theme: 'forest', note: 'clothing optional, helmet required' },
  { id: 'stash', name: 'The Locals Stash', parent: 'main', r0: 1720, r1: 2130, side: 1, off: 100, theme: 'park', note: 'you did not see this' },
  { id: 'liftline', name: 'The Forgotten Lift', parent: 'aurora', r0: 2170, r1: 2720, side: 1, off: 100, theme: 'forest', note: 'still waiting for the 4 pm chair' },
  { id: 'saucer', name: 'The Lost Saucer', parent: 'pratfall', r0: 2330, r1: 2860, side: -1, off: 110, theme: 'forest', note: 'weather balloon' },
  { id: 'ghosttrain', name: 'Ghost Train', parent: 'bones', r0: 2360, r1: 2880, side: 1, off: 100, theme: 'forest', note: 'delayed since 1974' },
  { id: 'drivein', name: 'Sunset Drive-In', parent: 'coaster', r0: 2380, r1: 2900, side: -1, off: 110, theme: 'suburb', note: 'tonight: static' },
  { id: 'galleon', name: 'The Frozen Galleon', parent: 'icicle', r0: 2470, r1: 3000, side: 1, off: 110, theme: 'ice', surf: 2, note: 'wrong mountain, captain' },
  { id: 'stones', name: 'Stoned Henge', parent: 'mach', r0: 2580, r1: 3030, side: 1, off: 110, theme: 'backcountry', note: 'nobody remembers building it' },
];
for (const d of SECRET_DEFS) ALT_DEFS.push(Object.assign({ width: 15, difficulty: 2, color: '#F2C230', secret: true, blurb: d.note, seq: ['K1', 'RO'], gap: 60 }, d));
for (const a of ALT_DEFS) {
  const par = TRAIL_DEFS.find(t => t.id === a.parent);
  TRAIL_DEFS.push(Object.assign({ surf: par.surf, smooth: 36, bankK: 10, minSlope: 0.05, crest: 160, from: par.from, to: par.to, alt: true }, a));
}
// alternate line centre line: the parent offset sideways with smooth split / rejoin ramps
function altXZ(t) {
  const Pp = PATHS[t.parent], s0 = sAtR(Pp, t.r0), s1 = sAtR(Pp, t.r1), L = s1 - s0, ramp = t.secret ? L * 0.47 : Math.min(170, L * 0.32), out = [];
  const sm = x => { x = clamp(x, 0, 1); return x * x * x * (x * (x * 6 - 15) + 10); };
  for (let k = 0, n = Math.ceil(L / 14); k <= n; k++) {
    const s = s0 + L * k / n, q = pathAt(Pp, s), o = t.side * t.off * sm((s - s0) / ramp) * sm((s1 - s) / ramp);
    out.push([q.x + q.dz * o, q.z - q.dx * o]);
  }
  t.s0p = s0; t.s1p = s1; t.ramp = ramp;
  return out;
}

// ---- course scripts for every run (gap = metres of open snow between one hit's footprint and the next)
const COURSES = {
  main: { gap: 62, theme: 'resort', lights: 1, sections: [[-620, 'The Crown', 'ice'], [130, 'Summit Deck', 'resort'], [640, 'Gondola Bowl', 'resort'], [1180, 'Alpenglow Main Street', 'village'], [1640, 'Yard Run', 'park'], [2320, 'Bottom Town Sprint', 'resort']],
    seq: ['K2', 'RO', 'RD2', 'W>', 'K1', 'GAN', 'BX<', 'H>', 'RO', 'K3', 'RK<', 'W<', 'BUS', 'RB>', 'SP', 'K2', 'CNT', { k: 'TUN', name: 'Gondola Snowshed', len: 80 }, 'BST', 'RL>', { k: 'GAP', name: 'Big Dig', fill: 'bus' }] },
  skyline: { gap: 70, theme: 'park', lights: 1, sections: [[-620, 'The Crown', 'ice'], [130, 'Cloud Nine Drop', 'backcountry'], [1000, 'Cloud Nine Shoulder', 'park'], [2000, 'Cannon Run-in', 'park']],
    seq: ['K3', 'RO', 'H>', 'K2', 'RL<', 'W>', 'K3', 'H<', 'RO', 'BST', 'RD2'] },
  halo: { gap: 70, theme: 'park', sections: [[-620, 'The Crown', 'ice'], [130, 'Halo Drop', 'backcountry'], [900, 'Halo Shoulder', 'park']], seq: ['K2', 'RO', 'H<', 'K3', 'RD>', 'W<', 'BX>'] },
  park: { gap: 20, theme: 'park', lights: 1, seq: ['RK<', 'BX>', 'RB<', 'RD>'] },
  rails: { gap: 16, theme: 'park', lights: 1, start: 40, seq: ['RD<', 'RK>', 'BX<', 'RB>', 'RL<', 'BX>', 'RK<', 'RD2', 'RB<', 'BUS'] },
  glacier: { gap: 56, theme: 'ice', sections: [[-620, 'The Crown', 'ice'], [130, 'Skyfall Glacier', 'ice']], seq: ['K2', { k: 'TUN', name: 'Throat of the Glacier', len: 90 }, 'W>', { k: 'GAP', name: 'Mind the Crevasse', fill: 'ice' }, 'RO', 'H<', 'W<', 'RO', 'K1'] },
  ridge: { gap: 60, theme: 'industrial', lights: 1, sections: [[-620, 'The Crown', 'ice'], [130, 'Signal Ridge', 'backcountry'], [820, 'The Array', 'industrial'], [2000, 'Relay Yard', 'industrial']],
    seq: ['GAN', 'K2', 'RD2', 'CNT', 'W>', 'RO', 'K3', 'BX<', 'CYD', 'H>', 'RK>', { k: 'TUN', name: 'Dish Tunnel', len: 80 }, 'RO', 'BUS', 'K2', 'RB<', 'W<'] },
  gulch: { gap: 52, theme: 'canyon', canyonOk: 1, sections: [[1060, 'Slush Gulch', 'canyon']], seq: ['RO', 'LOG', 'K1', 'BUS', 'RD>', 'RO', { k: 'TUN', name: 'Mine Tunnel', len: 70, mine: 1 }, 'LOG<', 'K2'] },
  quarry: { gap: 52, theme: 'industrial', lights: 1, sections: [[1620, 'Ironside Quarry', 'industrial']], seq: ['CNT', 'K1', 'RD<', 'CYD', 'RO', 'BX>', 'W<', 'LOG>'] },
  pratfall: { gap: 72, theme: 'backcountry', sections: [[-620, 'The Crown', 'ice'], [130, 'Razorback Bowl', 'backcountry'], [1500, 'Knife Edge', 'backcountry']], seq: ['LIP', 'PIL', 'RO', 'DROP', 'LIP', 'PIL', 'W>', 'RO', 'H<'] },
  tinsel: { gap: 52, theme: 'forest', sections: [[-620, 'The Crown', 'ice'], [130, 'Pinecrest Top', 'backcountry'], [1040, 'Pinecrest Glades', 'forest']], seq: ['LOG', 'RO', 'W>', 'K1', 'LOG<', 'RO', 'W<', 'H>'] },
  turbine: { gap: 64, theme: 'industrial', lights: 1, sections: [[-620, 'The Crown', 'ice'], [230, 'Turbine Ridge', 'backcountry'], [1000, 'Wind Farm', 'industrial']], seq: ['K2', 'RD2', 'RO', 'GAN', 'W<', 'K2', 'RK>', 'RO', 'CNT', 'H>', 'BX<'] },
  culdesac: { gap: 60, theme: 'suburb', lights: 1, sections: [[-620, 'The Crown', 'ice'], [130, 'West Face', 'resort'], [1760, 'Cul-de-Sac Hills', 'suburb']], seq: ['CAR', 'K2', 'RD<', 'RO', 'W>', 'BUS', 'H<', 'RO', 'BX>', 'K1', 'CAR', 'W<', 'RL>'] },
  chutes: { gap: 50, theme: 'backcountry', seq: ['PIL', 'RO', 'LIP', 'PIL'] },
  icicle: { gap: 64, theme: 'ice', lights: 1, sections: [[-620, 'The Crown', 'ice'], [130, 'Icicle Bowl', 'ice'], [1900, 'Frostbite Run', 'ice']], seq: ['K2', 'W<', 'RO', 'RD>', 'H>', 'W>', 'K3', 'RO', 'BX<', 'BST'] },
  mach: { gap: 120, theme: 'speed', lights: 1, sections: [[-620, 'The Crown', 'ice'], [150, 'Terminal Velocity', 'speed'], [2000, 'Red Line', 'speed']], seq: ['BST', 'RO', 'BST', 'K3', 'BST', 'RO', 'GAN', 'BST', 'K2'] },
  strip: { gap: 62, theme: 'resort', lights: 1, sections: [[-620, 'The Crown', 'ice'], [200, 'Uptown Express', 'resort']], seq: ['K2', 'W>', 'RO', 'BST', 'H<', 'RD2', 'K3', 'W<', 'RO', { k: 'GAP', name: 'Toll Booth', fill: 'cars' }] },
  bonk: { gap: 10, theme: 'city', lights: 1, start: 40, seq: ['RD2', 'BX<', 'RB>', 'RK2', 'BX>', 'RD2'] },
  bonkjib: { gap: 9, theme: 'city', lights: 1, start: 40, seq: ['RL<', 'BUS', 'K1', 'RK>', 'W<', 'BX2', 'K2', 'CNT', 'RB<', 'K1', 'RL2', 'W>', 'K2', 'SP', 'RK<', 'CAR', 'BX>', 'K2', 'LOG2'] },
  bonkpipe: { gap: 14, theme: 'city', lights: 1, start: 40, seq: ['RB2', 'K2', 'BX2'] },
  coaster: { gap: 54, theme: 'carnival', lights: 1, sections: [[-620, 'The Crown', 'ice'], [200, 'Clown Alley', 'backcountry'], [1180, 'Frostland', 'carnival']], seq: ['K2', 'RO', 'W>', 'BX<', 'H<', 'RB2', 'RO', 'K2', 'W<', 'BST'] },
  bones: { gap: 56, theme: 'bones', sections: [[-620, 'The Crown', 'ice'], [200, 'Spire Traverse', 'backcountry'], [1150, 'The Boneyard', 'bones']], seq: ['K2', 'RO', 'H>', 'LOG<', 'W<', 'K2', 'RO', 'LOG2', 'H<', 'W>'] },
  aurora: { gap: 50, theme: 'ice', canyonOk: 1, lights: 1, sections: [[-620, 'The Crown', 'ice'], [200, 'Aurora Drop', 'ice'], [1000, 'Aurora Gully', 'aurora']], seq: ['W<', 'K2', 'RO', { k: 'TUN', name: 'The Blue Tube', len: 80 }, 'W>', 'H<', 'RO', 'K1', 'RD>', 'SP'] },
  rooftop: { gap: 30, theme: 'village', seq: ['RD<', 'BX>'] },
  highroad: { gap: 150, theme: 'cat', seq: ['RO', 'BX>', 'RO', 'K1'] },
  cloudroad: { gap: 150, theme: 'cat', seq: ['RO', 'RD<', 'RO', 'K1'] },
  jester: { gap: 140, theme: 'cat', seq: ['RO', 'BX<', 'K1'] },
  eastcat: { gap: 150, theme: 'cat', seq: ['RO', 'RD>', 'RO', 'K1', 'RO', 'BX<'] },
  westcat: { gap: 150, theme: 'cat', seq: ['RO', 'BX>', 'RO', 'K1', 'RO', 'RD<'] },
  lowline: { gap: 150, theme: 'cat', seq: ['RO', 'K1', 'RO', 'BX<'] },
  loop: { gap: 240, theme: 'cat', seq: ['RO', 'K1', 'RO', 'BX>', 'RO', 'W<'] },
};
for (const a of ALT_DEFS) COURSES[a.id] = { gap: a.gap, theme: a.theme, seq: a.seq, alt: true, sections: [[0, a.name, a.theme]] };

// footprints [before, after] along the trail (metres)
const FOOT = { RO: [14, 76], K1: [12, 40], K2: [15, 52], K3: [19, 66], H: [14, 40], W: [16, 76], SP: [16, 66], GAP: [18, 70], TUN: [26, 100], BUS: [6, 24],
  CNT: [6, 24], CAR: [6, 14], BX: [6, 20], RD: [6, 26], RK: [6, 30], RB: [6, 26], RL: [6, 44], LOG: [6, 22], GAN: [8, 14], CYD: [6, 64], BST: [4, 76], LIP: [14, 40], DROP: [10, 46], PIL: [4, 30] };
const KNAMES = { resort: ['Booter', 'Step-Up', 'Table Top', 'Corduroy Kicker', 'Send Ramp'], park: ['Pro Jump', 'Money Booter', 'Big Table', 'Sky Ramp', 'Launch Pad'], industrial: ['Pallet Kicker', 'Crate Jump', 'Rebar Ramp', 'Loading Dock'],
  backcountry: ['Wind Lip', 'Natural Hip', 'Cornice Kick', 'Pow Booter'], forest: ['Stump Jump', 'Root Kicker', 'Log Booter'], ice: ['Ice Ramp', 'Serac Kicker', 'Crystal Jump'], canyon: ['Slush Ramp', 'Mud Booter'],
  suburb: ['Driveway Kicker', 'Snowbank Hit', 'Hedge Hop'], village: ['Chalet Hop'], cat: ['Cat-Track Hop', 'Side Hit'], speed: ['Afterburner', 'Mach One', 'Speed Bump'], city: ['Kerb Hop', 'Loading Bay'], carnival: ['Whoopee Ramp', 'Bumper Hop', 'Ticket Booth'], bones: ['Femur Flip', 'Vertebreaker'], aurora: ['Glow Stick', 'Prism Pop'] };
const COURSE_RAILS = [];   // { pts: [[x, z, h, mode]], kind, color, name }  mode 'g' = ground + h, 'p' = previous point + h
const RING_REQ = [];       // rings whose height needs the finished terrain: { x, z, up, name, big }
const MARKERS = [];        // edge poles { x, z, color, flag }
const COURSE_LOG = {};     // per trail: list of placed hits
const COURSE_SECTIONS = [];
const RAIL_COL = { rail: '#C8372D', box: '#F2C230', log: '#8A5A3B', pipe: '#9FB3C8', kink: '#3E7CC4', rainbow: '#E8413C', ice: '#6FB3D9', fence: '#F6F0E1', coaster: '#FF2FB9' };

function trailOcc(id, why) {
  const Pth = PATHS[id], def = TRAIL_DEFS.find(t => t.id === id), spec = COURSES[id], n = Math.ceil(Pth.len / 4) + 1, occ = new Uint8Array(n);
  const block = (a, b, r) => { if (why) why.push([Math.round(a), Math.round(b), r]); for (let i = Math.max(0, Math.floor(a / 4)); i <= Math.min(n - 1, Math.ceil(b / 4)); i++) occ[i] = 1; };
  const family = [id]; if (def.alt) family.push(def.parent); for (const a of ALT_DEFS) if (a.parent === id) family.push(a.id);
  const hw = def.width / 2;
  if (def.alt) { block(0, def.ramp * 0.55, 'split'); block(Pth.len - def.ramp * 0.55, Pth.len, 'join'); }
  if (def.secret) block(Pth.len / 2 - 40, Pth.len / 2 + 40, 'secret');
  block(0, 50, 'start'); block(Pth.len - 60, Pth.len, 'end');
  let bx0 = 1e9, bz0 = 1e9, bx1 = -1e9, bz1 = -1e9; for (let i = 0; i < Pth.n; i += 4) { bx0 = Math.min(bx0, Pth.X[i]); bx1 = Math.max(bx1, Pth.X[i]); bz0 = Math.min(bz0, Pth.Z[i]); bz1 = Math.max(bz1, Pth.Z[i]); }
  for (let i = 0; i < n; i++) {
    const s = i * 4, q = pathAt(Pth, s);
    if (hyp(q.x, q.z) < 230) { occ[i] = 1; continue; }
    if (nearTrail(q.x, q.z, hw + 10, family)) { block(s - 24, s + 24, 'trail'); continue; }
    if (!spec.canyonOk && nearCanyon(q.x, q.z, 0)) { block(s, s, 'canyon'); continue; }
    if (nearRoad(q.x, q.z, hw + 4, true)) block(s - 16, s + 16, 'road');
  }
  for (const f of SETPIECES) {
    let px, pz, b, a;
    if (f.t === 'cliff') { px = (f.a[0] + f.b[0]) / 2; pz = (f.a[1] + f.b[1]) / 2; b = 30; a = 40; }
    else if (f.t === 'mega') { px = f.x; pz = f.z; b = f.A + 10; a = f.G + 160; }
    else if (f.t === 'pipe') { px = f.x; pz = f.z; b = 30; a = f.len + 30; }
    else if (f.t === 'qp') { px = f.x; pz = f.z; b = 40; a = 40; }
    else if (f.t === 'kicker') { px = f.x; pz = f.z; b = f.L + 12; a = (f.gap ? f.gap + f.land : (f.T || 0) + (f.land || 20)) + 18; }
    else continue;
    if (px < bx0 - 200 || px > bx1 + 200 || pz < bz0 - 200 || pz > bz1 + 200) continue;
    const ns = nearestS(Pth, px, pz); if (ns.d > hw + 30) continue;
    if (f.t === 'mega' || f.t === 'pipe') { // along the trail: project the far end too
      const ex = px + Math.sin(f.hd) * a, ez = pz + Math.cos(f.hd) * a, ne = nearestS(Pth, ex, ez);
      block(Math.min(ns.s, ne.s) - b, Math.max(ns.s, ne.s) + 30, f.t + ':' + f.name); continue;
    }
    block(ns.s - b, ns.s + a, f.t + ':' + f.name);
  }
  for (const d of DECK_DEFS) { const ns = nearestS(Pth, d.x, d.z); if (ns.d < hw + 20) block(ns.s - d.len / 2 - 20, ns.s + d.len / 2 + 20); }
  return occ;
}

function authorCourses() {
  const R = rng(8008);
  const order = Object.keys(COURSES);
  for (const id of order) {
    const spec = COURSES[id], Pth = PATHS[id]; if (!Pth) continue;
    const occ = trailOcc(id), def = TRAIL_DEFS.find(t => t.id === id), log = COURSE_LOG[id] = [];
    const free = (a, b) => { for (let i = Math.max(0, Math.floor(a / 4)); i <= Math.min(occ.length - 1, Math.ceil(b / 4)); i++) if (occ[i]) return false; return a >= 0 && b <= Pth.len; };
    const take = (a, b) => { for (let i = Math.max(0, Math.floor(a / 4)); i <= Math.min(occ.length - 1, Math.ceil(b / 4)); i++) occ[i] = 1; };
    let s = spec.start || 70, k = 0, miss = 0;
    const seq = spec.seq, theme = spec.theme;
    while (s < Pth.len - 60 && miss < 400) {
      const tokRaw = seq[k % seq.length], tok = typeof tokRaw === 'string' ? { k: tokRaw } : Object.assign({}, tokRaw);
      const m = tok.k.match(/^([A-Z]+)(\d?)([<>]?)$/); if (!m) { k++; continue; }
      const kind = m[1], size = +m[2] || 0, lane = m[3] === '<' ? -1 : m[3] === '>' ? 1 : 0, pass = Math.floor(k / seq.length);
      const mir = pass % 2 ? -1 : 1, fk = kind === 'H' || kind === 'W' ? kind : kind + (kind === 'K' ? size : ''), fp = FOOT[fk] || FOOT[kind] || [10, 30];
      const len = tok.len ? tok.len + 30 : fp[1];
      let tries = 0; while (s < Pth.len - 60 && !free(s - fp[0], s + len) && tries < 400) { s += 6; tries++; }
      if (s >= Pth.len - 60) break;
      const q = pathAt(Pth, s), sec = sectionAt(id, s);
      const placed = placeHit(id, Pth, s, kind, size, (lane || (kind === 'H' || kind === 'W' ? (k % 2 ? 1 : -1) : 0)) * mir, tok, sec ? sec.theme : theme, R, q);
      if (placed) { take(s - fp[0], s + len); (HITR[id] = HITR[id] || []).push([s - fp[0], s + len, kind]); log.push(kind + (size || '') + (lane ? (lane * mir > 0 ? '>' : '<') : '') + '@' + Math.round(s)); s += len + spec.gap * (0.8 + 0.45 * R()); }
      else { s += 12; miss++; }
      k++;
    }
    if (!def.cat && !def.secret && !spec.noBerm) addBerms(id, Pth, def, spec, R);
  }
}
// continuous snow berms along both edges of a run: the course reads as a corridor (SSX style) and every edge is a little
// bank to carve into; broken at junctions, roads, walls, tunnels and now and then so you can always duck out
const HITR = {}, BERM_H = { resort: 2.4, park: 2.8, industrial: 2.6, backcountry: 2.2, forest: 2.4, ice: 3, suburb: 2, village: 0, canyon: 0, cat: 0, speed: 1.8, city: 0, carnival: 2.4, bones: 2.4, aurora: 0 };
function addBerms(id, Pth, def, spec, R) {
  const why = []; trailOcc(id, why);
  const n = Math.ceil(Pth.len / 4) + 1, bad = new Uint8Array(n);
  const blk = (a, b) => { for (let i = Math.max(0, Math.floor(a / 4)); i <= Math.min(n - 1, Math.ceil(b / 4)); i++) bad[i] = 1; };
  for (const [a, b, r] of why) if (!/^kicker|^cliff/.test(r)) blk(a - 6, b + 6);
  for (const [a, b, k] of (HITR[id] || [])) if (/W|TUN|GAP|CYD/.test(k)) blk(a - 4, b + 4);
  for (const sd of [-1, 1]) {
    let s = 40 + R() * 40;
    while (s < Pth.len - 40) {
      const L = 90 + R() * 160; let e = s;
      while (e < s + L && e < Pth.len - 40 && !bad[Math.round(e / 4)]) e += 4;
      const sec = sectionAt(id, s), th = sec ? sec.theme : spec.theme, H0 = BERM_H[th] != null ? BERM_H[th] : 2.2;
      if (e - s > 40 && H0 > 0) {
        const q = pathAt(Pth, s), H = H0 * (0.75 + 0.5 * R()), surf = th === 'ice' ? 2 : th === 'backcountry' ? 1 : 0;
        for (let a = s; a < e - 1; a += 100) { const b = Math.min(e, a + 100); SETPIECES.push({ t: 'bank', trail: id, s0: a, s1: b, side: sd, inset: q.w / 2 - 1, R: 11, H, top: 1.5 + R() * 2, back: 9, tap: 12, tap0: a > s ? 0 : 1, tap1: b < e ? 0 : 1, surf, berm: true, seed: (s | 0) + sd, name: 'Berm' }); }
      }
      s = Math.max(e, s + 8) + 8 + (R() < 0.3 ? 20 + R() * 30 : 0);
      while (s < Pth.len - 40 && bad[Math.round(s / 4)]) s += 4;
    }
  }
}
function sectionAt(id, s) {
  const spec = COURSES[id]; if (!spec.sections) return null;
  const Pth = PATHS[id]; let best = null;
  for (const sec of spec.sections) { const ss0 = spec.alt ? sec[0] : sAtR(Pth, sec[0]); if (s >= ss0 - 1) best = { name: sec[1], theme: sec[2], s: ss0 }; }
  return best;
}
const kname = (theme, R) => { const L = KNAMES[theme] || KNAMES.resort; return L[(R() * L.length) | 0]; };
const ptAt = (Pth, s, off) => { const q = pathAt(Pth, s); return [q.x + q.dz * off, q.z - q.dx * off, q]; };
// a rail laid along the trail at lateral offset off, from s0 for len metres. prof: [[du, h, mode]]
function railAlong(Pth, s0, off, prof, kind, name) {
  const pts = prof.map(([du, h, mode]) => { const [x, z] = ptAt(Pth, s0 + du, off); return [x, z, h, mode || 'g']; });
  COURSE_RAILS.push({ pts, kind, color: RAIL_COL[kind] || RAIL_COL.rail, name: name || 'Rail' });
}
function placeHit(id, Pth, s, kind, size, lane, tok, theme, R, q) {
  const w = q.w, hw = w / 2, nm = tok.name;
  switch (kind) {
    case 'RO': {
      const n = w > 24 ? 3 : 2, H = clamp(1.4 + w * 0.02, 1.4, 2.1);
      for (let i = 0; i < n; i++) SETPIECES.push({ t: 'roller', trail: id, s: s + i * 30, L: 13, H: H * (i === 1 ? 1.1 : 1), hw: hw + 6, name: 'Rollers' });
      return true;
    }
    case 'K': {
      const S = [null, { H: 1.8, L: 10, T: 4, land: 16, w: Math.min(w * 0.5, 8) }, { H: 2.8, L: 13, T: 8, land: 20, w: Math.min(w * 0.55, 10) }, { H: 3.8, L: 17, T: 12, land: 26, w: Math.min(w * 0.6, 13) }][size || 2];
      const off = lane * hw * 0.22, [x, z] = ptAt(Pth, s, off);
      const f = Object.assign({ t: 'kicker', x, z, hd: q.hd, trail: id, name: nm || kname(theme, R), course: true, theme }, S);
      if (theme === 'backcountry') f.surf = 1; else if (theme === 'ice') f.surf = 2; else if (theme === 'canyon') f.surf = 3;
      SETPIECES.push(f); P('lip_paint', x, z, q.hd, { width: S.w, color: '#2F7FE0' }, { clear: 0, noCollide: true, onLip: f });
      if (size >= 2) for (const sd of [-1, 1]) { const [nx, nz] = ptAt(Pth, s - S.L * 0.5, off + sd * (S.w / 2 + 3)); P('netting', nx, nz, q.hd, { length: S.L + 6, seed: (s | 0) + sd }, { clear: 0, noCollide: true }); }
      if (size >= 3) { const [fx, fz] = ptAt(Pth, s + 10, -lane * 0 + (lane >= 0 ? -1 : 1) * (hw + 12)); P('floodlight', fx, fz, faceTo(fx, fz, x, z), { seed: s | 0 }, { clear: 2 }); }
      return true;
    }
    case 'H': {
      const sd = lane || 1, off = -sd * hw * 0.24, [x, z] = ptAt(Pth, s, off);
      const hf = { t: 'kicker', theme, x, z, hd: q.hd + sd * 0.42, w: Math.min(8, w * 0.4), L: 12, H: 2.4, T: 0, trail: id, name: nm || (theme === 'backcountry' ? 'Natural Hip' : 'Hip'), course: true, hip: sd, surf: theme === 'backcountry' ? 1 : undefined }; SETPIECES.push(hf);
      if (theme !== 'backcountry') P('lip_paint', x, z, hf.hd, { width: hf.w, color: '#22B07A' }, { clear: 0, noCollide: true, onLip: hf });
      return true;
    }
    case 'W': {
      const sd = lane || 1, L = 56, ice = theme === 'ice' || theme === 'aurora';
      SETPIECES.push({ t: 'bank', trail: id, s0: s, s1: s + L, side: sd, inset: hw - 2, R: 9, H: 6, top: 3, back: 12, surf: ice ? 2 : 6, name: nm || (ice ? 'Ice Wall' : 'Wall Ride') });
      // boards along the top of the wall + a ring line up the face
      for (let u = 6; u < L - 4; u += 10) { const [bx, bz, qq] = ptAt(Pth, s + u, sd * (hw - 2 + 8.6)); P(ice ? 'ice_crystal' : 'wallride', bx, bz, qq.hd + (sd > 0 ? Math.PI / 2 : -Math.PI / 2), { length: 10, seed: (u | 0) + (s | 0), scale: ice ? 1.4 : 1 }, { clear: 0, noCollide: true }); }
      for (const u of [14, 28, 42]) { const [rx, rz] = ptAt(Pth, s + u, sd * (hw + 2.5)); RING_REQ.push({ x: rx, z: rz, up: 3.2, name: 'Wall Ride' }); }
      return true;
    }
    case 'SP': {
      SETPIECES.push({ t: 'spine', trail: id, s0: s, s1: s + 50, off: 0, H: 2.4, hw: 8, name: 'Spine' });
      railAlong(Pth, s + 6, 0, [[0, 0.5], [18, 0.55], [36, 0.55], [44, 0.5]], 'box', 'Spine Rail');
      return true;
    }
    case 'GAP': {
      const off = lane * hw * 0.15, [x, z] = ptAt(Pth, s, off), G = 22, kw = Math.min(w * 0.6, 14);
      SETPIECES.push({ t: 'trench', x, z, hd: q.hd, u0: 5, u1: G - 9, w: kw + 10, D: 3.4, name: nm || 'Gap' });
      const gf = { t: 'kicker', theme, x, z, hd: q.hd, L: 14, H: 3, gap: G, Hl: 2.6, land: 22, w: kw, trail: id, name: nm || 'The Gap', course: true, surf: theme === 'ice' ? 2 : undefined }; SETPIECES.push(gf);
      P('lip_paint', x, z, q.hd, { width: kw, color: '#FF6A2B' }, { clear: 0, noCollide: true, onLip: gf });
      const um = (5 + G - 9) / 2, cx = x + Math.sin(q.hd) * um, cz = z + Math.cos(q.hd) * um, fill = tok.fill || 'bus';
      if (fill === 'bus') P('bus', cx, cz, q.hd + Math.PI / 2 + 0.12, { seed: s | 0, variant: 1 }, { clear: 0, noCollide: true, dy: -1.4, trenchOf: 1 });
      else if (fill === 'cars') for (const v of [-5, 0, 5]) P('car', cx + Math.cos(q.hd) * v, cz - Math.sin(q.hd) * v, q.hd + Math.PI / 2 + v * 0.05, { seed: (s | 0) + v, variant: Math.abs(v) % 4 }, { clear: 0, noCollide: true, dy: -1.2 });
      else if (fill === 'containers') for (const v of [-6.5, 6.5]) P('container', cx + Math.cos(q.hd) * v, cz - Math.sin(q.hd) * v, q.hd + Math.PI / 2, { seed: (s | 0) + v, variant: v > 0 ? 1 : 2 }, { clear: 0, noCollide: true, dy: -1.6 });
      else if (fill === 'pipes') P('pipe_stack', cx, cz, q.hd + Math.PI / 2, { length: kw + 6, seed: s | 0 }, { clear: 0, noCollide: true, dy: -2.2 });
      else if (fill === 'ice') P('ice_crystal', cx, cz, R() * 6, { seed: s | 0, scale: 2 }, { clear: 0, noCollide: true, dy: -2 });
      for (const sd of [-1, 1]) { const [nx, nz] = ptAt(Pth, s + G / 2, off + sd * (kw / 2 + 5)); P('netting', nx, nz, q.hd, { length: G + 10, seed: (s | 0) + sd }, { clear: 0, noCollide: true }); }
      { const [fx, fz] = ptAt(Pth, s + G / 2, (lane >= 0 ? -1 : 1) * (hw + 12)); P('floodlight', fx, fz, faceTo(fx, fz, cx, cz), { seed: (s | 0) + 1 }, { clear: 2 }); }
      { const [gx, gz] = ptAt(Pth, s - 30, 0); P('banner_arch', gx, gz, q.hd, { text: (nm || 'THE GAP').toUpperCase(), length: Math.round(clamp(w + 6, 16, 46)) }, { clear: 0, noCollide: true }); }
      RING_REQ.push({ x: x + Math.sin(q.hd) * G * 0.5, z: z + Math.cos(q.hd) * G * 0.5, up: 6.5, name: nm || 'Gap', big: false });
      return true;
    }
    case 'TUN': {
      const L = tok.len || 80, nmT = nm || 'Snowshed', mine = !!tok.mine, iced = !mine && (theme === 'ice' || theme === 'aurora'), tw = Math.min(hw + 1, 9);
      SETPIECES.push({ t: 'bank', trail: id, s0: s, s1: s + L, both: true, inset: tw, R: 1.2, H: 8, top: 7, back: 18, tap: 10, surf: mine ? 3 : iced ? 2 : 6, name: nmT, tunnel: true });
      for (let u = 0; u < L; u += 10) { const [tx, tz, qq] = ptAt(Pth, s + u + 5, 0); P(mine ? 'mine_roof' : iced ? 'ice_roof' : 'snowshed', tx, tz, qq.hd, { width: tw * 2 + 2, length: 10.4, seed: u, lights: (u / 10) % 2 === 0 }, { clear: 0, noCollide: true, roofOf: 8 }); }
      for (const [u, flip] of [[0, 0], [L, 1]]) { const [tx, tz, qq] = ptAt(Pth, s + u, 0); P('tunnel_portal', tx, tz, qq.hd + (flip ? Math.PI : 0), { width: tw * 2 + 2, height: 8, text: nmT.toUpperCase(), seed: u, mine, iced }, { clear: 0, noCollide: true, roofOf: 0 }); }
      for (const u of [L * 0.3, L * 0.6]) { const [rx, rz] = ptAt(Pth, s + u, 0); RING_REQ.push({ x: rx, z: rz, up: 3.4, name: nmT }); }
      LANDMARKS_LATE.push({ name: nmT, type: 'tunnel', x: q.x, z: q.z });
      return true;
    }
    case 'BUS': case 'CNT': case 'CAR': {
      const off = (lane || (R() < 0.5 ? -1 : 1)) * hw * 0.3, [x, z] = ptAt(Pth, s, off), len = kind === 'CAR' ? 4.4 : 11.5;
      const type = kind === 'BUS' ? 'bus' : kind === 'CNT' ? 'container' : 'car';
      P(type, x, z, q.hd, { seed: s | 0, variant: kind === 'CNT' ? (s | 0) % 3 : 1 }, { clear: 0, noCollide: true, rideOn: { len, h0: 0.45, k: 0.4 } });
      COURSE_RAILS.push({ rideOn: true, pts: null, x, z, hd: q.hd, len, kind: 'box', color: '#2B1B17', name: kind === 'BUS' ? 'Bus Roof' : kind === 'CNT' ? 'Container' : 'Car Roof', h0: 0.45, k: 0.4 });
      if (kind !== 'CAR') { const [rx, rz] = ptAt(Pth, s + len + 6, off); RING_REQ.push({ x: rx, z: rz, up: 3, name: 'Box' }); }
      return true;
    }
    case 'BX': case 'RD': case 'RK': case 'RB': case 'RL': case 'LOG': {
      const lanes = size === 2 ? [-1, 1] : [lane || (R() < 0.5 ? -1 : 1)];
      for (const ln of lanes) {
        const off = ln * hw * 0.32;
        if (kind === 'BX') railAlong(Pth, s, off, [[0, 0.45], [12, 0.5]], 'box', 'Box');
        else if (kind === 'RD') railAlong(Pth, s, off, [[0, 0.5], [18, 0.6]], 'rail', 'Down Rail');
        else if (kind === 'RL') railAlong(Pth, s, off, [[0, 0.5], [19, 0.62], [38, 0.6]], theme === 'suburb' ? 'fence' : 'rail', theme === 'suburb' ? 'Fence Rail' : 'Long Rail');
        else if (kind === 'LOG') railAlong(Pth, s, off, [[0, 0.45], [14, 0.5]], theme === 'industrial' ? 'pipe' : 'log', theme === 'industrial' ? 'Pipe' : 'Log');
        else if (kind === 'RK') railAlong(Pth, s, off, [[0, 0.5], [6, 0, 'p'], [16, 0.6], [24, 0.6]], 'kink', 'Kinked Rail');
        else if (kind === 'RB') railAlong(Pth, s, off, [[0, 0.5], [4, 1.05], [8, 1.35], [12, 1.35], [16, 1.05], [20, 0.5]], 'rainbow', 'Rainbow Rail');
      }
      return true;
    }
    case 'GAN': {
      P('gantry', q.x, q.z, q.hd, { width: Math.round(w + 8), height: 8, text: (sectionAt(id, s) || {}).name || 'PEAK TOUR', seed: s | 0 }, { clear: 0, noCollide: true, gantry: true });
      return true;
    }
    case 'CYD': {
      for (let u = 4; u < 56; u += 13) for (const sd of [-1, 1]) {
        const [cx, cz, qq] = ptAt(Pth, s + u, sd * (hw + 4)); if (nearTrail(cx, cz, 1, [id])) continue;
        P('container', cx, cz, qq.hd, { seed: (u | 0) * 3 + sd, variant: ((u / 13) | 0) % 3 }, { clear: 4, stackOf: (u / 13 | 0) % 2 === 0 ? 2 : 1 });
      }
      const [gx, gz] = ptAt(Pth, s + 30, 0); P('gantry', gx, gz, q.hd, { width: Math.round(w + 14), height: 9, text: 'CONTAINER YARD', seed: s | 0 }, { clear: 0, noCollide: true, gantry: true });
      railAlong(Pth, s + 10, 0, [[0, 0.45], [12, 0.5]], 'box', 'Box');
      return true;
    }
    case 'BST': {
      BOOSTS.push({ x: r1(q.x), z: r1(q.z), heading: r3(q.hd) });
      for (let i = 0; i < 4; i++) { const [rx, rz] = ptAt(Pth, s + 20 + i * 14, Math.sin(i * 1.2) * hw * 0.25); RING_REQ.push({ x: rx, z: rz, up: 2.6 + i * 0.4, name: 'Boost Line' }); }
      return true;
    }
    case 'LIP': {
      const [x, z] = ptAt(Pth, s, lane * hw * 0.2);
      SETPIECES.push({ t: 'kicker', x, z, hd: q.hd, w: w * 0.8, L: 12, H: 2.2, T: 0, surf: 1, trail: id, name: nm || 'Wind Lip', course: true, natural: true });
      return true;
    }
    case 'DROP': {
      const nx = q.dz, nz = -q.dx, half = hw + 10, [x, z] = ptAt(Pth, s, 0);
      SETPIECES.push({ t: 'cliff', a: [x - nx * half, z - nz * half], b: [x + nx * half, z + nz * half], down: [q.dx, q.dz], drop: 4.2, band: 2.4, reach: 20, surf: 1, name: nm || 'Ledge Drop' });
      for (const sd of [-1, 1]) for (let k = 0; k < 3; k++) { const [rx, rz] = ptAt(Pth, s + 2 + k * 3, sd * (hw + 4 + k * 5)); SCATTER_LATE.push({ type: 'cliff_rock', variant: k % 3, x: rx, z: rz, rot: R() * 6, s: 0.6 + R() * 0.5, sink: 1.2 }); }
      RING_REQ.push({ x: x + q.dx * 10, z: z + q.dz * 10, up: 4, name: 'Drop' });
      return true;
    }
    case 'PIL': {
      for (const sd of [-1, 1]) for (let k = 0; k < 5; k++) {
        const v = sd * (hw + 9 + R() * 30), u = R() * 34, [x, z] = ptAt(Pth, s + u, v);
        if (nearTrail(x, z, 4, [])) continue;
        SETPIECES.push({ t: 'lump', x, z, r: 6 + R() * 5, H: 1.8 + R() * 2, name: 'Pillows' });
      }
      return true;
    }
  }
  return false;
}
const SCATTER_LATE = [], LANDMARKS_LATE = [];

// ---- dressing after the district props: edge poles, lights, themed props, section gates
const THEME_DECOR = {
  resort: [['flag', 3], ['banner_flag', 3], ['lamp_post', 1], ['shop_stall', 0.4], ['jumbo_screen', 0.25]],
  park: [['banner_flag', 4], ['flag', 2], ['scaffold', 1.4], ['jumbo_screen', 0.5], ['floodlight', 0.6], ['container', 0.6]],
  industrial: [['container', 4], ['scaffold', 2], ['floodlight', 1], ['pipe_stack', 1.2], ['banner_flag', 1], ['mine_cart', 0.5]],
  backcountry: [['rock', 3], ['boulder', 1.2], ['cliff_rock', 0.6], ['pine_snowy', 1]],
  forest: [['pine', 2], ['pine_snowy', 2], ['dead_tree', 0.8], ['cabin_log', 0.15], ['lamp_post', 0.5]],
  ice: [['ice_crystal', 4], ['ice_sculpture', 0.4], ['banner_flag', 0.8], ['ice_shack', 0.8]],
  canyon: [['mine_cart', 1.5], ['boulder', 2], ['dead_tree', 1], ['pipe_stack', 0.4]],
  suburb: [['mailbox', 1], ['lawn_inflatable', 1], ['car', 1], ['picket_fence', 1.4], ['banner_flag', 1]],
  village: [['lamp_post', 2], ['banner_flag', 1]],
  cat: [['flag', 1]],
  speed: [['speed_sign', 3], ['banner_flag', 4], ['jumbo_screen', 0.5], ['crowd', 0.6]],
  city: [['banner_flag', 1], ['lamp_post', 2], ['jumbo_screen', 0.4]],
  carnival: [['string_mast', 3], ['lawn_inflatable', 1.2], ['shop_stall', 1], ['banner_flag', 1.5], ['circus_tent', 0.35]],
  bones: [['bone_tusk', 3], ['dead_tree', 1.2], ['boulder', 0.8], ['rock', 1]],
  aurora: [['glow_crystal', 5], ['ice_crystal', 2]],
};
const pickW = (R, list) => { let tot = 0; for (const t of list) tot += t[1]; let p = R() * tot; for (const t of list) { p -= t[1]; if (p <= 0) return t[0]; } return list[0][0]; };
function dressCourses() {
  const R = rng(9119);
  for (const id in COURSES) {
    const spec = COURSES[id], Pth = PATHS[id]; if (!Pth) continue;
    const def = TRAIL_DEFS.find(t => t.id === id), col = def.color || '#C8372D', cat = !!def.cat, fam = [id];
    if (def.alt) fam.push(def.parent); for (const a of ALT_DEFS) if (a.parent === id) fam.push(a.id);
    // edge poles: a continuous, readable line on both sides
    if (def.secret) { dressSecret(def, Pth, PATHS[def.parent]); continue; }
    const step = cat ? 44 : def.alt ? 18 : 24;
    for (let s = 30, k = 0; s < Pth.len - 20; s += step, k++) {
      const q = pathAt(Pth, s);
      if (hyp(q.x, q.z) < 120) continue;
      for (const sd of [-1, 1]) {
        const x = q.x + q.dz * sd * (q.w / 2 + 2), z = q.z - q.dx * sd * (q.w / 2 + 2);
        if (nearTrail(x, z, 0.5, fam) || nearRoad(x, z, 1) || (!spec.canyonOk && nearCanyon(x, z, 0))) continue;
        MARKERS.push({ x, z, color: col, flag: k % 4 === 0, h: cat ? 1.8 : 2.4 });
      }
    }
    // section gates (banner arch with the section name) and themed dressing per section
    const secs = spec.sections || [[0, def.name, spec.theme]];
    secs.forEach((sec, i) => {
      const s0 = spec.alt ? 8 : Math.max(20, sAtR(Pth, sec[0]) + (sec[0] < -300 ? 40 : 0)), s1 = i + 1 < secs.length ? sAtR(Pth, secs[i + 1][0]) : Pth.len - 20;
      COURSE_SECTIONS.push({ trail: id, name: sec[1], theme: sec[2], s0: Math.round(s0), s1: Math.round(s1) });
      if (!cat && i > 0 || (spec.alt && i === 0)) {
        const q = pathAt(Pth, s0 + (spec.alt ? 70 : 0));
        if (!/^Frostland|^The Boneyard/i.test(sec[1]) && !nearProp(q.x, q.z, 8)) P('banner_arch', q.x, q.z, q.hd, { text: sec[1].toUpperCase(), length: Math.round(clamp(q.w + 8, 16, 48)) }, { clear: 0, noCollide: true, sectionGate: true });
      }
      const list = THEME_DECOR[sec[2]] || THEME_DECOR.resort, dstep = cat ? 140 : sec[2] === 'backcountry' ? 50 : 62;
      for (let s = s0 + 20, k = 0; s < s1; s += dstep * (0.7 + 0.6 * R()), k++) {
        const q = pathAt(Pth, s), sd = k % 2 ? 1 : -1, type = pickW(R, list);
        if (ARTTYPES && !KIT[type] && !ARTTYPES.has(resolveType(type).type)) continue;
        const v = sd * (q.w / 2 + (/container|scaffold|jumbo|crowd|stall/.test(type) ? 12 : /circus/.test(type) ? 22 : 6) + R() * 6), x = q.x + q.dz * v, z = q.z - q.dx * v;
        if (hyp(x, z) < 150 || nearTrail(x, z, 3) || nearRoad(x, z, 3) || nearCanyon(x, z, 2) || nearProp(x, z, 6)) continue;
        const face = faceTo(x, z, q.x, q.z);
        if (/^(rock|boulder|pine|pine_snowy|dead_tree|ice_crystal|cliff_rock)$/.test(type)) { SCATTER_LATE.push({ type, variant: (R() * 3) | 0, x, z, rot: R() * 6.28, s: 0.8 + R() * 0.7, sink: /rock|boulder/.test(type) ? 0.6 : 0.3 }); continue; }
        const opts = { seed: (s | 0) + k, variant: k % 4, color: col, length: 12 };
        if (type === 'container') { P('container', x, z, q.hd + (R() < 0.3 ? Math.PI / 2 : 0), opts, { clear: 7, stackOf: R() < 0.4 ? 2 : 1 }); continue; }
        P(type, x, z, /flag|lamp|fence|banner_flag/.test(type) ? q.hd : face, opts, { clear: /circus/.test(type) ? 15 : /crowd|stall|scaffold|jumbo/.test(type) ? 6 : 2, noCollide: /flag|fence|crowd/.test(type) });
      }
      // night lights along the lit runs
      if (spec.lights && sec[2] !== 'backcountry') for (let s = s0 + 40, k = 0; s < s1; s += 110, k++) {
        const q = pathAt(Pth, s), sd = k % 2 ? 1 : -1, x = q.x + q.dz * sd * (q.w / 2 + 5), z = q.z - q.dx * sd * (q.w / 2 + 5);
        if (hyp(x, z) < 150 || nearTrail(x, z, 2, fam) || nearRoad(x, z, 2) || nearProp(x, z, 4)) continue;
        P('light_pole', x, z, q.hd + (sd > 0 ? -Math.PI / 2 : Math.PI / 2), { seed: k, height: 9 }, { clear: 1 });
      }
    });
  }
  // start huts at every summit drop-in
  for (const t of TRAIL_DEFS) {
    if (t.cat || t.alt || t.from !== 'summit') continue;
    const P0 = PATHS[t.id], q = pathAt(P0, Math.max(10, sAtR(P0, 112 - UP) + 16)), sd = 1, x = q.x + q.dz * sd * (q.w / 2 + 9), z = q.z - q.dx * sd * (q.w / 2 + 9);
    if (!nearProp(x, z, 5)) P('start_hut', x, z, faceTo(x, z, q.x, q.z), { seed: t.id.length, text: t.name.toUpperCase(), color: t.color }, { clear: 5 });
  }
}

// ---- ribs and gullies: spur-and-gully texture on every face, faded where trails run over them
function authorRibs() {
  const R = rng(5150), out = [];
  const radial = TRAIL_DEFS.filter(t => !t.cat && !t.alt && t.pts);
  const cats = TRAIL_DEFS.filter(t => t.cat && t.pts && !t.closed);
  // trail azimuth at radius r (radial trails), or null
  const azAt = (t, r) => { const p = t.pts; for (let i = 1; i < p.length; i++) { const ra = p[i - 1][1], rb = p[i][1]; if ((r - ra) * (r - rb) <= 0 && ra !== rb) { const k = (r - ra) / (rb - ra); return p[i - 1][0] + (p[i][0] - p[i - 1][0]) * k; } } return null; };
  for (let a = 0, i = 0; a < 360; a += 4.5, i++) {
    const rib = i % 2 === 0, r0 = 520 + R() * 200, r1 = 2450 + R() * 400;
    const f = { t: 'rib', a: a + (R() - 0.5) * 1.5, r0, r1, bend: (R() - 0.5) * 6, wig: (R() - 0.5) * 1.6, w: rib ? 54 + R() * 42 : 46 + R() * 26, h: rib ? 9 + R() * 14 : -(6 + R() * 7), p: rib ? 1.4 : 1, att: [] };
    for (let r = r0; r <= r1 + 1; r += 20) {
      const t = (r - r0) / (r1 - r0), ac = f.a + f.bend * t * t * (3 - 2 * t);
      let k = 1;
      for (const tr of radial) { const az = azAt(tr, r); if (az == null) continue; const d = Math.abs(adiff(az, ac)) * D2R * (r + UP); k = Math.min(k, ss(f.w * 0.45 + tr.width * 0.5, f.w + tr.width * 0.5 + 40, d)); }
      for (const tr of cats) { const p = tr.pts, a0 = Math.min(...p.map(q => q[0])), a1 = Math.max(...p.map(q => q[0])); if (adiff(ac, a0) < -2 || adiff(ac, a1) > 2) continue; let best = 1e9; for (const q of p) if (Math.abs(adiff(q[0], ac)) < 8) best = Math.min(best, Math.abs(q[1] - r)); k = Math.min(k, ss(40, 140, best)); }
      for (const d of DISTRICTS) if (/village|park|suburb|base/.test(d.id)) { const [dx, dz] = pol(d.az, (d.r0 + d.r1) / 2), [px, pz] = pol(ac, r); k = Math.min(k, ss(d.r * 0.6, d.r * 1.0, hyp(px - dx, pz - dz))); }
      f.att.push(k);
    }
    out.push(f);
  }
  return out;
}

// ------------------------------------------------------------------ v15: the new areas
function authorNew() {
  const R = rng(1501), over = (id, r, type, o, e) => { const q = onR(id, r); return P(type, q.x, q.z, q.hd, Object.assign({ seed: r | 0, width: Math.round(q.w) + 4 }, o || {}), Object.assign({ clear: 0 }, e || {})); };
  const flank = (id, r, sd, off, type, o, e) => { const q = onR(id, r), [x, z] = side(q, sd * (q.w / 2 + off)); if (nearTrail(x, z, (e && e.gap) || 4) || nearRoad(x, z, 4) || nearProp(x, z, 4)) return null; return P(type, x, z, faceTo(x, z, q.x, q.z), Object.assign({ seed: (r | 0) + sd * 7 }, o || {}), Object.assign({ clear: 4 }, e || {})); };
  // ===== the Crown: ice arches over the runs, a sign on every side
  for (const [id, r] of [['main', -240], ['skyline', -60], ['strip', 60], ['glacier', -290], ['ridge', -40], ['mach', -180], ['pratfall', -250], ['bones', 40], ['tinsel', -110], ['turbine', -270], ['culdesac', -30], ['coaster', -210], ['chutes', -60], ['icicle', -290], ['aurora', 60]]) over(id, r, 'ice_arch', { height: 15 + (Math.abs(r) % 4) });
  for (const a of [30, 91, 135, 172, 257, 316]) PA('sign', a, -325, null, { text: 'THE CROWN' });
  // ===== Bonk City
  { const q = onR('strip', 1440); P('banner_arch', q.x, q.z, q.hd, { text: 'BONK CITY', length: 42 }, { noCollide: true }); }
  let k = 0;
  for (let r = 1470; r <= 2960; r += 44) for (const sd of [-1, 1]) { k++; if (r > 2550 && r < 2700) continue; flank('bonk', r + (sd > 0 ? 24 : 0), sd, 17 + (k % 3) * 3, 'city_block', { variant: k * 3 + (r | 0), seed: k }, { clear: 9, gap: 9 }); }
  for (let r = 1700; r <= 2880; r += 96) { k++; flank('bonkjib', r, 1, 15, 'city_block', { variant: k, seed: k + 2 }, { clear: 9, gap: 9 }); }
  { const f = megaAtName('Skyscraper'); for (const sd of [-1, 1]) for (const [u, h, v] of [[-2, 46, 1], [f.G + 6, 40, 3]]) { const x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * (f.w / 2 + 15), z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * (f.w / 2 + 15), p = P('city_block', x, z, f.hd + (sd > 0 ? -Math.PI / 2 : Math.PI / 2), { variant: v, height: h, seed: u > 0 ? 1 : 0 }, { clear: 9, landmark: sd > 0 && u > 0 ? 'The Skyscraper' : null }); p.beacon = '#FF2FB9'; }
    for (const sd of [-1, 1]) { const u = f.G + 70, x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * (f.w / 2 + 44), z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * (f.w / 2 + 44); if (!nearTrail(x, z, 4)) { P('grandstand', x, z, faceTo(x, z, f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u), { seed: 3 + sd }, { clear: 9 }); P('fireworks_launcher', x + 9, z, 0, { seed: 4 }, { clear: 2 }); } } }
  for (const f of SETPIECES) if (f.t === 'qp' && /Bonk/.test(f.name)) P('quarterpipe_face', f.x, f.z, f.hd, { seed: 202, scale: 1.25 }, { clear: 0, onQP: f });
  // ===== Frostland
  { const p = over('coaster', 1184, 'clown_gate', {}, { clear: 9, noCollide: false, landmark: 'Frostland Gates' }); p.beacon = '#FF2FB9'; }
  for (const [r, h] of [[1400, 19], [1740, 23], [2240, 20], [2740, 22]]) over('coaster', r, 'coaster_over', { height: h });
  { const q = onR('coaster', 1580), p = P('coaster_loop', q.x, q.z, q.hd, { radius: q.w / 2 + 4, seed: 1 }, { clear: 0, landmark: 'The Vomit Comet' }); p.beacon = '#FFE330'; }
  { const q = onR('coaster', 2440); P('coaster_loop', q.x, q.z, q.hd, { radius: q.w / 2 + 3, seed: 2 }, { clear: 0 }); }
  { const p = flank('coaster', 1660, 1, 46, 'ferris_wheel', { seed: 1301 }, { pad: 14, clear: 22, gap: 20, landmark: 'The Rusty Wheel' }); if (p) p.beacon = '#B98AE0'; }
  { const p = flank('coaster', 1500, -1, 30, 'drop_tower', {}, { pad: 7, clear: 9, gap: 10, landmark: 'The Plummet' }); if (p) p.beacon = '#FF5040'; }
  flank('coaster', 1850, -1, 26, 'carousel', {}, { pad: 9, clear: 11, gap: 12 }); flank('coaster', 2320, 1, 28, 'carousel', { seed: 3 }, { pad: 9, clear: 11, gap: 12 });
  for (const [r, sd, v] of [[1310, 1, 0], [1460, 1, 1], [1700, -1, 1], [2160, -1, 0], [2560, -1, 1], [2650, 1, 0]]) flank('coaster', r, sd, 28, 'circus_tent', { variant: v, scale: 0.9 }, { pad: 13, clear: 15, gap: 14 });
  for (const [r, sd] of [[1290, -1], [1620, -1], [2050, 1], [2380, -1], [2600, 1]]) flank('coaster', r, sd, 11, 'lawn_inflatable', { variant: r % 4, scale: 3.2 }, { clear: 5, gap: 6 });
  // two grindable stretches of the old rollercoaster: they start beside the run at knee height and climb over three humps
  for (const [r, sd, n] of [[1295, 1, 26], [2070, -1, 24], [2470, 1, 20]]) {
    const Pt = PATHS.coaster, s0 = sAtR(Pt, r), pts = [];
    for (let i = 0; i <= n; i++) { const t = i / n, q = pathAt(Pt, s0 + i * 9), off = sd * (q.w * 0.3 + (q.w * 0.2 + 4.4) * ss(0.05, 0.3, t) * ss(1, 0.86, t)), [x, z] = side(q, off); pts.push([x, z, i === 0 ? 0.45 : 0.6 + 3 * ss(0.02, 0.3, t) * ss(1, 0.8, t) * (1 + 0.55 * Math.sin(t * 19)), 'g']); }
    COURSE_RAILS.push({ pts, kind: 'coaster', color: RAIL_COL.coaster, name: 'Rollercoaster' });
  }
  // ===== the Boneyard
  for (const [r0, n, h] of [[1420, 12, 15], [2420, 9, 14]]) { const Pt = PATHS.bones, s0 = sAtR(Pt, r0); for (let i = 0; i < n; i++) { const q = pathAt(Pt, s0 + i * 13), t = Math.sin((i + 0.6) / n * Math.PI); P('bone_rib', q.x, q.z, q.hd, { width: Math.round(q.w * (0.92 + 0.22 * t)), height: h * (0.72 + 0.4 * t), seed: i }, { clear: 0 }); if (i % 3 === 1) RING_REQ.push({ x: q.x, z: q.z, up: 3.4, name: 'Ribs' }); }
    const p2 = []; for (let i = 0; i < 9; i++) { const q = pathAt(Pt, s0 + 8 + i * 12); p2.push([q.x, q.z, 0.55, 'g']); } COURSE_RAILS.push({ pts: p2, kind: 'log', color: '#FFE7B4', name: 'Backbone' }); }
  { const p = over('bones', 1660, 'bone_skull', {}, { landmark: 'Old Toothy' }); p.rot += Math.PI; p.beacon = '#6BFF7A'; }   // you ride in between the teeth
  // ===== Aurora Gully: crystals along both rims
  { const Pt = PATHS.aurora; for (let s = sAtR(Pt, 1060), i = 0; s < sAtR(Pt, 1900); s += 26, i++) for (const sd of [-1, 1]) { const q = pathAt(Pt, s + sd * 7), [x, z] = side(q, sd * (q.w / 2 + 31 + R() * 10)); if (nearTrail(x, z, 3, ['aurora']) || nearRoad(x, z, 2)) continue; P('glow_crystal', x, z, R() * 6, { variant: (s / 90 | 0) % 4, seed: i * 3 + sd, scale: 1.2 + R() * 1.6 }, { clear: 3 }); } }
  // ===== Mach Alley: chevron boards and radar signs all the way down
  { const Pt = PATHS.mach; for (let s = sAtR(Pt, 160), i = 0; s < Pt.len - 80; s += 130, i++) for (const sd of [-1, 1]) { const q = pathAt(Pt, s), [x, z] = side(q, sd * (q.w / 2 + 5)); if (!nearTrail(x, z, 2) && !nearRoad(x, z, 2) && !nearProp(x, z, 4)) P('speed_sign', x, z, q.hd, { seed: i }, { clear: 2 }); }
    const f = megaAtName('Sound Barrier'); for (const u of [-90, -30]) { const x = f.x + Math.sin(f.hd) * u, z = f.z + Math.cos(f.hd) * u; P('banner_arch', x, z, f.hd, { text: u < -60 ? 'SOUND BARRIER' : 'DO NOT LIFT', length: 48 }, { noCollide: true, clear: 0 }); }
    for (const sd of [-1, 1]) { const u = f.G + 60, x = f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * (f.w / 2 + 46), z = f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * (f.w / 2 + 46); P('grandstand', x, z, faceTo(x, z, f.x + Math.sin(f.hd) * u, f.z + Math.cos(f.hd) * u), { seed: 7 + sd }, { clear: 9 }); } }
}
// one hidden place at the middle of each secret line
function dressSecret(d, Pt, Par) {
  const R = rng(d.id.length * 77 + d.id.charCodeAt(0)), mid = Pt.len / 2, at = (ds, off) => { const q = pathAt(Pt, mid + AH + ds), [x, z] = side(q, off); return [x, z, q]; }, w = Pt.E[0][0] / 2, out = d.side, AH = { penguins: 26, yeti: 26, moontub: 20, stash: 12, saucer: 30, ghosttrain: 24, drivein: 24, galleon: 34 }[d.id] || 0;   // out = away from the parent run
  const put = (type, ds, off, o, e, rot) => { const [x, z, q] = at(ds, off); return P(type, x, z, rot != null ? q.hd + rot : faceTo(x, z, q.x, q.z), Object.assign({ seed: Math.abs(ds * 3 + off) | 0 }, o || {}), Object.assign({ clear: 4 }, e || {})); };
  // the hint: two small gold flags where the line leaves the parent run
  for (const s of [d.s0p + d.ramp * 0.42, d.s0p + d.ramp * 0.56]) { const q = pathAt(Par, s), [x, z] = side(q, d.side * (q.w / 2 + 1.5)); P('gold_flag', x, z, q.hd, {}, { clear: 0, noCollide: true }); }
  switch (d.id) {
    case 'cathedral': for (let i = -2; i <= 2; i++) put('ice_arch', i * 15, 0, { width: 18, height: 12 + 4 * Math.cos(i * 0.7), seed: i + 5 }, { clear: 0 }, 0); for (let i = 0; i < 10; i++) for (const sd of [-1, 1]) put('glow_crystal', -36 + i * 8, sd * (w + 7 + R() * 6), { variant: i % 3 ? 1 : 0, scale: 1 + R() }); break;
    case 'penguins': put('podium', 0, out * 15, {}, { pad: 15 }, out > 0 ? Math.PI / 2 : -Math.PI / 2); put('penguin', 0, out * 15, { variant: 1 }, { dy: 1.6, clear: 0, noCollide: true }); for (let row = 0; row < 3; row++) for (let i = 0; i < 9; i++) { const a = -1.3 + i * 0.32, rr = 5.5 + row * 2.4; const [x, z] = at(Math.sin(a) * rr, out * (15 + Math.cos(a) * rr)); const [px, pz] = at(0, out * 15); P('penguin', x, z, faceTo(x, z, px, pz), { variant: 0, seed: i }, { clear: 0, noCollide: true }); } for (const s of [-34, 32]) put('igloo', s, out * 20, {}, { clear: 6 }); break;
    case 'shrine': for (let i = -6; i <= 6; i++) put('red_gate', i * 9, 0, { seed: i + 9 }, { clear: 0 }, 0); for (const sd of [-1, 1]) for (const s of [-30, 30]) put('snowman', s, sd * (w + 8), { scale: 2 }); break;
    case 'yeti': put('yeti', 0, out * 22, {}, { pad: 9, clear: 10 }); put('old_tv', -13, out * 14, {}, { clear: 3 }); put('camp_fire', 10, out * 13, {}, { clear: 2 }); put('cave_entrance', 0, out * 36, { scale: 1.4 }, { clear: 8 }); put('mailbox', 16, out * 11, {}); break;
    case 'moontub': put('hot_tub', 0, out * 16, {}, { pad: 6, clear: 6 }); put('cabin_log', -20, out * 22, {}, { pad: 7, clear: 8 }); put('string_lights', 0, out * 11, { length: 26 }, { clear: 0, noCollide: true }, 0); put('camp_fire', 14, out * 13, {}); put('snowman', 20, -out * 12, { scale: 1.5 }); break;
    case 'stash': for (const [s, sd, v] of [[-26, 1, 0], [-12, 1, 1], [2, 1, 2], [-20, -1, 2], [-4, -1, 0]]) put('container', s, sd * (w + 7), { variant: v }, { clear: 5, stackOf: v === 1 ? 2 : 1 }, 0); put('couch', 16, out * 12, {}); put('jumbo_screen', 24, out * 16, {}); put('camp_fire', 14, out * 17, {}); put('string_lights', -10, 0, { length: 30 }, { clear: 0, noCollide: true }, 0); railAlong(Pt, mid - 34, 2.6, [[0, 0.5], [10, 1.1], [20, 1.1], [30, 0.5]], 'rainbow', 'Stash Rail'); break;
    case 'liftline': for (let i = -3; i <= 3; i++) put('old_chair', i * 17, out * 8, { seed: i + 4 }, { clear: 2 }, 0); railAlong(Pt, mid - 56, -out * 1.5, [[0, 0.45], [16, 0.7], [32, 0.7], [48, 1.2], [64, 0.7], [80, 0.7], [96, 1.1], [110, 0.5]], 'pipe', 'The Old Cable'); put('cabin_log', 34, out * 24, {}, { pad: 7, clear: 8 }); break;
    case 'saucer': put('saucer', 0, out * 21, {}, { pad: 15, clear: 14, dy: 1.5 }); for (let i = 0; i < 6; i++) put('glow_crystal', -30 + i * 9, out * (32 + R() * 12), { variant: 3, scale: 0.7 }); put('sign', -28, w + 4, { text: 'NOTHING TO SEE HERE' }, {}, Math.PI); break;
    case 'ghosttrain': put('ghost_train', 0, out * 14, {}, { clear: 9 }, 0); put('sign', -30, out * 11, { text: 'PLATFORM 13' }, {}, Math.PI); for (const s of [-24, 24]) put('lamp_post', s, out * 9, {}); break;
    case 'drivein': put('big_screen', 16, out * 40, {}, { clear: 17 }); for (let i = 0; i < 3; i++) for (let j = 0; j < 4; j++) { const [x, z] = at(-14 + j * 7, out * (14 + i * 7)), [sx, sz] = at(16, out * 40); P(i === 1 && j === 2 ? 'snowcat' : 'car', x, z, faceTo(x, z, sx, sz), { variant: (i + j) % 4, seed: i * 4 + j }, { clear: 3 }); } put('shop_stall', -26, out * 14, {}); break;
    case 'galleon': put('galleon', 0, out * 22, {}, { pad: 14, clear: 14 }, 0.5); for (let i = 0; i < 5; i++) put('serac_big', -36 + i * 18, out * (36 + R() * 10), {}, { clear: 6 }); break;
    case 'stones': for (const s of [-30, 0, 30]) { put('trilithon', s, 0, { seed: s + 40 }, { clear: 0 }, 0); } for (let i = 0; i < 9; i++) { const a = i / 9 * Math.PI * 2, [x, z] = at(Math.sin(a) * 26, Math.cos(a) * 20); if (Math.abs(Math.cos(a) * 20) < w + 5) continue; const [cx, cz] = at(0, 0); P('standing_stone', x, z, faceTo(x, z, cx, cz), { seed: i, lintel: i % 3 === 0 }, { clear: 2 }); } for (const sd of [-1, 1]) put('camp_fire', 0, sd * (w + 4), {}); break;
  }
}

function slopeAt(x, z) { const dx = sampleH(x + 3, z) - sampleH(x - 3, z), dz = sampleH(x, z + 3) - sampleH(x, z - 3); return hyp(dx, dz) / 6; }
function scatterPick(R, g) { const tot = g._tot || (g._tot = g.types.reduce((a, t) => a + t[1], 0)); let pick = R() * tot; for (const t of g.types) { pick -= t[1]; if (pick <= 0) return t[0]; } return g.types[0][0]; }
function scatterTry(R, g, px, pz, out) {
  const rr = hyp(px, pz); if (rr > CLIP_R - 6 || Math.abs(px) > EXT - 4 || Math.abs(pz) > EXT - 4) return;
  const c = cellIdx(px, pz); if (CLR[c] < g.margin) return;
  const type = scatterPick(R, g), isRock = /rock|boulder|crystal|serac/.test(type);
  if (!isRock && slopeAt(px, pz) > (g.maxSlope || 1.0)) return;
  if (SURF[c] === 4 || SURF[c] === 2 && !isRock || SURF[c] === 6 && !isRock) return;
  out.push({ type, variant: (R() * 3) | 0, x: px, z: pz, rot: R() * Math.PI * 2, s: lerp(g.scale[0], g.scale[1], R()) });
}
function scatterAll() {
  const R = rng(4242);
  for (const g of SCATTER_REGIONS) {
    const [cx, cz] = pol(g.a, g.r), gdt = g.dt * TK(g.r), ext = Math.max(g.dr, gdt) * 1.2;
    for (let z = cz - ext; z <= cz + ext; z += g.step) for (let x = cx - ext; x <= cx + ext; x += g.step) {
      const px = x + (R() - 0.5) * g.step * 0.9, pz = z + (R() - 0.5) * g.step * 0.9;
      const u = rOf(px, pz) - g.r, v = adiff(azOf(px, pz), g.a) * D2R * (g.r + UP), q = hyp(u / g.dr, v / gdt);
      if (q > 1 || R() > 1 - q * q * 0.6) continue;
      scatterTry(R, g, px, pz, SCATTER);
    }
  }
  const g = BELT;
  for (let z = -EXT; z <= EXT; z += g.step) for (let x = -EXT; x <= EXT; x += g.step) {
    const px = x + (R() - 0.5) * g.step * 0.9, pz = z + (R() - 0.5) * g.step * 0.9, r = rOf(px, pz);
    if (r < g.r0 || r > g.r1) continue;
    const dens = ss(g.r0, g.r0 + 90, r) * (0.55 + 0.45 * (vnoise(px / 160, pz / 160, 77) * 0.5 + 0.5));
    if (R() > dens) continue;
    scatterTry(R, g, px, pz, SCATTER);
  }
  // rock rows along cliffs and canyon rims (hand-authored lines, seeded jitter)
  for (const f of SETPIECES) if (f.t === 'cliff' && f.drop >= 14) {
    const [ax, az] = f.a, [bx, bz] = f.b, n = Math.ceil(hyp(bx - ax, bz - az) / 9);
    for (let i = 0; i <= n; i++) { if (R() < 0.7) continue; const t = i / n, x = lerp(ax, bx, t) + (R() - 0.5) * 4, z = lerp(az, bz, t) + (R() - 0.5) * 4; if (CLR[cellIdx(x, z)] < 2) continue; SCATTER.push({ type: 'cliff_rock', variant: i % 3, x, z, rot: R() * 6.28, s: 0.8 + R() * 0.6, sink: 2 }); }
  }
  for (const id of ['gulch', 'iceslot', 'couloirL', 'couloirR']) {
    const C = CANYONS[id];
    for (let s = 20; s < C.len - 10; s += id === 'gulch' ? 26 : 16) {
      const q = pathAt(C, s), k = C.E[0][q.i]; if (k < 4) continue;
      const off = C.E[1][q.i] / 2 + C.def.wall * 0.55;
      for (const sd of [-1, 1]) {
        const x = q.x + q.dz * sd * (off + (R() - 0.5) * 6), z = q.z - q.dx * sd * (off + (R() - 0.5) * 6);
        if (CLR[cellIdx(x, z)] < 0) continue;
        if (R() < 0.35) continue;
        SCATTER.push({ type: id === 'iceslot' ? 'ice_crystal' : (R() < 0.4 ? 'cliff_rock' : 'boulder'), variant: (R() * 3) | 0, x, z, rot: R() * 6.28, s: 0.7 + R() * 0.6, sink: 1.6 });
      }
    }
  }
}

// ------------------------------------------------------------------ terrain generation
// which 64 m tiles get the fine 4 m grid: everything carved or built, plus a margin
function markFine() {
  for (const t of TRAIL_DEFS) { const Pth = PATHS[t.id], m = t.cat ? 5 : 10; for (let i = 0; i < Pth.n - 1; i += 3) { const j = Math.min(Pth.n - 1, i + 3); markSeg(Pth.X[i], Pth.Z[i], Pth.X[j], Pth.Z[j], Pth.E[0][i] / 2 + m); } }
  for (const r of ROAD_DEFS) { const Pth = ROADS[r.id]; for (let i = 0; i < Pth.n - 1; i += 3) { const j = Math.min(Pth.n - 1, i + 3); markSeg(Pth.X[i], Pth.Z[i], Pth.X[j], Pth.Z[j], r.width / 2 + 8); } }
  for (const id in CANYONS) { const C = CANYONS[id]; for (let i = 0; i < C.n - 1; i += 3) { const j = Math.min(C.n - 1, i + 3); markSeg(C.X[i], C.Z[i], C.X[j], C.Z[j], C.E[1][i] / 2 + C.def.wall * 0.6 + 4); } }
  for (const p of ROAD_PADS) markDisc(p.x, p.z, p.r + 6);
  for (const f of SETPIECES) {
    if (f.t === 'cliff') { markSeg(f.a[0], f.a[1], f.b[0], f.b[1], (f.band || 3) + 10); continue; }
    const s = Math.sin(f.hd), c = Math.cos(f.hd);
    if (f.t === 'mega') markSeg(f.x - s * (f.L + 30), f.z - c * (f.L + 30), f.x + s * (f.G + 150), f.z + c * (f.G + 150), f.w / 2 + 30);
    else if (f.t === 'pipe') markSeg(f.x - s * 30, f.z - c * 30, f.x + s * (f.len + 30), f.z + c * (f.len + 30), f.floor / 2 + f.R + 14);
    else if (f.t === 'qp') markDisc(f.x, f.z, f.w / 2 + 24);
    else if (f.t === 'bank') { const Pth = PATHS[f.trail], rr = f.inset + f.R + f.top + f.back + 6; if (f.berm && rr < Pth.E[0][0] / 2 + 10) continue; for (let s0 = f.s0 - 14; s0 < f.s1 + 14; s0 += 16) { const a = pathAt(Pth, s0), b = pathAt(Pth, Math.min(s0 + 16, f.s1 + 14)); markSeg(a.x, a.z, b.x, b.z, rr); } }
    else if (f.t === 'lump') markDisc(f.x, f.z, f.r + 4);
    else if (f.t === 'kicker') markSeg(f.x - s * (f.L + 4), f.z - c * (f.L + 4), f.x + s * (f.gap ? f.gap + f.land : (f.T || 0) + (f.land || 20)), f.z + c * (f.gap ? f.gap + f.land : (f.T || 0) + (f.land || 20)), f.w / 2 + 6);
  }
  for (const p of PROPS) if (p.pad) markDisc(p.x, p.z, p.pad + 4);
  for (const p of PADS_LATE) if (!p.lake) markDisc(p.x, p.z, p.r + (p.edge || 8));
}
// macro cone on a 16 m lattice (plus the long, gentle surface undulation), then bicubic onto every live node
let MLAT = null;
function macroFill() {
  const MS = 16, MN = Math.ceil((MAXX - MINX) / MS) + 3, M = new Float32Array(MN * MN), O = MINX - MS;
  for (let j = 0; j < MN; j++) for (let i = 0; i < MN; i++) { const x = O + i * MS, z = O + j * MS; M[j * MN + i] = baseH(x, z) + 2.4 * vnoise(x / 70, z / 70, 11); }
  MLAT = { M, MN, O, MS };
  const cub = (p0, p1, p2, p3, t) => p1 + 0.5 * t * (p2 - p0 + t * (2 * p0 - 5 * p1 + 4 * p2 - p3 + t * (3 * (p1 - p2) + p3 - p0)));
  forAll((c, x, z) => {
    const fx = (x - O) / MS, fz = (z - O) / MS; let i = fx | 0, j = fz | 0; i = i < 1 ? 1 : i > MN - 3 ? MN - 3 : i; j = j < 1 ? 1 : j > MN - 3 ? MN - 3 : j;
    const tx = fx - i, tz = fz - j;
    let o = (j - 1) * MN + i; const r0 = cub(M[o - 1], M[o], M[o + 1], M[o + 2], tx); o += MN;
    const r1 = cub(M[o - 1], M[o], M[o + 1], M[o + 2], tx); o += MN;
    const r2 = cub(M[o - 1], M[o], M[o + 1], M[o + 2], tx); o += MN;
    const r3 = cub(M[o - 1], M[o], M[o + 1], M[o + 2], tx);
    H[c] = cub(r0, r1, r2, r3, tz);
  });
}
function gen() {
  if (READY) return;
  const t0 = performance.now(), st = MAP.stats;
  if (!ARTTYPES && window.ART && Array.isArray(window.ART.types)) ARTTYPES = new Set(window.ART.types);
  for (const t of TRAIL_DEFS) { if (t.alt) t.xz = altXZ(t); PATHS[t.id] = mkPath(t.xz, 4, [t.width], t.closed); }
  for (const r of ROAD_DEFS) ROADS[r.id] = mkPath(r.xz, 4, [r.width]);
  for (const c of CANYON_DEFS) if (c.of) { // a gully that shares its trail's own centre line
    const Pt = PATHS[c.of], out = []; for (let i = 1; i < c.pts.length; i++) { const [, r0, d0, w0] = c.pts[i - 1], [, r1, d1, w1] = c.pts[i]; for (let r = r0; r < r1; r += 30) { const q = atR(Pt, r), t = (r - r0) / (r1 - r0); out.push([q.x, q.z, lerp(d0, d1, t), lerp(w0, w1, t)]); } }
    const e = c.pts[c.pts.length - 1], q = atR(Pt, e[1]); out.push([q.x, q.z, e[2], e[3]]); c.xz = out;
  }
  for (const c of CANYON_DEFS) { CANYONS[c.id] = mkPath(c.xz, 4, [0, 12]); CANYONS[c.id].def = c; }
  authorSetPieces();
  COURSE_MODE = true; authorCourses(); COURSE_MODE = false;
  authorProps();
  authorNew();
  COURSE_MODE = true; dressCourses(); COURSE_MODE = false;
  const RIBS = authorRibs(); st.ribs = RIBS.length;
  { const C = CANYONS.gulch, q = atR(C, 2576); PADS_LATE.push({ x: q.x, z: q.z, r: 44, edge: 90, surf: 2, tw: true, name: 'Slush Reservoir', at: [q.x, q.z] }); }
  for (const [a, r, rad] of [[320, 3300, 180], [328, 3360, 140], [312, 3360, 140], [321, 3440, 100]]) { const [x, z] = pol(a, r); PADS_LATE.push({ x, z, r: rad, edge: 120, surf: 2, tw: true, name: 'Frostbite Lake', lake: true }); }
  st.tAuthor = Math.round(performance.now() - t0);
  markFine(); allocGrid();
  H = new Float32Array(N); SURF = new Uint8Array(N).fill(255); CLR = new Float32Array(N).fill(1e9); TW = new Float32Array(N);
  BD = new Float32Array(N).fill(Infinity); BS = new Float32Array(N); BV = new Float32Array(N);
  st.fineTiles = NFT; st.gridNodes = N;
  // 1. macro cone + sculpt
  macroFill();
  st.tFill = Math.round(performance.now() - t0);
  for (const f of RIBS) applyRib(f);
  for (const f of MACRO) applyMacro(f);
  st.tMacro = Math.round(performance.now() - t0);
  // 2. roads and paved pads (trails carved afterwards win at every crossing)
  for (const r of ROAD_DEFS) if (!r.onTrail) carve(ROADS[r.id], { smooth: 30, bankK: 0, surf: 4, shMin: 7, shK: 0.35, crest: 120 });
  for (const p of ROAD_PADS) applyPad({ x: p.x, z: p.z, r: p.r, edge: 12, surf: p.surf, tilt: p.tilt });
  // 3. trails: cat-tracks and the Valley Loop first (they follow the ground), then freeride lines, groomers, main last
  const order = ['loop', 'lowline', 'westcat', 'eastcat', 'highroad', 'cloudroad', 'jester', ...ALT_DEFS.map(a => a.id), 'chutes', 'tinsel', 'pratfall', 'culdesac', 'gulch', 'quarry', 'glacier', 'turbine', 'rooftop', 'rails', 'park', 'halo', 'skyline', 'coaster', 'bones', 'aurora', 'strip', 'bonkpipe', 'bonkjib', 'bonk', 'mach', 'ridge', 'icicle', 'main'];
  for (const t of TRAIL_DEFS) if (order.indexOf(t.id) < 0) order.push(t.id);
  for (const id of order) {
    const t = TRAIL_DEFS.find(d => d.id === id);
    const noCarve = DECK_DEFS.filter(d => d.trail === id).map(d => [d.x, d.z, d.len / 2 + 6]);
    carve(PATHS[id], { smooth: t.smooth, minSlope: t.cat ? null : t.minSlope, bankK: t.bankK, crest: t.crest, surf: t.surf, noCarve, shMin: t.cat ? 22 : 12, shK: t.cat ? 1.4 : 0.8 });
  }
  st.tTrails = Math.round(performance.now() - t0);
  // Main Street is the Grand Tour itself: just pave it
  for (const r of ROAD_DEFS) if (r.onTrail) { const Pth = ROADS[r.id]; rasterPath(Pth, r.width / 2); for (let q = 0; q < TOUCH.length; q++) SURF[TOUCH[q]] = 4; resetRaster(); }
  // 4. canyons, gullies, slot, couloirs, crevasses
  for (const c of CANYON_DEFS) carveCanyon(CANYONS[c.id], c);
  // 5. frozen reservoir behind the dam, Frostbite Lake
  { const lake = sampleH(...pol(320, 3280)) - 3; for (const p of PADS_LATE) p.h = p.lake ? lake : sampleH(p.x, p.z); }
  for (const p of PADS_LATE) applyPad(p);
  // 6. set pieces: cliffs, megas, pipe, quarterpipe, kickers
  for (const f of SETPIECES) if (f.t === 'cliff') applyCliff(f);
  for (const f of SETPIECES) if (f.t === 'mega') applyMega(f);
  for (const f of SETPIECES) { if (f.t === 'pipe') applyPipe(f); else if (f.t === 'qp') applyQP(f); }
  // v8 course features: trenches, rollers, spines, wall rides / tunnels, pillows (kickers go on top of them)
  for (const f of SETPIECES) if (f.t === 'trench') applyTrench(f);
  for (const f of SETPIECES) if (f.t === 'roller') applyRoller(f);
  for (const f of SETPIECES) if (f.t === 'spine') applySpine(f);
  for (const f of SETPIECES) if (f.t === 'bank') applyBank(f);
  for (const f of SETPIECES) if (f.t === 'lump') applyLump(f);
  for (const f of SETPIECES) if (f.t === 'kicker') applyKicker(f);
  // 7. building pads and prop clearances
  for (const p of PROPS) if (p.pad) applyPad({ x: p.x, z: p.z, r: p.pad, edge: 6, keepTrails: true });
  for (const p of PROPS) if (!p.pad && p.clear && !p.gapHouse) forBox(p.x - p.clear, p.z - p.clear, p.x + p.clear, p.z + p.clear, (c, x, z) => { const d = hyp(x - p.x, z - p.z); if (d < p.clear) CLR[c] = Math.min(CLR[c], d - p.clear); });
  st.tFeatures = Math.round(performance.now() - t0);
  // 8. rocky crags on steep, untouched ground + gentle, long surface texture (never on trails, roads or features).
  //    No short sharp lumps: nothing here should throw a fast rider in the air.
  // the long undulation is already in the macro lattice (carving and pads replaced it on trails); add crags on steep free ground
  { const { M, MN, O, MS } = MLAT; forAll((c, x, z) => {
    const free = (1 - TW[c]) * clamp(CLR[c] / 18, 0, 1); if (free <= 0) return;
    const i = clamp(Math.round((x - O) / MS), 1, MN - 2), j = clamp(Math.round((z - O) / MS), 1, MN - 2), o = j * MN + i;
    const sl = hyp(M[o + 1] - M[o - 1], M[o + MN] - M[o - MN]) / (2 * MS);
    if (sl < 0.62) return;
    const sl2 = hyp(sampleH(x + 4, z) - sampleH(x - 4, z), sampleH(x, z + 4) - sampleH(x, z - 4)) / 8;
    const k = ss(0.7, 1.15, sl2) * free; if (k <= 0) return;
    const r = 1 - Math.abs(vnoise(x / 30, z / 30, 41)), r2 = 1 - Math.abs(vnoise(x / 11, z / 11, 42));
    H[c] += k * (9 * (r * r * r - 0.3) + 2.6 * (r2 * r2 - 0.4));
  }); }
  st.tNoise = Math.round(performance.now() - t0);
  // 9. default surfaces
  forAll((c, x, z) => {
    if (SURF[c] !== 255) return; const r = rOf(x, z), h = H[c];
    let sid = h > 1160 || r < 840 ? 1 : 0;                                                                                       // alpine powder
    if (r > 280 && r < 3120) {
      const a = azOf(x, z);
      if (r > 760 && r < 1440 && Math.abs(adiff(a, 322)) < 20) { if (vnoise(x / 60, z / 60, 23) > 0.15) sid = 2; }              // icy patches in the bowl
      else if (r < 1000 && Math.abs(adiff(a, 84)) < 14) { if (vnoise(x / 50, z / 50, 24) > -0.35) sid = 2; }                      // Skyfall Glacier blue ice
      else if (r > 1120 && Math.abs(adiff(a, 95)) < 16) { const dc = Math.abs(adiff(a, 95)) / 16; if (vnoise(x / 60, z / 60, 21) + 0.35 * vnoise(x / 20, z / 20, 22) > 0.25 + dc * 0.55) sid = 3; } // slushy melt near the gulch
      if (sid < 2 && r > 2250 && Math.abs(adiff(a, 119)) < 9 && vnoise(x / 40, z / 40, 25) > -0.2) sid = 3;                     // quarry dirt
    }
    if (r < 420 && vnoise(x / 70, z / 70, 27) + 0.4 * vnoise(x / 24, z / 24, 28) > -0.25 + ss(150, 420, r) * 0.9) sid = 2;       // the Crown: bare blue glacier ice
    SURF[c] = sid;
  });
  st.tSurface0 = Math.round(performance.now() - t0);
  syncGrid();
  st.tSurface = Math.round(performance.now() - t0);
  // 10. bridge decks
  for (const d of DECK_DEFS) {
    const s = Math.sin(d.hd), c = Math.cos(d.hd);
    const ax = d.x - s * d.len / 2, az = d.z - c * d.len / 2, bx = d.x + s * d.len / 2, bz = d.z + c * d.len / 2;
    const deck = { x: d.x, z: d.z, s, c, len: d.len, w: d.w, y0: sampleH(ax, az) + 0.3, y1: sampleH(bx, bz) + 0.3, name: d.name };
    deck.minX = Math.min(ax, bx) - d.w; deck.maxX = Math.max(ax, bx) + d.w; deck.minZ = Math.min(az, bz) - d.w; deck.maxZ = Math.max(az, bz) + d.w;
    DECKS.push(deck); DBB[0] = Math.min(DBB[0], deck.minX); DBB[1] = Math.min(DBB[1], deck.minZ); DBB[2] = Math.max(DBB[2], deck.maxX); DBB[3] = Math.max(DBB[3], deck.maxZ);
  }
  BD = BS = BV = null;
  scatterAll();
  for (const t of SCATTER_LATE) SCATTER.push(t);
  READY = true;
  authorGameplay(); TW = null;
  st.terrainMs = Math.round(performance.now() - t0);
}

// ------------------------------------------------------------------ runtime queries
function deckAt(x, z) {
  for (let k = 0; k < DECKS.length; k++) {
    const d = DECKS[k]; if (x < d.minX || x > d.maxX || z < d.minZ || z > d.maxZ) continue;
    const dx = x - d.x, dz = z - d.z, u = dx * d.s + dz * d.c, v = dx * d.c - dz * d.s;
    if (Math.abs(u) <= d.len / 2 && Math.abs(v) <= d.w / 2) return d;
  }
  return null;
}
function height(x, z) {
  if (!READY) gen();
  if (x > DBB[0] && x < DBB[2] && z > DBB[1] && z < DBB[3]) {
    const d = deckAt(x, z); if (d) { const u = (x - d.x) * d.s + (z - d.z) * d.c; return lerp(d.y0, d.y1, u / d.len + 0.5); }
  }
  return sampleH(x, z);
}
function normal(x, z, out) {
  if (!READY) gen();
  out = out || new THREE.Vector3();
  if (x > DBB[0] && x < DBB[2] && z > DBB[1] && z < DBB[3]) {
    const d = deckAt(x, z); if (d) { const g = (d.y1 - d.y0) / d.len; return out.set(-g * d.s, 1, -g * d.c).normalize(); }
  }
  const tx = (x - MINX) * FTI, tz = (z - MINZ) * FTI;
  if (tx >= 0 && tz >= 0 && tx < NT && tz < NT) {
    const ti = tx | 0, tj = tz | 0, t = TILE[tj * NT + ti];
    if (t >= 0) {
      const fx = (tx - ti) * FTN, fz = (tz - tj) * FTN;
      let ix = fx | 0, iz = fz | 0; if (ix > FTN - 1) ix = FTN - 1; if (iz > FTN - 1) iz = FTN - 1;
      const ux = fx - ix, uz = fz - iz, i = NC + t * FTS + iz * FTV + ix;
      const a = H[i], b = H[i + 1], c = H[i + FTV], dd = H[i + FTV + 1];
      const gx = ((b - a) * (1 - uz) + (dd - c) * uz) / FC, gz = ((c - a) * (1 - ux) + (dd - b) * ux) / FC;
      return out.set(-gx, 1, -gz).normalize();
    }
  }
  let fx = (x - MINX) * INV, fz = (z - MINZ) * INV;
  if (fx < 0) fx = 0; else if (fx > NX - 1.0001) fx = NX - 1.0001;
  if (fz < 0) fz = 0; else if (fz > NZ - 1.0001) fz = NZ - 1.0001;
  const ix = fx | 0, iz = fz | 0, ux = fx - ix, uz = fz - iz, i = iz * NX + ix;
  const a = H[i], b = H[i + 1], c = H[i + NX], dd = H[i + NX + 1];
  const gx = ((b - a) * (1 - uz) + (dd - c) * uz) * INV, gz = ((c - a) * (1 - ux) + (dd - b) * ux) * INV;
  return out.set(-gx, 1, -gz).normalize();
}
function surface(x, z) {
  if (!READY) gen();
  if (x > DBB[0] && x < DBB[2] && z > DBB[1] && z < DBB[3] && deckAt(x, z)) return 5;
  const s = SURF[cellIdx(x, z)]; return s === 255 ? 0 : s;
}

// ------------------------------------------------------------------ gameplay data (spawns, events, rings, boosts)
const r1 = v => +v.toFixed(1), r3 = v => +v.toFixed(3);
function trailOut(t) {
  const Pth = PATHS[t.id], pts = [];
  for (let s = 0; s < Pth.len; s += 12) { const q = pathAt(Pth, s); pts.push([r1(q.x), r1(q.z)]); }
  const L = pathAt(Pth, Pth.len); pts.push([r1(L.x), r1(L.z)]);
  return { id: t.id, name: t.name, points: pts, width: t.width, difficulty: t.difficulty, color: t.color, length: Math.round(Pth.len), from: t.from, to: t.to, blurb: t.blurb, surface: t.surf, traverse: !!t.cat, loop: !!t.closed,
    drop: Math.round(sampleH(Pth.X[0], Pth.Z[0]) - sampleH(Pth.X[Pth.n - 1], Pth.Z[Pth.n - 1])) };
}
const startAt = (trail, r) => { const q = onR(trail, r); return { x: r1(q.x), z: r1(q.z), heading: r3(q.hd) }; };
const startS = (trail, s) => { const q = pathAt(PATHS[trail], s); return { x: r1(q.x), z: r1(q.z), heading: r3(q.hd) }; };
const finAt = (trail, r, rad) => { const q = onR(trail, r); return { x: r1(q.x), z: r1(q.z), r: rad || 28 }; };
const finS = (trail, s, rad) => { const q = pathAt(PATHS[trail], s); return { x: r1(q.x), z: r1(q.z), r: rad || 28 }; };
function gatesAlong(trail, s0, s1, every, slalom) {
  const Pth = PATHS[trail], out = []; let k = 0;
  for (let s = s0; s <= s1; s += every, k++) {
    const q = pathAt(Pth, s), w = q.w / 2;
    const off = slalom ? (k % 2 ? 1 : -1) * w * 0.42 : 0;
    out.push({ x: r1(q.x + q.dz * off), z: r1(q.z - q.dx * off), r: slalom ? 7 : Math.max(10, w + 4), heading: r3(q.hd), side: slalom ? (k % 2 ? 1 : -1) : 0 });
  }
  return out;
}
const megaAt = megaAtName;
function megaEvent(id, name, district, f, extra) {
  const s0 = Math.max(0, sAtR(PATHS[f.trail], rOf(f.x, f.z)) - f.A - 70);
  const u = f.G + 12 + f.LL * 0.8, fx = f.x + Math.sin(f.hd) * u, fz = f.z + Math.cos(f.hd) * u;
  return Object.assign({ id, name, type: 'bigair', district, trail: f.trail, start: startS(f.trail, s0), finish: { x: r1(fx), z: r1(fz), r: 46 }, timeLimit: 30, targetScore: 12000,
    kicker: { x: r1(f.x), z: r1(f.z), heading: r3(f.hd), lipY: r1(f.lipY), lipHeight: f.Hk, gap: f.G, designSpeed: f.designSpeed, airTime: f.airTime }, mega: true }, extra || {});
}
function authorGameplay() {
  TRAILS_OUT = TRAIL_DEFS.filter(t => !t.secret).map(trailOut);
  const sp = (id, name, trail, r, district) => { const q = onR(trail, r); return { id, name, x: r1(q.x), z: r1(q.z), heading: r3(q.hd), district, y: r1(height(q.x, q.z)) }; };
  const spS = (id, name, trail, s, district) => { const q = pathAt(PATHS[trail], s); return { id, name, x: r1(q.x), z: r1(q.z), heading: r3(q.hd), district, y: r1(height(q.x, q.z)) }; };
  SPAWNS = [
    sp('summit', 'Thunderhead Start Deck', 'main', 124 - UP, 'summit'),
    sp('skyline_top', 'Cloud Nine Drop-in', 'skyline', 124 - UP, 'summit'),
    sp('halo_top', 'Halo Line Drop-in', 'halo', 124 - UP, 'summit'),
    sp('glacier_top', 'Skyfall Glacier Top', 'glacier', 130 - UP, 'summit'),
    sp('ridge_top', 'Signal Ridge Top', 'ridge', 124 - UP, 'summit'),
    sp('chutes_top', 'Cornice Chutes Top', 'chutes', 124 - UP, 'summit'),
    sp('turbine_top', 'Turbine Ridge Top', 'turbine', 250 - UP, 'summit'),
    sp('mach_top', 'Terminal Velocity Top', 'mach', 124 - UP, 'summit'),
    sp('strip_top', 'Uptown Express Top', 'strip', 124 - UP, 'summit'),
    sp('coaster_top', 'Frostland Express Top', 'coaster', 124 - UP, 'summit'),
    sp('bones_top', 'Bone Run Top', 'bones', 124 - UP, 'summit'),
    sp('aurora_top', 'Aurora Drop-in', 'aurora', 124 - UP, 'summit'),
    sp('bonk', 'Bonk City Limits', 'strip', 1400, 'bonk'),
    spS('bonkpipe', 'Bonk Superpipe', 'bonkpipe', 150, 'bonk'),
    sp('frostland', 'Frostland Gates', 'coaster', 1170, 'frostland'),
    sp('boneyard', 'The Boneyard', 'bones', 1180, 'boneyard'),
    sp('auroragully', 'Aurora Gully', 'aurora', 1000, 'aurora'),
    sp('soundbarrier', 'Sound Barrier Run-in', 'mach', 2120, 'mach'),
    sp('cloudnine', 'Cloud Nine Shoulder', 'skyline', 960, 'cloudnine'),
    sp('bowl', 'Icicle Bowl Rim', 'icicle', 600, 'bowl'),
    sp('village', 'Alpenglow Main Street', 'main', 1200, 'village'),
    sp('glacier', 'Skyfall Glacier', 'glacier', 560, 'glacier'),
    sp('canyon', 'Slush Gulch Rim', 'gulch', 1080, 'canyon'),
    sp('dam', 'Slush Reservoir', 'gulch', 2360, 'canyon'),
    sp('quarry', 'Ironside Quarry Rim', 'quarry', 1700, 'quarry'),
    sp('array', 'Big Ear Array', 'ridge', 1040, 'array'),
    sp('cliffs', 'Razorback Cliffs', 'pratfall', 600, 'cliffs'),
    sp('forest', 'Pinecrest Glade', 'tinsel', 1240, 'forest'),
    sp('turbines', 'Turbine Ridge', 'turbine', 1120, 'turbines'),
    sp('suburb', 'Cul-de-Sac Hills', 'culdesac', 2000, 'suburb'),
    sp('park', 'The Yard Drop-in', 'park', 1890, 'park'),
    spS('rails', 'Rail Garden', 'rails', 6, 'park'),
    sp('cannon', 'The Cannon Run-in', 'skyline', 2240, 'park'),
    sp('lake', 'Frostbite Lake', 'icicle', 2760, 'lake'),
    sp('base', 'Bottom Town', 'main', 3020, 'base'),
  ];
  const fin = { x: r1(pol(2, 3196)[0]), z: r1(pol(2, 3196)[1]), r: 46 };
  const L = id => PATHS[id].len, sR = (id, r) => sAtR(PATHS[id], r);
  const tl = (id, s0, s1, v) => Math.round((s1 - s0) / (v || 26) * 1.35 + 12);
  const race = (id, name, district, trail, s0, s1, every, rivals, blurb, extra) => Object.assign({ id, name, type: 'race', district, trail, start: startS(trail, s0), finish: finS(trail, s1, 34), gates: gatesAlong(trail, s0 + every * 0.8, s1 - every * 0.5, every, false), timeLimit: tl(trail, s0, s1), rivals, blurb }, extra || {});
  EVENTS = [
    { id: 'peak2base', name: 'Peak to Base', type: 'race', district: 'summit', trail: 'main', start: startAt('main', 124 - UP), finish: fin, gates: gatesAlong('main', 500, L('main') - 160, 400, false), timeLimit: tl('main', 0, L('main')), rivals: 5, blurb: 'The whole mountain in one go: Alpenglow, past The Yard, to the Bottom Town finish.' },
    race('terminal', 'Terminal Velocity', 'mach', 'mach', sR('mach', 124 - UP), L('mach') - 10, 460, 5, 'Summit to valley on the fastest run on the mountain. Tuck, boost, repeat.', { open: true }),
    { id: 'bonk_slope', name: 'Bonk City Slopestyle', type: 'trick', district: 'bonk', trail: 'bonk', start: startS('bonk', 6), finish: finS('bonk', L('bonk') - 60, 40), timeLimit: 90, targetScore: 32000, open: true, blurb: 'Five jumps, rails in between and the Skyscraper to finish. Biggest score wins.' },
    megaEvent('skyscraper', 'Skyscraper Big Air', 'bonk', megaAt('Skyscraper'), { targetScore: 16000, open: true, blurb: 'A 38 metre gap between two plywood towers. Clear it.' }),
    megaEvent('sound_barrier', 'Break the Sound Barrier', 'mach', megaAt('Sound Barrier'), { targetScore: 16000, open: true, blurb: 'The longest gap on the mountain, taken at full speed.' }),
    race('frostland_express', 'Frostland Express', 'frostland', 'coaster', sR('coaster', 124 - UP), L('coaster') - 10, 420, 5, 'Off the Crown, through the park gates and under the rollercoaster.', { open: true }),
    race('bone_rush', 'Bone Rush', 'boneyard', 'bones', sR('bones', 124 - UP), L('bones') - 10, 420, 5, 'Round the Static Spire, through the ribs and out between the teeth.', { open: true }),
    { id: 'aurora_jam', name: 'Aurora Gully Jam', type: 'trick', district: 'aurora', trail: 'aurora', start: startAt('aurora', 960), finish: finAt('aurora', 2200, 34), timeLimit: 80, targetScore: 20000, open: true, blurb: 'Wall to wall in the natural pipe. Everything counts.' },
    megaEvent('cloud_nine', 'Cloud Nine Big Air', 'cloudnine', megaAt('Cloud Nine'), { blurb: 'The shoulder mega kicker under the summit. Point it, pop, and spin something big.' }),
    megaEvent('halo_gap', 'Halo Gap', 'cloudnine', megaAt('Halo Gap'), { targetScore: 13000, blurb: 'Clear the Halo Gap on the north shoulder with the whole valley below you.' }),
    megaEvent('cannon', 'Cannon Shot', 'park', megaAt('The Cannon'), { targetScore: 15000, blurb: 'The biggest kicker on the mountain: a 6 m lip and a 34 m table. Biggest trick wins.' }),
    megaEvent('big_ear', 'Big Ear Launch', 'array', megaAt('Big Ear Launch'), { targetScore: 14000, blurb: 'Fly off the end of Signal Ridge, right past the giant dishes.' }),
    megaEvent('spillway', 'Spillway Send', 'canyon', megaAt('Spillway'), { blurb: 'Rip across the frozen reservoir and launch off the Slush Dam.' }),
    megaEvent('turbine_launch', 'Turbine Launch', 'turbines', megaAt('Turbine Launch'), { targetScore: 13000, blurb: 'Under the spinning blades and off the spine of Turbine Ridge.' }),
    { id: 'pratfall_jam', name: 'Razorback Freeride', type: 'trick', district: 'cliffs', trail: 'pratfall', start: startAt('pratfall', 124 - UP), finish: finAt('pratfall', 2160, 34), timeLimit: 95, targetScore: 26000, blurb: 'Couloirs, the Razorback mega kicker and the Knife Edge Drop. Style counts.' },
    race('icicle_plunge', 'Icicle Plunge', 'bowl', 'icicle', 0, sR('icicle', 2880), 320, 3, 'Summit to Frostbite Lake through the bowl and the Ice Cave.'),
    { id: 'cornice_slalom', name: 'Cornice Slalom', type: 'slalom', district: 'summit', trail: 'chutes', start: startAt('chutes', 124 - UP), finish: finS('chutes', L('chutes') - 8, 24), gates: gatesAlong('chutes', 60, L('chutes') - 80, 56, true), timeLimit: 110, blurb: 'Snake the flags down the chutes, then drop the cornice into the bowl.' },
    { id: 'street_jam', name: 'Alpenglow Street Jam', type: 'trick', district: 'village', trail: 'rooftop', start: startS('rooftop', 4), finish: finS('rooftop', L('rooftop') - 10, 24), timeLimit: 75, targetScore: 18000, blurb: 'Gap the village roofs, grind the rails, score big.' },
    { id: 'bigtop_jam', name: 'Yard Jam', type: 'trick', district: 'park', trail: 'park', start: startS('park', 4), finish: finS('park', L('park') - 6, 34), timeLimit: 75, targetScore: 25000, blurb: 'Jump line, superpipe and the quarterpipe. Anything goes.' },
    { id: 'rail_jam', name: 'Rail Garden Jam', type: 'trick', district: 'park', trail: 'rails', start: startS('rails', 4), finish: finS('rails', L('rails') - 6, 30), timeLimit: 70, targetScore: 16000, blurb: 'Boxes, flat rails and kinks. Link the grinds for the big multipliers.' },
    race('gulch_rush', 'Slush Gulch Rush', 'canyon', 'gulch', 4, L('gulch') - 6, 300, 4, 'Slush, dirt and rock arches, the reservoir and the Spillway.'),
    race('signal_ridge', 'Signal Ridge Rally', 'array', 'ridge', sR('ridge', 124 - UP), L('ridge') - 10, 420, 4, 'Along the crest between the giant dishes, off the Big Ear, down to the valley.'),
    { id: 'tinsel_slalom', name: 'Pinecrest Slalom', type: 'slalom', district: 'forest', trail: 'tinsel', start: startAt('tinsel', 1120), finish: finAt('tinsel', 1980, 22), gates: gatesAlong('tinsel', sR('tinsel', 1180), sR('tinsel', 1940), 48, true), timeLimit: 80, blurb: 'Tight gates through the trees and past the Lantern Tree.' },
    race('culdesac_dash', 'Cul-de-Sac Dash', 'suburb', 'culdesac', sR('culdesac', 1640), sR('culdesac', 3000), 260, 3, 'Down through the Hills: street gaps, mailbox kickers, past the downed blimp.'),
    race('candy_cane', 'Sunside Traverse', 'village', 'eastcat', 4, L('eastcat') - 10, 380, 3, 'All the way round the sunny side: across the head of Slush Gulch and over Signal Saddle to the cliffs.'),
    race('pine_needle', 'Shadowside Dash', 'forest', 'westcat', 4, L('westcat') - 10, 380, 3, 'Round the shady side from Icicle Bowl through the Hills and over Turbine Ridge.'),
    { id: 'lake_loop', name: 'Frostbite Lap', type: 'race', district: 'lake', trail: 'loop', start: (() => { const q = atPol(PATHS.loop, 300, 3150); return { x: r1(q.x), z: r1(q.z), heading: r3(q.hd) }; })(), finish: (() => { const q = atPol(PATHS.loop, 2, 3200); return { x: r1(q.x), z: r1(q.z), r: 46 }; })(),
      gates: (() => { const s0 = nearestS(PATHS.loop, ...pol(300, 3150)).s; return gatesAlong('loop', s0 + 250, Math.min(L('loop') - 80, s0 + 3200), 400, false); })(), timeLimit: 170, rivals: 3, blurb: 'Valley Loop sprint: across Frostbite Lake and round into Bottom Town.' },
    race('glacier_dash', 'Skyfall Dash', 'glacier', 'glacier', sR('glacier', 124 - UP), L('glacier') - 8, 220, 3, 'Summit to the head of Slush Gulch on blue ice, threading the seracs and crevasses.'),
    { id: 'quarry_jam', name: 'Quarry Session', type: 'trick', district: 'quarry', trail: 'quarry', start: startS('quarry', 4), finish: finS('quarry', L('quarry') - 10, 30), timeLimit: 90, targetScore: 20000, blurb: 'Terrace hips, ledge drops and the ore hop. Use every step of the quarry.' },
    race('turbine_run', 'Turbine Ridge Run', 'turbines', 'turbine', sR('turbine', 250 - UP), L('turbine') - 10, 420, 4, 'The whole west spur under the turbines, off the Turbine Launch and down to the valley.'),
    race('high_road', 'High Road Rally', 'village', 'highroad', 4, L('highroad') - 8, 260, 3, 'Cat-track sprint round the sunny shoulder from Alpenglow to the observatory.'),
    race('cloud_road', 'Cloud Road Dash', 'bowl', 'cloudroad', 4, L('cloudroad') - 8, 300, 3, 'High and fast round the shady shoulder, from the bowl rim to the cliffs.'),
    { id: 'gondola_cut_jam', name: 'Gondola Cut Rail Jam', type: 'trick', district: 'village', trail: 'gondola_cut', start: startS('gondola_cut', 4), finish: finS('gondola_cut', L('gondola_cut') - 10, 30), timeLimit: 45, targetScore: 9000, blurb: 'Down rails, a kink and a rainbow under the gondola. Link every grind.' },
    { id: 'container_session', name: 'Container Yard Session', type: 'trick', district: 'base', trail: 'container_yard', start: startS('container_yard', 4), finish: finS('container_yard', L('container_yard') - 10, 30), timeLimit: 45, targetScore: 9000, blurb: 'Container boxes, the corridor and the Bus Gap above Bottom Town.' },
    { id: 'ice_wall_jam', name: 'Ice Wall Jam', type: 'trick', district: 'lake', trail: 'ice_wall', start: startS('ice_wall', 4), finish: finS('ice_wall', L('ice_wall') - 10, 30), timeLimit: 45, targetScore: 8000, blurb: 'Wall ride left, wall ride right, spine transfer. Style it out.' },
    race('lowline_dash', 'Lowline Dash', 'base', 'lowline', 4, L('lowline') - 8, 300, 3, 'Valley cat-track from The Yard past the quarry rim to the Slush Dam.'),
  ];
  // rings: over each sizeable kicker, two along every mega's design line (apex + over the knuckle), and through set pieces
  for (const f of SETPIECES) if (f.t === 'kicker' && f.H >= 2.5) {
    const u = f.gap ? f.gap * 0.5 : (f.T || 6) * 0.5 + 4, x = f.x + Math.sin(f.hd) * u, z = f.z + Math.cos(f.hd) * u;
    RINGS.push({ x: r1(x), y: r1(sampleH(f.x, f.z) + f.H * 0.5 + 3), z: r1(z), name: f.name });
  }
  for (const f of SETPIECES) if (f.t === 'mega') {
    const s = Math.sin(f.hd), c = Math.cos(f.hd), ua = f.G * 0.45, ub = f.G + 4;
    RINGS.push({ x: r1(f.x + s * ua), y: r1(f.traj(ua)), z: r1(f.z + c * ua), name: f.name, mega: true, big: true });
    RINGS.push({ x: r1(f.x + s * ub), y: r1(f.traj(ub)), z: r1(f.z + c * ub), name: f.name + ' Sky Ring', mega: true, big: true });
  }
  for (const q of RING_REQ) RINGS.push({ x: r1(q.x), y: r1(sampleH(q.x, q.z) + q.up), z: r1(q.z), name: q.name, big: !!q.big });
  const ringOn = (tr, r, up, nm) => { const q = onR(tr, r); RINGS.push({ x: r1(q.x), y: r1(height(q.x, q.z) + up), z: r1(q.z), name: nm }); };
  for (const r of [1600, 1700, 1800]) ringOn('icicle', r, 3.2, 'Ice Cave');
  for (const id of ['tinsel', 'turbine', 'bones']) { const q = atR(PATHS[id], TRAIN.r); RINGS.push({ x: r1(q.x), y: r1(height(q.x, q.z) + 3.4), z: r1(q.z), name: 'Trestle' }); }
  for (const d of DECKS) RINGS.push({ x: r1(d.x), y: r1((d.y0 + d.y1) / 2 + 3), z: r1(d.z), name: d.name });
  for (const r of [1760, 2000, 2240]) ringOn('gulch', r, 4, 'Arch');
  for (const f of SETPIECES) if (f.t === 'pipe') for (let k = 0; 50 + k * 50 < f.len - 20; k++) { const u = 50 + k * 50, sd = k % 2 ? 1 : -1, v = f.floor / 2 + f.R * 0.2; RINGS.push({ x: r1(f.x + Math.sin(f.hd) * u + Math.cos(f.hd) * sd * v), y: r1(lerp(f.y0, f.y1, u / f.len) + f.H + 4), z: r1(f.z + Math.cos(f.hd) * u - Math.sin(f.hd) * sd * v), name: 'Pipe' }); }
  ringOn('chutes', 444, 5, 'Cornice'); ringOn('pratfall', 1950, 6, 'Knife Edge'); ringOn('pratfall', 978, 5, 'Razorback Band');
  for (const id of ['eastcat', 'westcat', 'jester', 'highroad', 'cloudroad', 'lowline']) for (let s = 160; s < PATHS[id].len - 80; s += 240) { const q = pathAt(PATHS[id], s); RINGS.push({ x: r1(q.x), y: r1(height(q.x, q.z) + 2.6), z: r1(q.z), name: 'Traverse' }); }
  for (const r of [600, 900]) ringOn('glacier', r, 3, 'Serac');
  // boost pads on flat or slow sections (never on a mega run-in)
  const boostS = (tr, s) => { const q = pathAt(PATHS[tr], s); BOOSTS.push({ x: r1(q.x), z: r1(q.z), heading: r3(q.hd) }); };
  SECRETS = SECRET_DEFS.map(d => { const Pt = PATHS[d.id], q = pathAt(Pt, Pt.len / 2); return { id: d.id, name: d.name, note: d.note, x: r1(q.x), y: r1(height(q.x, q.z)), z: r1(q.z), r: 15 }; });
  const boostR = (tr, r) => boostS(tr, sAtR(PATHS[tr], r));
  boostR('main', 1220); boostR('main', 2120); boostR('main', 3000); boostR('park', 1920); boostR('culdesac', 2480); boostR('icicle', 1920); boostR('icicle', 2660);
  boostR('ridge', 1040); boostR('tinsel', 2280); boostR('gulch', 2460); boostR('pratfall', 1800); boostR('rooftop', 1120); boostR('quarry', 2300); boostR('rails', 2000);
  boostR('glacier', 980); boostR('turbine', 1000); boostR('halo', 1700);
  for (const id of ['eastcat', 'westcat', 'jester', 'highroad', 'cloudroad', 'lowline']) for (let s = 260; s < PATHS[id].len - 120; s += 520) boostS(id, s);
  for (let s = 200; s < PATHS.loop.len; s += 900) boostS('loop', s);
}

// ------------------------------------------------------------------ colliders, rails, spatial hash
const COLLIDERS = [], RAILS = [];
const HCELL = 32, HASH = new Map(); let QID = 1;
function hashAdd(c) {
  const i0 = Math.floor((c.x - c.r) / HCELL), i1 = Math.floor((c.x + c.r) / HCELL), j0 = Math.floor((c.z - c.r) / HCELL), j1 = Math.floor((c.z + c.r) / HCELL);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) { const k = (i + 1000) * 4096 + (j + 1000); let a = HASH.get(k); if (!a) HASH.set(k, a = []); a.push(c); }
}
function nearColliders(x, z, radius) {
  radius = radius || 0; const out = [], q = ++QID;
  const i0 = Math.floor((x - radius) / HCELL), i1 = Math.floor((x + radius) / HCELL), j0 = Math.floor((z - radius) / HCELL), j1 = Math.floor((z + radius) / HCELL);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) {
    const a = HASH.get((i + 1000) * 4096 + (j + 1000)); if (!a) continue;
    for (let k = 0; k < a.length; k++) { const c = a[k]; if (c._q === q) continue; c._q = q; const dx = c.x - x, dz = c.z - z, rr = c.r + radius; if (dx * dx + dz * dz <= rr * rr) out.push(c); }
  }
  return out;
}
const _v = { x: 0, y: 0, z: 0 };
function xf(m, x, y, z) { const e = m.elements; _v.x = e[0] * x + e[4] * y + e[8] * z + e[12]; _v.y = e[1] * x + e[5] * y + e[9] * z + e[13]; _v.z = e[2] * x + e[6] * y + e[10] * z + e[14]; return _v; }
function harvest(obj, kind) {
  const ud = obj.userData || {}, m = obj.matrixWorld, sc = obj.scale.x || 1;
  if (ud.colliders && !kind.noCollide) for (const c of ud.colliders) {
    const p = xf(m, c.x || 0, c.y || 0, c.z || 0);
    const col = { x: p.x, z: p.z, r: (c.r || 1) * sc, y: p.y, h: (c.h || 3) * sc, type: kind.type };
    COLLIDERS.push(col); hashAdd(col);
  }
  if (ud.rails) for (const r of ud.rails) {
    const a = xf(m, r[0], r[1], r[2]), A = [a.x, a.y, a.z], b = xf(m, r[3], r[4], r[5]);
    RAILS.push({ a: A, b: [b.x, b.y, b.z], type: kind.type });
  }
}
function addCollider(x, z, r, y, h, type) { const c = { x, z, r, y, h, type }; COLLIDERS.push(c); hashAdd(c); return c; }

// ------------------------------------------------------------------ placeholder props (when ART is absent or lacks a type)
const PH_MATS = {};
let GLOWMAT = null;
function phMat(hex) {
  if (PH_MATS[hex]) return PH_MATS[hex];
  let m = null; try { if (ARTREF && typeof ARTREF.toon === 'function') m = ARTREF.toon(hex); } catch (e) { m = null; }
  return (PH_MATS[hex] = m || new THREE.MeshLambertMaterial({ color: hex, flatShading: true }));
}
function glowMesh(geo, hex) { // light-emitting parts: ART.materials.glow when available (ART.setNight switches it)
  const g = geo.index ? geo.toNonIndexed() : geo, n = g.attributes.position.count, c = new THREE.Color(hex), a = new Float32Array(n * 3);
  for (let i = 0; i < n; i++) { a[i * 3] = c.r; a[i * 3 + 1] = c.g; a[i * 3 + 2] = c.b; }
  g.setAttribute('color', new THREE.BufferAttribute(a, 3)); if (g.attributes.uv) g.deleteAttribute('uv');
  const mat = GLOWMAT || (GLOWMAT = new THREE.MeshBasicMaterial({ vertexColors: true }));
  const m = new THREE.Mesh(g, mat); m.userData.glow = true; return m;
}
const PH = {
  pine: ['cone', 2.4, 9, '#3F7D5C', 0.6], pine_snowy: ['cone', 2.6, 9, '#5f957a', 0.6], dead_tree: ['cyl', 0.4, 7, '#8A5A3B', 0.5], bush: ['ball', 1.4, 1.6, '#2F6B4F', 0.8],
  rock: ['ball', 1.5, 1.4, '#8f8f9c', 1.2], boulder: ['ball', 3, 3, '#7d7f8f', 2.5], cliff_rock: ['ball', 5, 6, '#776f78', 4], ice_crystal: ['cone', 1.5, 5, '#BFE6F2', 1],
  ice_sculpture: ['box', 3, 5, 3, '#BFE6F2', 1.8], snowman: ['ball', 1.2, 2.6, '#FFFFFF', 0.9],
  house_gingerbread: ['house', 10, 7, 10, '#B8743F', 6], house_wood: ['house', 10, 7, 9, '#8A5A3B', 6], house_suburb: ['house', 12, 6, 10, '#D8C6A3', 6.5], garage: ['house', 7, 4, 7, '#E58C76', 4],
  shop_stall: ['box', 4, 3, 3, '#C8372D', 2], church_bigtop: ['tent', 15, 18, '#C8372D', 14], circus_tent: ['tent', 12, 12, '#E8413C', 11], lodge: ['house', 34, 12, 22, '#8A5A3B', 16],
  gondola_station: ['house', 14, 10, 18, '#4E8F8C', 9], gondola_tower: ['cyl', 0.8, 16, '#6b6b6b', 1.2], gondola_cabin: ['box', 2.4, 2.6, 2.4, '#C8372D', 0], weather_station: ['house', 8, 9, 8, '#E3A93B', 5],
  water_tower: ['cyl', 3, 14, '#8A5A3B', 3.5], fence: ['box', 10, 1.2, 0.3, '#8A5A3B', 0], picket_fence: ['box', 10, 1, 0.3, '#FFF8EC', 0], lamp_post: ['lamp'],
  string_lights: ['lights'], sign: ['box', 3, 2.6, 0.3, '#E3A93B', 0.6], banner_arch: ['arch', 18, 7, '#C8372D', 0], billboard: ['box', 12, 7, 0.6, '#F2C230', 3],
  flag: ['cyl', 0.1, 6, '#C8372D', 0.3], lawn_inflatable: ['ball', 1.6, 3.5, '#E8413C', 1.2], mailbox: ['box', 0.5, 1.3, 0.5, '#3E7CC4', 0], car: ['box', 2, 1.5, 4.4, '#3E7CC4', 2], bus: ['box', 2.6, 3, 11, '#F2C230', 3],
  pool_frozen: ['box', 6, 0.3, 10, '#6FB3D9', 0], train_track: ['track', 3, 0.3, '#8A5A3B', 0], train: ['box', 3, 3, 10, '#C8372D', 0], bridge_wood: ['track', 9, 1.2, '#8A5A3B', 0],
  mine_cart: ['box', 1.6, 1.4, 2.4, '#6b4b3b', 1.2], rail_candy: ['rail', 0.25, 1, '#E8413C', 0], rail_flat: ['rail', 0.3, 0.9, '#888888', 0], kicker_deco: ['box', 10, 1, 1, '#F2C230', 0],
  quarterpipe_face: ['ball', 8, 9, '#F2C230', 0], grandstand: ['box', 14, 5, 6, '#4E8F8C', 7], crowd: ['box', 8, 1.8, 2, '#E58C76', 0], fireworks_launcher: ['box', 1.5, 1.5, 1.5, '#2F6B4F', 0.9],
  checkpoint_gate: ['arch', 12, 6, '#3E7CC4', 0], start_gate: ['arch', 16, 7, '#2F6B4F', 0], finish_gate: ['arch', 20, 8, '#C8372D', 0], ring: ['ball', 3, 3, '#F2C230', 0], boost_pad: ['box', 5, 0.2, 8, '#F2C230', 0],
  cave_entrance: ['arch', 16, 10, '#6FB3D9', 0], frozen_waterfall: ['box', 30, 26, 4, '#BFE6F2', 6], rock_arch: ['arch', 26, 18, '#C4532E', 0], cabin_log: ['house', 8, 5, 7, '#8A5A3B', 5],
};
// hand-built stand-ins for the v5 landmark set pieces (used only when ART does not provide the type)
const LANDMARK_PH = {
  radar_dish(g, add, o) {
    add(new THREE.CylinderGeometry(2.6, 4.2, 12, 8), '#D8C6A3', 0, 6, 0);
    add(new THREE.BoxGeometry(9, 1.6, 3), '#4E8F8C', 0, 12.4, 0);
    for (const sx of [-4, 4]) add(new THREE.BoxGeometry(1.2, 7, 2), '#4E8F8C', sx, 15.5, 0);
    const pts = []; for (let i = 0; i <= 8; i++) { const r = i / 8 * 14; pts.push(new THREE.Vector2(r, r * r / 40)); }
    const dish = add(new THREE.LatheGeometry(pts, 20), '#F6F0E1', 0, 18, 0); dish.material = phMat('#F6F0E1'); dish.rotation.x = -0.75; dish.material.side = THREE.DoubleSide;
    const rim = add(new THREE.TorusGeometry(14, 0.5, 4, 24), '#C8372D', 0, 18 + 4.9 * Math.cos(0.75), -4.9 * Math.sin(0.75)); rim.rotation.x = -0.75 + Math.PI / 2;
    const fx = 0, fy = 18 + 10 * Math.cos(0.75), fz = -10 * Math.sin(0.75);
    for (const [px, pz] of [[-12, 0], [12, 0], [0, 12]]) { const c = Math.cos(0.75), sn = Math.sin(0.75); beam(g, px, 18 + 3.6 * c + pz * sn, -3.6 * sn + pz * c, fx, fy, fz, 0.25, '#2B1B17'); }
    add(new THREE.CylinderGeometry(0.8, 1.4, 3, 6), '#E3A93B', fx, fy, fz);
    const b = glowMesh(new THREE.SphereGeometry(0.9, 8, 6), '#FF5040'); b.position.set(fx, fy + 2, fz); g.add(b);
    g.userData.colliders = [{ x: 0, z: 0, r: 4.6, h: 30 }]; g.userData.beacon = [fx, fy + 2, fz];
  },
  observatory(g, add) {
    add(new THREE.CylinderGeometry(14, 15, 11, 18), '#D8C6A3', 0, 5.5, 0);
    add(new THREE.SphereGeometry(13.6, 18, 10, 0, Math.PI * 2, 0, Math.PI / 2), '#E9EEF5', 0, 11, 0);
    const slit = add(new THREE.BoxGeometry(3.2, 3, 14), '#2B1B17', 0, 21, -4); slit.rotation.x = 0.6;
    add(new THREE.CylinderGeometry(1.4, 1.8, 10, 8), '#4E8F8C', 0, 22, -8).rotation.x = 0.9;
    add(new THREE.BoxGeometry(4, 5, 2), '#8A5A3B', 0, 2.5, -14.5);
    for (let k = 0; k < 10; k++) { const a = k / 10 * Math.PI * 2; const w = glowMesh(new THREE.BoxGeometry(1.6, 1.8, 0.4), '#FFD27A'); w.position.set(Math.sin(a) * 14.9, 6.5, Math.cos(a) * 14.9); w.rotation.y = a; g.add(w); }
    add(new THREE.CylinderGeometry(0.2, 0.2, 8, 4), '#2B1B17', 9, 26, 3);
    const b = glowMesh(new THREE.SphereGeometry(0.7, 8, 6), '#FF5040'); b.position.set(9, 30.5, 3); g.add(b);
    g.userData.colliders = [{ x: 0, z: 0, r: 15, h: 25 }]; g.userData.beacon = [9, 30.5, 3];
  },
  radio_tower(g, add, o) {
    const Ht = (o && o.height) || 60, legs = [[-3.2, -2], [3.2, -2], [0, 3.6]];
    for (let k = 0; k < 3; k++) { const [x, z] = legs[k]; const m = add(new THREE.CylinderGeometry(0.22, 0.4, Ht, 4), '#C8372D', x * 0.5, Ht / 2, z * 0.5); m.rotation.set(-z / Ht * 0.6, 0, x / Ht * 0.6); }
    for (let y = 6, k = 0; y < Ht - 4; y += 7, k++) { const s = 1 - y / Ht * 0.55; add(new THREE.CylinderGeometry(3.5 * s, 3.5 * s, 0.6, 3, 1, true), k % 2 ? '#FFF8EC' : '#C8372D', 0, y, 0); }
    add(new THREE.CylinderGeometry(0.15, 0.15, 10, 4), '#2B1B17', 0, Ht + 5, 0);
    for (const y of [Ht * 0.5, Ht + 9.5]) { const b = glowMesh(new THREE.SphereGeometry(0.8, 8, 6), '#FF4030'); b.position.set(0, y, 0); g.add(b); }
    add(new THREE.BoxGeometry(5, 3.4, 4), '#D8C6A3', 5, 1.7, 4);
    g.userData.colliders = [{ x: 0, z: 0, r: 3, h: Ht }]; g.userData.beacon = [0, Ht + 9.5, 0];
  },
  ferris_wheel(g, add) {
    const Rw = 19, cy = 23;
    for (const sx of [-3.5, 3.5]) for (const sz of [-1, 1]) { const m = add(new THREE.BoxGeometry(1, cy + 2, 1), '#4E8F8C', sx, cy / 2, sz * 7); m.rotation.x = sz * 0.3; }
    add(new THREE.CylinderGeometry(0.8, 0.8, 8, 8), '#2B1B17', 0, cy, 0).rotation.z = Math.PI / 2;
    const wheel = new THREE.Group(); wheel.position.set(0, cy, 0); g.add(wheel);
    const wadd = (geo, hex, x, y, z) => { const m = new THREE.Mesh(geo, phMat(hex)); m.position.set(x, y, z); wheel.add(m); return m; };
    for (const sx of [-2.2, 2.2]) { const t = wadd(new THREE.TorusGeometry(Rw, 0.45, 4, 36), '#E8413C', sx, 0, 0); t.rotation.y = Math.PI / 2; }
    for (let k = 0; k < 12; k++) { const a = k / 12 * Math.PI * 2; const sp = wadd(new THREE.BoxGeometry(0.4, Rw * 2, 0.4), '#F2C230', 0, 0, 0); sp.rotation.x = a; }
    const cabs = [];
    for (let k = 0; k < 12; k++) { const a = k / 12 * Math.PI * 2, c = new THREE.Mesh(new THREE.BoxGeometry(2.4, 2.4, 2.4), phMat(['#C8372D', '#3E7CC4', '#F2C230', '#2F6B4F'][k % 4])); c.position.set(0, Math.sin(a) * Rw - 1.6, Math.cos(a) * Rw); wheel.add(c); cabs.push([c, a]); }
    for (let k = 0; k < 24; k++) { const a = k / 24 * Math.PI * 2, b = glowMesh(new THREE.SphereGeometry(0.45, 6, 4), k % 2 ? '#FFD27A' : '#FF7A6A'); b.position.set(2.8, Math.sin(a) * Rw, Math.cos(a) * Rw); wheel.add(b); }
    g.userData.animate = t => { const rot = t * 0.08; wheel.rotation.x = rot; for (const [c, a] of cabs) { c.position.set(0, Math.sin(a) * Rw - 1.6, Math.cos(a) * Rw); c.rotation.x = -rot; } };
    g.userData.colliders = [{ x: 0, z: -7, r: 2, h: cy }, { x: 0, z: 7, r: 2, h: cy }]; g.userData.beacon = [0, cy + Rw + 1, 0];
  },
  dam(g, add, o) {
    const W = (o && o.width) || 140, gap = (o && o.gap) || 34, Hd = (o && o.height) || 34, half = W / 2;
    for (const sx of [-1, 1]) {
      const len = half - gap / 2, cx = sx * (gap / 2 + len / 2);
      add(new THREE.BoxGeometry(len, Hd + 1, 8), '#C9C2B4', cx, 1 - Hd / 2 - 0.5, 0);
      const bt = add(new THREE.BoxGeometry(len, Hd * 1.05, 5), '#B5AD9E', cx, 1 - Hd / 2, 9); bt.rotation.x = 0.42;
      add(new THREE.BoxGeometry(len, 1.2, 0.4), '#2B1B17', cx, 2, -3.8);
      for (let x = gap / 2 + 6; x < half - 2; x += 14) { add(new THREE.CylinderGeometry(0.2, 0.2, 5, 4), '#2B1B17', sx * x, 3.5, 3.5); const b = glowMesh(new THREE.SphereGeometry(0.6, 6, 4), '#FFD27A'); b.position.set(sx * x, 6.2, 3.5); g.add(b); }
      add(new THREE.BoxGeometry(5, 9, 6), '#E3A93B', sx * (gap / 2 + 3), 4.5, 0);
    }
    const b = glowMesh(new THREE.SphereGeometry(0.8, 8, 6), '#FFB030'); b.position.set(gap / 2 + 3, 10, 0); g.add(b);
    g.userData.colliders = [{ x: -(gap / 2 + 3), z: 0, r: 4, h: 9 }, { x: gap / 2 + 3, z: 0, r: 4, h: 9 }]; g.userData.beacon = [gap / 2 + 3, 10, 0];
  },
  blimp_wreck(g, add) {
    const body = add(new THREE.SphereGeometry(1, 20, 12), '#E8413C', 0, 9, 0); body.scale.set(11, 11, 34); body.rotation.x = 0.32;
    for (const z of [-14, -4, 6]) { const r = add(new THREE.TorusGeometry(10.6, 0.7, 4, 24), '#F2C230', 0, 9 - z * 0.33, z); r.rotation.x = 0.32; }
    for (const [rx, ry] of [[0, 1], [0, -1], [1, 0], [-1, 0]]) { const f = add(new THREE.BoxGeometry(rx ? 0.8 : 10, ry ? 10 : 0.8, 9), '#3E7CC4', rx * 9, 9 + 10 + ry * 9, 30); f.rotation.x = 0.32; }
    add(new THREE.BoxGeometry(6, 4, 12), '#D8C6A3', 0, 2, -4).rotation.x = 0.1;
    for (const x of [-2, 2]) { const w = glowMesh(new THREE.BoxGeometry(0.2, 1.4, 2), '#FFD27A'); w.position.set(x * 1.52, 2.4, -4); g.add(w); }
    const nose = add(new THREE.ConeGeometry(4, 6, 10), '#2B1B17', 0, 1, -32); nose.rotation.x = -Math.PI / 2 + 0.3;
    g.userData.colliders = [{ x: 0, z: -24, r: 8, h: 14 }, { x: 0, z: -8, r: 10, h: 18 }, { x: 0, z: 8, r: 10, h: 22 }, { x: 0, z: 24, r: 8, h: 26 }]; g.userData.beacon = [0, 28, 30];
  },
  wind_turbine(g, add, o) {
    const Ht = (o && o.height) || 58;
    add(new THREE.CylinderGeometry(1.1, 2.3, Ht, 10), '#F3F5F8', 0, Ht / 2, 0);
    add(new THREE.CylinderGeometry(2.6, 2.8, 1.4, 10), '#9FB3C8', 0, 0.7, 0);
    for (const y of [Ht * 0.25, Ht * 0.5]) add(new THREE.CylinderGeometry(1.15 + (1 - y / Ht) * 1.15, 1.2 + (1 - y / Ht) * 1.15, 0.6, 10), '#C8372D', 0, y, 0);
    add(new THREE.BoxGeometry(3.2, 3.2, 9), '#E9EEF5', 0, Ht + 1.4, 0.8);
    add(new THREE.SphereGeometry(1.7, 10, 8), '#C8372D', 0, Ht + 1.4, -4.2);
    const b = glowMesh(new THREE.SphereGeometry(0.6, 8, 6), '#FF4030'); b.position.set(0, Ht + 3.4, 2.5); g.add(b);
    g.userData.colliders = [{ x: 0, z: 0, r: 2.6, h: Ht }]; g.userData.beacon = [0, Ht + 3.4, 2.5]; g.userData.hub = [0, Ht + 1.4, -5.4];
  },
  lighthouse(g, add) {
    for (let k = 0; k < 5; k++) { const y0 = k * 4.6, s0 = 1 - k * 0.07, s1 = 1 - (k + 1) * 0.07; add(new THREE.CylinderGeometry(4 * s1, 4 * s0, 4.6, 12), k % 2 ? '#FFF8EC' : '#C8372D', 0, y0 + 2.3, 0); }
    add(new THREE.CylinderGeometry(3.6, 3.6, 0.8, 12), '#2B1B17', 0, 23.4, 0);
    const lamp = glowMesh(new THREE.CylinderGeometry(2.2, 2.2, 3, 10), '#FFE08A'); lamp.position.set(0, 25.3, 0); g.add(lamp);
    add(new THREE.ConeGeometry(3, 3, 10), '#C8372D', 0, 28.3, 0);
    add(new THREE.BoxGeometry(6, 3.5, 5), '#D8C6A3', 0, 1.75, 6);
    g.userData.colliders = [{ x: 0, z: 0, r: 4.5, h: 30 }]; g.userData.beacon = [0, 25.3, 0];
  },
};
function beam(g, ax, ay, az, bx, by, bz, r, hex) {
  const A = new THREE.Vector3(ax, ay, az), B = new THREE.Vector3(bx, by, bz), d = B.clone().sub(A), len = d.length();
  const m = new THREE.Mesh(new THREE.CylinderGeometry(r, r, len, 4), phMat(hex)); m.position.copy(A).add(B).multiplyScalar(0.5);
  m.quaternion.setFromUnitVectors(new THREE.Vector3(0, 1, 0), d.normalize()); g.add(m); return m;
}
function placeholder(type, opts) {
  const g = new THREE.Group(), sc = (opts && opts.scale) || 1;
  const add = (geo, hex, x, y, z) => { const m = new THREE.Mesh(geo, phMat(hex)); m.position.set(x, y, z); g.add(m); return m; };
  if (LANDMARK_PH[type]) { LANDMARK_PH[type](g, add, opts || {}); if (sc !== 1) g.scale.setScalar(sc); g.userData.placeholder = true; return g; }
  const d = PH[type] || ['box', 1, 1, 1, '#ff00ff', 0.5];
  const k = d[0];
  if (k === 'cone') { add(new THREE.CylinderGeometry(0.3, 0.4, 2, 5), '#8A5A3B', 0, 1, 0); add(new THREE.ConeGeometry(d[1], d[2], 6), d[3], 0, 2 + d[2] / 2, 0); g.userData.colliders = [{ x: 0, z: 0, r: d[4], h: d[2] }]; }
  else if (k === 'cyl') { add(new THREE.CylinderGeometry(d[1], d[1], d[2], 6), d[3], 0, d[2] / 2, 0); if (d[4]) g.userData.colliders = [{ x: 0, z: 0, r: d[4], h: d[2] }]; }
  else if (k === 'ball') { const m = add(new THREE.IcosahedronGeometry(d[1], 0), d[3], 0, d[2] / 2, 0); m.scale.y = d[2] / (2 * d[1]); if (d[4]) g.userData.colliders = [{ x: 0, z: 0, r: d[4], h: d[2] }]; }
  else if (k === 'box') { add(new THREE.BoxGeometry(d[1], d[2], d[3]), d[4], 0, d[2] / 2, 0); if (d[5]) g.userData.colliders = [{ x: 0, z: 0, r: d[5], h: d[2] }]; }
  else if (k === 'house') { add(new THREE.BoxGeometry(d[1], d[2], d[3]), d[4], 0, d[2] / 2, 0); const r = add(new THREE.ConeGeometry(Math.max(d[1], d[3]) * 0.75, d[2] * 0.7, 4), '#C8372D', 0, d[2] + d[2] * 0.35, 0); r.rotation.y = Math.PI / 4; const w = glowMesh(new THREE.BoxGeometry(d[1] * 0.5, 1.4, 0.3), '#FFD27A'); w.position.set(0, d[2] * 0.55, -d[3] / 2 - 0.1); g.add(w); g.userData.colliders = [{ x: 0, z: 0, r: d[5], h: d[2] * 1.6 }]; }
  else if (k === 'tent') { add(new THREE.CylinderGeometry(d[1], d[1], d[2] * 0.4, 10), '#FFF8EC', 0, d[2] * 0.2, 0); add(new THREE.ConeGeometry(d[1] * 1.1, d[2] * 0.6, 10), d[3], 0, d[2] * 0.7, 0); g.userData.colliders = [{ x: 0, z: 0, r: d[4], h: d[2] }]; }
  else if (k === 'arch') { const w = d[1], h = d[2]; add(new THREE.BoxGeometry(1, h, 1), d[3], -w / 2, h / 2, 0); add(new THREE.BoxGeometry(1, h, 1), d[3], w / 2, h / 2, 0); add(new THREE.BoxGeometry(w + 1, 1.4, 1), '#F2C230', 0, h, 0); g.userData.colliders = [{ x: -w / 2, z: 0, r: 0.8, h }, { x: w / 2, z: 0, r: 0.8, h }]; }
  else if (k === 'track') { const L = (opts && opts.length) || 10; add(new THREE.BoxGeometry(d[1], d[2], L), d[3], 0, d[2] / 2, 0); }
  else if (k === 'rail') { const L = (opts && opts.length) || 10; add(new THREE.BoxGeometry(d[1], d[1], L), d[3], 0, d[2], 0); add(new THREE.BoxGeometry(0.2, d[2], 0.2), '#555555', 0, d[2] / 2, -L / 2 + 0.5); add(new THREE.BoxGeometry(0.2, d[2], 0.2), '#555555', 0, d[2] / 2, L / 2 - 0.5); g.userData.rails = [[0, d[2] + d[1] / 2, -L / 2, 0, d[2] + d[1] / 2, L / 2]]; }
  else if (k === 'lamp') { add(new THREE.CylinderGeometry(0.15, 0.2, 5, 5), '#2B1B17', 0, 2.5, 0); const b = glowMesh(new THREE.SphereGeometry(0.5, 6, 4), '#FFD27A'); b.position.set(0, 5.3, 0); g.add(b); g.userData.colliders = [{ x: 0, z: 0, r: 0.4, h: 5 }]; }
  else if (k === 'lights') { const L = (opts && opts.length) || 20; add(new THREE.BoxGeometry(0.1, 0.1, L), '#2B1B17', 0, 5, 0); for (let z = -L / 2 + 1; z < L / 2; z += 2) { const b = glowMesh(new THREE.SphereGeometry(0.25, 5, 3), ['#FF6050', '#FFD27A', '#60C0FF'][(z | 0) & 1 ? 1 : (z | 0) % 3 ? 2 : 0]); b.position.set(0, 4.8 - Math.cos(z / L * Math.PI) * 0.6, z); g.add(b); } }
  if (sc !== 1) g.scale.setScalar(sc);
  g.userData.placeholder = true;
  return g;
}
let ARTREF = null; const BUILD_ERR = {}; const USED_PH = new Set();
function buildProp(type, opts) {
  let o = null;
  const rt = resolveType(type); if (rt.kit) { try { return kitBuild(rt.type, opts || {}); } catch (e) { console.warn('MAP kit ' + type, e && e.message); } } else type = rt.type;
  const artHas = !ARTTYPES || ARTTYPES.has(type);
  if (ARTREF && typeof ARTREF.build === 'function' && artHas) {
    try { o = ARTREF.build(type, opts || {}); } catch (e) { if (!BUILD_ERR[type]) { BUILD_ERR[type] = 1; console.warn('MAP: ART.build(' + type + ') threw', e && e.message); } o = null; }
  }
  if (!o || !o.isObject3D) { o = placeholder(type, opts || {}); USED_PH.add(type); }
  return o;
}

// ------------------------------------------------------------------ merging static props per chunk & material
const CHM = 320, CHN = Math.round((MAXX - MINX) / CHM);
const chunkOf = (x, z) => clamp(Math.floor((x - MINX) / CHM), 0, CHN - 1) + CHN * clamp(Math.floor((z - MINZ) / CHM), 0, CHN - 1);
const CULL = []; let PROP_FAR = 1300;
const TIER_SMALL = /^(speed_sign|string_mast|bone_tusk|glow_crystal|penguin|gold_flag|netting|wallride|banner_flag|light_pole|pipe_stack|floodlight|boulder|mailbox|picket_fence|fence|lamp_post|car|lawn_inflatable|flag|sign|checkpoint_gate|start_gate|finish_gate|mine_cart|snowman|pool_frozen|shop_stall|rail_candy|rail_flat|string_lights|train_track|fireworks_launcher|kicker_deco|crowd|bus|ice_sculpture|cave_entrance|dead_tree|cliff_rock)$/;
const TIER_BIG = /^(start_hut|house_gingerbread|house_wood|house_suburb|garage|cabin_log|lodge|church_bigtop|circus_tent|gondola_station|weather_station|water_tower|grandstand|billboard|snowcat)$/;
const TIER_FAR = { small: 300, mid: 950, big: 480 };
function tierOf(type) { return TIER_SMALL.test(type) ? 'small' : TIER_BIG.test(type) ? 'big' : 'mid'; }
// cheap far stand-in for a building: walls box + roof prism in the model's own colours (world space)
const _lb = new THREE.Box3();
const LO_CACHE = new Map();
function buildingLo(obj, key) {
  if (key && LO_CACHE.has(key)) { const c = LO_CACHE.get(key); if (!c) return null; obj.updateMatrixWorld(true); const m = c.clone(); m.applyMatrix4(obj.matrixWorld); return m; }
  const px = obj.position.clone(), rx = obj.rotation.clone(), sc = obj.scale.clone();
  obj.position.set(0, 0, 0); obj.rotation.set(0, 0, 0); obj.scale.set(1, 1, 1); obj.updateMatrixWorld(true);
  _lb.makeEmpty(); const parts = [];
  obj.traverse(o => { if (o.isMesh && o.geometry && o.geometry.attributes.position && !o.userData.glow && !(ARTGLOW && o.material === ARTGLOW)) { const g = o.geometry.clone(); g.applyMatrix4(o.matrixWorld); g.computeBoundingBox(); _lb.union(g.boundingBox); parts.push({ g, mat: o.material }); } });
  obj.position.copy(px); obj.rotation.copy(rx); obj.scale.copy(sc); obj.updateMatrixWorld(true);
  if (!parts.length || _lb.isEmpty()) { if (key) LO_CACHE.set(key, null); return null; }
  const w = _lb.max.x - _lb.min.x, d = _lb.max.z - _lb.min.z, h = Math.max(1, _lb.max.y), cxl = (_lb.max.x + _lb.min.x) / 2, czl = (_lb.max.z + _lb.min.z) / 2;
  const C = avgColors(parts, h), wallH = h * 0.6;
  const geos = [], put = (g, c) => { g = g.index ? g.toNonIndexed() : g; const n = g.attributes.position.count, a = new Float32Array(n * 3); for (let i = 0; i < n; i++) { a[i * 3] = c[0]; a[i * 3 + 1] = c[1]; a[i * 3 + 2] = c[2]; } g.setAttribute('color', new THREE.BufferAttribute(a, 3)); if (g.attributes.uv) g.deleteAttribute('uv'); g.computeVertexNormals(); geos.push(g); };
  const wall = new THREE.BoxGeometry(w * 0.9, wallH, d * 0.9); wall.translate(cxl, wallH / 2, czl); put(wall, C[1]);
  const roof = new THREE.CylinderGeometry(0, Math.max(w, d) * 0.62, h - wallH, 4, 1); roof.rotateY(Math.PI / 4); roof.scale(w / Math.max(w, d), 1, d / Math.max(w, d)); roof.translate(cxl, wallH + (h - wallH) / 2, czl); put(roof, C[2]);
  const m = THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false); m.deleteAttribute('normal'); m.computeVertexNormals();
  if (key) LO_CACHE.set(key, m);
  const w2 = m.clone(); w2.applyMatrix4(obj.matrixWorld); return w2;
}
function matKey(m) {
  if (m.userData && m.userData.mergeKey) return 'k:' + m.userData.mergeKey;
  if (m.isShaderMaterial) return m.uuid;
  return [m.type, m.color ? m.color.getHexString() : '', m.map ? m.map.uuid : '', m.vertexColors ? 1 : 0, m.transparent ? m.opacity : 1, m.side, m.flatShading ? 1 : 0, m.emissive ? m.emissive.getHexString() : '', m.name || '', m.onBeforeCompile && m.onBeforeCompile.toString().length > 30 ? m.uuid : ''].join('|');
}
function geoSig(g) { return Object.keys(g.attributes).sort().map(k => k + g.attributes[k].itemSize + (g.attributes[k].isInterleavedBufferAttribute ? 'i' : '')).join(',') + (g.index ? 'I' : 'N'); }
// v13: colours, normals and surface data are packed to bytes / shorts after merging (52 -> 28 bytes a vertex)
function packGeo(g, only) {
  const pk = (k, A, item, mul, norm) => { const a = g.attributes[k]; if (!a || !(a.array instanceof Float32Array)) return; const n = a.count, o = new A(n * item), q = a.itemSize, lim = A === Int8Array ? 127 : A === Uint8Array ? 255 : 32767, lo = A === Uint8Array ? 0 : -lim;
    for (let i = 0; i < n; i++) for (let j = 0; j < q; j++) o[i * item + j] = Math.max(lo, Math.min(lim, Math.round(a.array[i * q + j] * mul))); g.setAttribute(k, q === 4 ? new THREE.BufferAttribute(o, item, norm) : new THREE.InterleavedBufferAttribute(new THREE.InterleavedBuffer(o, item), q, 0, norm)); };
  if (only) { pk(only, Int16Array, 4, 1, false); return g; }
  pk('color', Uint8Array, 4, 255, true); pk('normal', Int8Array, 4, 127, true); pk('aMat', Int16Array, 4, 1, false); return g;
}
class Merger {
  constructor(opts) { this.buckets = new Map(); this.loose = []; this.global = !!(opts && opts.global); this.lo = new Map(); }
  addLo(geo, ch) { let b = this.lo.get(ch); if (!b) this.lo.set(ch, b = []); b.push(geo); }
  add(obj, tier, key) {
    tier = tier || 'mid';
    obj.updateMatrixWorld(true);
    let mergeable = true;
    obj.traverse(o => { if (o.isInstancedMesh || o.isPoints || o.isLine || o.isSprite || o.isSkinnedMesh || (o.userData && o.userData.animate && o !== obj) || (o.isMesh && (Array.isArray(o.material) || o.morphTargetInfluences))) mergeable = false; });
    if (!mergeable || obj.userData.animate) { this.loose.push(obj); return; }
    const ch = this.global ? -1 : chunkOf(obj.position.x, obj.position.z);
    if (tier === 'big' && !this.global) { try { const lg = buildingLo(obj, key); if (lg) this.addLo(lg, ch); } catch (e) { } }
    obj.traverse(o => {
      if (!o.isMesh || !o.visible) return;
      const g = o.geometry; if (!g || !g.attributes.position) return;
      if (Object.values(g.attributes).some(a => a.isInterleavedBufferAttribute)) { const c = o.clone(); c.matrixAutoUpdate = false; c.matrix.copy(o.matrixWorld); this.loose.push(c); return; }
      const key = ch + '#' + tier + '#' + matKey(o.material) + '#' + geoSig(g);
      let b = this.buckets.get(key); if (!b) this.buckets.set(key, b = { mat: o.material, geos: [], verts: 0, chunk: ch, tier });
      const gc = g.clone(); gc.applyMatrix4(o.matrixWorld);
      for (const k of Object.keys(gc.morphAttributes || {})) delete gc.morphAttributes[k];
      gc.groups = [];
      if (gc.attributes.aMat && gc.attributes.aMat.itemSize === 4) packGeo(gc, 'aMat');
      b.geos.push(gc); b.verts += gc.attributes.position.count;
    });
  }
  cull(m, ch, tier) {
    if (ch < 0) return;
    const ci = ch % CHN, cj = (ch / CHN) | 0, x0 = MINX + ci * CHM, z0 = MINZ + cj * CHM, key = ch + tier;
    let c = CULL.find(q => q.key === key); if (!c) CULL.push(c = { key, ch, x0, z0, x1: x0 + CHM, z1: z0 + CHM, objs: [], far: tier === 'lo' ? 3200 : TIER_FAR[tier], near: tier === 'lo' ? TIER_FAR.big : 0 });
    c.objs.push(m);
  }
  flush(root) {
    let meshes = 0;
    for (const [, b] of this.buckets) {
      let list = [b.geos];
      if (b.verts > 60000) { list = []; let cur = [], cv = 0; for (const g of b.geos) { if (cv + g.attributes.position.count > 60000 && cur.length) { list.push(cur); cur = []; cv = 0; } cur.push(g); cv += g.attributes.position.count; } if (cur.length) list.push(cur); }
      for (const geos of list) {
        let merged = null;
        try { merged = geos.length === 1 ? geos[0] : THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false); } catch (e) { merged = null; }
        if (merged) { packGeo(merged); const m = new THREE.Mesh(merged, b.mat); m.name = 'props_' + b.tier; m.matrixAutoUpdate = false; m.updateMatrix(); merged.computeBoundingSphere(); root.add(m); meshes++; this.cull(m, b.chunk, b.tier); }
        else for (const g of geos) { const m = new THREE.Mesh(g, b.mat); m.matrixAutoUpdate = false; root.add(m); meshes++; }
      }
      b.geos = null;   // the unmerged copies are only needed here (they used to stay in memory for good)
    }
    const lomat = LOMAT || (LOMAT = (ARTREF && ARTREF.materials && ARTREF.materials.prop) || new THREE.MeshLambertMaterial({ vertexColors: true, flatShading: true }));
    for (const [ch, geos] of this.lo) { const mg = THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false); if (!mg) continue; mg.computeBoundingSphere(); const m = new THREE.Mesh(mg, lomat); m.name = 'props_lo'; m.matrixAutoUpdate = false; root.add(m); meshes++; this.cull(m, ch, 'lo'); }
    for (const o of this.loose) { root.add(o); if (!this.global) CULL.push({ x0: o.position.x - 20, x1: o.position.x + 20, z0: o.position.z - 20, z1: o.position.z + 20, objs: [o], far: 700 }); }
    const nl = this.loose.length; this.buckets.clear(); this.lo.clear(); this.loose = []; return meshes + nl;
  }
}

// ------------------------------------------------------------------ instanced scatter (trees, rocks) with 3-tier distance LOD
// hi = the ART model near the camera, lo = cheap stacked-cone stand-in tinted with the model's own colours, far = a single
// cone/blob. The split is recomputed whenever the camera has moved ~30 m, so draw calls stay ~3 per type.
const LODSETS = []; let LOD_NEAR = 150, LOD_LO = 620, LOD_FAR = 2600; const _lodPos = { x: 1e9, z: 1e9 };
function avgColors(parts, h) {
  const bands = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]];
  for (const p of parts) {
    const pos = p.g.attributes.position, col = p.g.attributes.color;
    const mc = p.mat && p.mat.color ? p.mat.color : (p.mat && p.mat.uniforms && p.mat.uniforms.uColor ? p.mat.uniforms.uColor.value : { r: 0.3, g: 0.5, b: 0.35 });
    for (let i = 0; i < pos.count; i++) {
      const y = pos.getY(i) / Math.max(0.01, h), b = y < 0.25 ? 0 : y < 0.62 ? 1 : 2;
      const r = col ? col.getX(i) : mc.r, g = col ? col.getY(i) : mc.g, bl = col ? col.getZ(i) : mc.b;
      bands[b][0] += r; bands[b][1] += g; bands[b][2] += bl; bands[b][3]++;
    }
  }
  return bands.map((b, k) => b[3] ? [b[0] / b[3], b[1] / b[3], b[2] / b[3]] : (k ? [0.25, 0.48, 0.36] : [0.54, 0.35, 0.23]));
}
function makeLo(type, parts, far) {
  const box = new THREE.Box3(); for (const p of parts) { p.g.computeBoundingBox(); box.union(p.g.boundingBox); }
  const w = Math.max(0.5, Math.max(box.max.x - box.min.x, box.max.z - box.min.z)), h = Math.max(0.5, box.max.y - Math.max(0, box.min.y));
  const C = avgColors(parts, h), geos = [];
  const add = (g, c, y) => { g = g.index ? g.toNonIndexed() : g; g.translate(0, y || 0, 0); g.computeVertexNormals(); const n = g.attributes.position.count, a = new Float32Array(n * 3); for (let i = 0; i < n; i++) { a[i * 3] = c[0]; a[i * 3 + 1] = c[1]; a[i * 3 + 2] = c[2]; } g.setAttribute('color', new THREE.BufferAttribute(a, 3)); if (g.attributes.uv) g.deleteAttribute('uv'); geos.push(g); };
  if (/pine/.test(type)) {
    if (far) { add(new THREE.ConeGeometry(w * 0.46, h * 0.9, 4), C[1].map((v, i) => (v + C[2][i]) / 2), h * 0.55); }
    else {
      add(new THREE.CylinderGeometry(w * 0.05, w * 0.07, h * 0.25, 5), C[0], h * 0.125);
      add(new THREE.ConeGeometry(w * 0.5, h * 0.45, 7), C[1], h * 0.38);
      add(new THREE.ConeGeometry(w * 0.38, h * 0.38, 7), C[1].map((v, i) => (v + C[2][i]) / 2), h * 0.6);
      add(new THREE.ConeGeometry(w * 0.25, h * 0.3, 7), C[2], h * 0.82);
    }
  } else if (/dead_tree/.test(type)) {
    add(new THREE.CylinderGeometry(w * 0.03, w * 0.08, h, far ? 3 : 5), C[1], h / 2);
  } else if (/bush/.test(type)) {
    const g = new THREE.IcosahedronGeometry(0.5, 0); g.scale(w, h * 1.1, w); add(g, C[1], h * 0.45);
  } else if (/serac/.test(type)) {
    const g = new THREE.CylinderGeometry(0.3, 0.42, 1, far ? 4 : 5); g.rotateY(0.6); g.scale(w, h, w); g.rotateZ(0.1); add(g, C[1], h / 2);
  } else if (/crystal/.test(type)) {
    const g = new THREE.OctahedronGeometry(0.5, 0); g.scale(w * 0.6, h, w * 0.6); add(g, C[1], h / 2);
  } else {
    const g = far ? new THREE.TetrahedronGeometry(0.6, 0) : new THREE.DodecahedronGeometry(0.5, 0); g.scale(w, h, w); add(g, C[1], h / 2 + Math.min(0, box.min.y));
  }
  const m = geos.length > 1 ? THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false) : geos[0];
  const n = m.attributes.position.count, idx = new (n > 65535 ? Uint32Array : Uint16Array)(n); for (let i = 0; i < n; i++) idx[i] = i; m.setIndex(new THREE.BufferAttribute(idx, 1));
  return m;
}
let LOMAT = null;
function buildInstanced(root) {
  const groups = new Map();
  for (const s of SCATTER) { const v = /bush|dead_tree|boulder|cliff_rock|ice_crystal|serac/.test(s.type) ? s.variant % 2 : s.variant % 3, k = s.type + '|' + v; let a = groups.get(k); if (!a) groups.set(k, a = []); a.push(s); }
  const m4 = new THREE.Matrix4(), q = new THREE.Quaternion(), e = new THREE.Euler(), pos = new THREE.Vector3(), scl = new THREE.Vector3();
  let draws = 0, inst = 0;
  for (const [key, list] of groups) {
    const [type, vs] = key.split('|'), v = +vs;
    const tmpl = buildProp(type, { seed: 77 + v * 13, variant: v });
    tmpl.position.set(0, 0, 0); tmpl.rotation.set(0, 0, 0); tmpl.scale.set(1, 1, 1); tmpl.updateMatrixWorld(true);
    const parts = [];
    tmpl.traverse(o => { if (o.isMesh && !o.isInstancedMesh && o.geometry && !Array.isArray(o.material)) { const g = o.geometry.clone(); g.applyMatrix4(o.matrixWorld); parts.push({ g, mat: o.material }); } });
    if (!parts.length) continue;
    const tcol = (tmpl.userData.colliders && tmpl.userData.colliders[0]) || null;
    const n = list.length, M = new Float32Array(n * 16), X = new Float32Array(n), Z = new Float32Array(n);
    list.forEach((s, i) => {
      const y = sampleH(s.x, s.z) - (s.sink != null ? s.sink : 0.35) * s.s;
      e.set(/rock|boulder|crystal|serac/.test(type) ? (hash2(s.x | 0, s.z | 0, 3) - 0.5) * 0.5 : 0, s.rot, 0); q.setFromEuler(e);
      pos.set(s.x, y, s.z); scl.setScalar(s.s);
      m4.compose(pos, q, scl); m4.toArray(M, i * 16); X[i] = s.x; Z[i] = s.z;
      const r = (tcol ? (tcol.r || 0.6) : (type === 'boulder' ? 2.4 : type === 'cliff_rock' ? 3.5 : type === 'serac' ? 3.2 : /pine|dead/.test(type) ? 0.6 : 0)) * s.s;
      if (r > 0 && !/bush/.test(type)) addCollider(s.x, s.z, r, y, ((tcol && tcol.h) || 6) * s.s, type);
    });
    const hi = parts.map(p => { const im = new THREE.InstancedMesh(p.g, p.mat, n); im.count = 0; im.frustumCulled = false; im.matrixAutoUpdate = false; im.userData.scatter = type; im.name = 'scatter_hi'; root.add(im); draws++; return im; });
    const lomat = parts[0].mat && parts[0].mat.vertexColors ? parts[0].mat : (LOMAT || (LOMAT = (ARTREF && ARTREF.materials && ARTREF.materials.prop) || new THREE.MeshLambertMaterial({ vertexColors: true, flatShading: true })));
    let lo = null, far = null;
    try { lo = new THREE.InstancedMesh(makeLo(type, parts, false), lomat, n); if (/pine|cliff_rock|serac/.test(type)) far = new THREE.InstancedMesh(makeLo(type, parts, true), lomat, n); } catch (err) { lo = far = null; }
    for (const [im, nm] of [[lo, '_lo'], [far, '_far']]) if (im) { im.frustumCulled = false; im.matrixAutoUpdate = false; im.userData.scatter = type + nm; im.name = 'scatter' + nm; root.add(im); draws++; }
    LODSETS.push({ M, X, Z, n, hi, lo, far });
    inst += n;
  }
  updateLod(0, 0, true);
  return { draws, inst };
}
const _ldir = { x: 0, z: 0, all: true };
function updateLod(cx, cz, force, fx, fz) {
  // v13: scatter behind the camera isn't sent to the GPU at all; the set is refreshed on a 36 m move or a ~17 degree turn
  const l = Math.hypot(fx || 0, fz || 0), all = !(l > 0.35), dx0 = all ? 0 : fx / l, dz0 = all ? 0 : fz / l;
  if (!force && (cx - _lodPos.x) ** 2 + (cz - _lodPos.z) ** 2 < 36 * 36 && all === _ldir.all && (all || dx0 * _ldir.x + dz0 * _ldir.z > 0.955)) return false;
  _lodPos.x = cx; _lodPos.z = cz; _ldir.x = dx0; _ldir.z = dz0; _ldir.all = all;
  for (const c of CULL) {
    const dx = Math.max(c.x0 - cx, 0, cx - c.x1), dz = Math.max(c.z0 - cz, 0, cz - c.z1), far = c.far || PROP_FAR, d2 = dx * dx + dz * dz;
    const vis = d2 < far * far && d2 >= (c.near || 0) * (c.near || 0); for (const o of c.objs) o.visible = vis;
  }
  const R2 = LOD_NEAR * LOD_NEAR, L2 = LOD_LO * LOD_LO, F2 = LOD_FAR * LOD_FAR;
  for (const L of LODSETS) {
    let nh = 0, nl = 0, nf = 0;
    const hiArr = L.hi.length ? L.hi[0].instanceMatrix.array : null, loArr = L.lo ? L.lo.instanceMatrix.array : null, farArr = L.far ? L.far.instanceMatrix.array : null;
    for (let i = 0; i < L.n; i++) {
      const ex = L.X[i] - cx, ez = L.Z[i] - cz, d2 = ex * ex + ez * ez; if (d2 >= F2 || (!all && d2 > 8100 && ex * dx0 + ez * dz0 < 0.34 * Math.sqrt(d2))) continue; const src = L.M.subarray(i * 16, i * 16 + 16);
      if (d2 < R2 || !loArr) { if (hiArr) hiArr.set(src, nh * 16); nh++; }
      else if (d2 < L2) { loArr.set(src, nl * 16); nl++; }
      else if (farArr && d2 < F2) { farArr.set(src, nf * 16); nf++; }
    }
    for (let k = 0; k < L.hi.length; k++) { const im = L.hi[k]; if (k > 0) im.instanceMatrix.array.set(hiArr.subarray(0, nh * 16)); im.count = nh; im.instanceMatrix.updateRange.count = nh * 16; im.instanceMatrix.needsUpdate = true; }
    if (L.lo) { L.lo.count = nl; L.lo.instanceMatrix.updateRange.count = nl * 16; L.lo.instanceMatrix.needsUpdate = true; }
    if (L.far) { L.far.count = nf; L.far.instanceMatrix.updateRange.count = nf * 16; L.far.instanceMatrix.needsUpdate = true; }
  }
  return true;
}

// ------------------------------------------------------------------ v8 course kit: MAP's own geometry for course props
// Used when ART does not provide a type (ART types are feature-detected through ART.types). Everything is built as one
// vertex-coloured mesh per object on ART's shared prop material, so it merges into the same draw calls as ART's props.
// canonical MAP type -> ART candidates. An entry may be [artName, rotFix, optsFix(o)] when ART's model is laid out differently.
const KIT_ALIAS = {
  container: ['shipping_container', 'container', 'cargo_container'], scaffold: ['scaffold_tower', 'scaffold', 'scaffolding'],
  jumbo_screen: ['jumbo_screen', 'jumbotron', 'big_screen'], wallride: ['wallride', 'wallride_board', 'wall_ride'],
  start_hut: [['start_hut', Math.PI], 'start_house'], banner_flag: ['banner_flag', 'feather_flag', 'feather_banner'], light_pole: ['light_tower', 'light_pole'],
  netting: ['netting', ['safety_net', Math.PI / 2], 'race_netting', 'b_net'], pipe_stack: ['pipe_stack', 'pipes'],
  gantry: ['gantry', 'course_gantry', ['light_rig', 0, o => ({ length: (o.width || 24) + 2.4 })]],
};
const KIT_ONLY = new Set(['snowshed', 'mine_roof', 'ice_roof', 'tunnel_portal']);   // shaped to MAP's own terrain cuts: always MAP geometry
function resolveType(type) {
  if (KIT_ONLY.has(type)) return { type, kit: true };
  const al = KIT_ALIAS[type];
  if (al && ARTTYPES) for (const e of al) { const a = Array.isArray(e) ? e : [e]; if (ARTTYPES.has(a[0])) return { type: a[0], kit: false, rot: a[1] || 0, fix: a[2] }; }
  if (KIT[type] && !(ARTTYPES && ARTTYPES.has(type))) return { type, kit: true };
  return { type, kit: false };
}
let PROPMAT = null;
const _kc = new THREE.Color();
class Kit {
  constructor() { this.g = []; this.gl = []; this.col = []; this.rails = []; this.lights = []; }
  _put(geo, hex, list, x, y, z, rx, ry, rz, glow) {
    if (geo.attributes.uv) geo.deleteAttribute('uv');
    if (rx || ry || rz) geo.applyMatrix4(new THREE.Matrix4().makeRotationFromEuler(new THREE.Euler(rx || 0, ry || 0, rz || 0, 'YXZ')));
    geo.translate(x || 0, y || 0, z || 0);
    const n = geo.attributes.position.count, a = new Float32Array(n * 3), p = geo.attributes.position.array; _kc.set(hex);
    for (let i = 0; i < n; i++) { const ao = glow ? 1 : 0.8 + 0.2 * clamp(p[i * 3 + 1] / 1.4, 0, 1); a[i * 3] = _kc.r * ao; a[i * 3 + 1] = _kc.g * ao; a[i * 3 + 2] = _kc.b * Math.min(1, ao + 0.06); }
    geo.setAttribute('color', new THREE.BufferAttribute(a, 3)); list.push(geo); return geo;
  }
  box(w, h, d, hex, x, y, z, rx, ry, rz) { return this._put(new THREE.BoxGeometry(w, h, d), hex, this.g, x, y, z, rx, ry, rz); }
  cyl(rt, rb, h, seg, hex, x, y, z, rx, ry, rz) { return this._put(new THREE.CylinderGeometry(rt, rb, h, seg || 6), hex, this.g, x, y, z, rx, ry, rz); }
  gbox(w, h, d, hex, x, y, z, rx, ry, rz) { return this._put(new THREE.BoxGeometry(w, h, d), hex, this.gl, x, y, z, rx, ry, rz, true); }
  gsph(r, hex, x, y, z) { return this._put(new THREE.SphereGeometry(r, 6, 4), hex, this.gl, x, y, z, 0, 0, 0, true); }
  beam(ax, ay, az, bx, by, bz, r, hex, seg) {
    const d = new THREE.Vector3(bx - ax, by - ay, bz - az), len = d.length(); if (len < 1e-3) return;
    const g = new THREE.CylinderGeometry(r, r, len, seg || 4);
    g.applyMatrix4(new THREE.Matrix4().makeRotationFromQuaternion(new THREE.Quaternion().setFromUnitVectors(new THREE.Vector3(0, 1, 0), d.normalize())));
    return this._put(g, hex, this.g, (ax + bx) / 2, (ay + by) / 2, (az + bz) / 2);
  }
  // a chunk of ice or bone: a jittered block with flat faces
  ice(w, h, d, hex, x, y, z, seed, rx, rz) {
    const g = new THREE.BoxGeometry(w, h, d, 1, 2, 1).toNonIndexed(), a = g.attributes.position.array;
    for (let i = 0; i < a.length; i += 3) { const kx = Math.round(a[i] * 9), ky = Math.round(a[i + 1] * 9), kz = Math.round(a[i + 2] * 9), up = a[i + 1] / h + 0.5, n = q => hash2(kx * 7 + q, ky * 13 + kz * 31, 60 + (seed | 0)) - 0.5; const t = 1 - up * 0.28; a[i] = a[i] * t + n(1) * w * 0.34; a[i + 1] += up > 0.9 ? n(2) * h * 0.3 : 0; a[i + 2] = a[i + 2] * t + n(3) * d * 0.34; }
    g.computeVertexNormals(); return this._put(this._ix(g), hex, this.g, x, y, z, rx, 0, rz);
  }
  _ix(g) { if (g.index) return g; const n = g.attributes.position.count, a = new Uint16Array(n); for (let i = 0; i < n; i++) a[i] = i; g.setIndex(new THREE.BufferAttribute(a, 1)); return g; }   // every kit part is indexed, so they all merge
  geo(g, hex, x, y, z, rx, ry, rz, glow) { return this._put(this._ix(g), hex, glow ? this.gl : this.g, x, y, z, rx, ry, rz, glow); }
  gbeam(ax, ay, az, bx, by, bz, r, hex) { const n = this.g.length; this.beam(ax, ay, az, bx, by, bz, r, hex); if (this.g.length > n) this.gl.push(this.g.pop()); }
  // vertical wall strip through top[i] / bot[i] ([x,y,z] local), outward normal side nrm ([nx, nz]), both faces, cols per segment
  strip(top, bot, nrm, cols, th) {
    const n = top.length, pos = [], col = [], idx = []; th = th || 0.16;
    for (const f of [1, -1]) {
      const o = pos.length / 3;
      for (let i = 0; i < n; i++) for (const P of [top[i], bot[i]]) { pos.push(P[0] + nrm[0] * th * (f > 0 ? 0.5 : -0.5), P[1], P[2] + nrm[1] * th * (f > 0 ? 0.5 : -0.5)); _kc.set(cols[Math.min(i, cols.length - 1)]); col.push(_kc.r, _kc.g, _kc.b); }
      for (let i = 0; i < n - 1; i++) { const a = o + i * 2, b = a + 1, c = a + 2, d = a + 3; if (f > 0) idx.push(a, b, c, c, b, d); else idx.push(a, c, b, c, d, b); }
    }
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3)); g.setIndex(idx); g.computeVertexNormals();
    this.g.push(g); return g;
  }
  collide(x, z, r, h) { this.col.push({ x, z, r, h }); }
  done() {
    const grp = new THREE.Group();
    const mat = PROPMAT || (PROPMAT = (ARTREF && ARTREF.materials && ARTREF.materials.prop) || new THREE.MeshLambertMaterial({ vertexColors: true, flatShading: true }));
    if (this.g.length) { const m = new THREE.Mesh(this.g.length > 1 ? THREE.BufferGeometryUtils.mergeBufferGeometries(this.g, false) : this.g[0], mat); m.name = 'body'; grp.add(m); }
    if (this.gl.length) { const gm = this.gl.length > 1 ? THREE.BufferGeometryUtils.mergeBufferGeometries(this.gl, false) : this.gl[0]; const m = new THREE.Mesh(gm, GLOWMAT || (GLOWMAT = ARTGLOW || new THREE.MeshBasicMaterial({ vertexColors: true }))); m.userData.glow = true; m.name = 'glow'; grp.add(m); }
    if (this.col.length) grp.userData.colliders = this.col;
    if (this.rails.length) grp.userData.rails = this.rails;
    grp.userData.kit = true;
    return grp;
  }
}
const INK = '#2B1B17', STEEL = '#5E6878', CONC = '#A7AEB9', SNOWC = '#F7FAFF', ORANGE = '#FF6A2B';
const BOXCOLS = ['#C8372D', '#3E7CC4', '#2F6B4F', '#E3A93B', '#4E8F8C', '#E58C76'];
const KIT = {
  lip_paint(k, o) { // dye line + side poles on a kicker lip (local x across, slab follows the face via pitch)
    const W = o.width || 14, c = o.color || '#2F7FE0';
    k.box(W, 0.08, 0.9, c, 0, 0.04, -0.5); k.box(W, 0.08, 0.35, '#FFFFFF', 0, 0.05, -1.3);
    for (const sx of [-1, 1]) { k.cyl(0.06, 0.06, 1.6, 4, INK, sx * (W / 2 + 0.6), 0.8, -0.4); k.box(0.05, 0.4, 0.6, c, sx * (W / 2 + 0.6), 1.4, -0.1); }
  },
  netting(k, o) { // orange race netting along local z
    const L = o.length || 12;
    for (let z = -L / 2; z <= L / 2 + 0.01; z += L / Math.max(1, Math.round(L / 3))) k.cyl(0.05, 0.05, 1.7, 4, INK, 0, 0.85, z);
    k.box(0.05, 1.05, L, ORANGE, 0, 0.95, 0); k.box(0.07, 0.12, L, '#FFD8B8', 0, 1.5, 0); k.box(0.07, 0.1, L, '#B8401C', 0, 0.42, 0);
  },
  wallride(k, o) { // plywood wall-ride board along local x
    const L = o.length || 10, c = BOXCOLS[(o.seed | 0) % BOXCOLS.length];
    k.box(L, 3.4, 0.25, '#D8C6A3', 0, 1.9, 0); k.box(L, 0.5, 0.3, c, 0, 3.45, 0); k.box(L, 0.22, 0.3, INK, 0, 0.3, 0);
    k.box(L * 0.3, 1.2, 0.3, '#FFFFFF', -L * 0.2, 1.9, -0.02); k.box(L * 0.18, 1.2, 0.3, c, L * 0.18, 1.9, -0.02, 0, 0, 0.3);
    for (const x of [-L / 2 + 0.3, 0, L / 2 - 0.3]) k.box(0.2, 3.6, 0.6, '#8A5A3B', x, 1.8, 0.35);
  },
  container(k, o) {
    const c = BOXCOLS[(o.variant | 0) % 4], L = 12.2, W = 2.5, Hc = 2.6;
    k.box(W, Hc, L, c, 0, Hc / 2, 0);
    for (let z = -L / 2 + 0.6; z < L / 2; z += 0.9) for (const sx of [-1, 1]) k.box(0.08, Hc - 0.3, 0.32, shadeHex(c, 0.82), sx * (W / 2 + 0.03), Hc / 2, z);
    k.box(W + 0.06, 0.18, L + 0.06, shadeHex(c, 0.7), 0, 0.09, 0); k.box(W + 0.06, 0.16, L + 0.06, shadeHex(c, 0.75), 0, Hc - 0.08, 0);
    k.box(W - 0.3, Hc - 0.4, 0.08, shadeHex(c, 0.85), 0, Hc / 2, L / 2 + 0.05); for (const x of [-0.5, 0.5]) k.box(0.06, Hc - 0.5, 0.1, '#D8D8D8', x, Hc / 2, L / 2 + 0.1);
    k.box(W + 0.2, 0.35, L + 0.2, SNOWC, 0, Hc + 0.12, 0);
    for (const z of [-4.6, -1.6, 1.6, 4.6]) k.collide(0, z, 1.5, Hc);
  },
  snowshed(k, o) { // roof slab of a snow-shed tunnel, spanning local x, length along z (bottom of the slab at y = 0)
    const W = (o.width || 30) + 2, L = o.length || 10.4;
    k.box(W + 6, 0.9, L, '#7C8494', 0, 0.45, 0); k.box(W + 8, 1.2, L + 0.1, SNOWC, 0, 1.45, 0);
    k.box(W, 0.6, 0.8, '#6A7282', 0, -0.3, 0);
    if (o.lights) for (const x of [-W * 0.25, W * 0.25]) k.gbox(1.6, 0.12, 0.5, '#FFE7A8', x, -0.05, 0);
  },
  mine_roof(k, o) {
    const W = (o.width || 24) + 1, L = o.length || 10.4;
    for (const z of [-L / 2 + 0.5, L / 2 - 0.5]) { k.box(W + 1, 0.7, 0.6, '#6E4A30', 0, -0.2, z); for (const sx of [-1, 1]) k.box(0.6, 9, 0.6, '#6E4A30', sx * W / 2, -4.6, z); }
    for (let x = -W / 2; x <= W / 2; x += 1.3) k.box(1.2, 0.3, L, x % 2.6 < 1.3 ? '#8A5A3B' : '#7A4E33', x, 0.35, 0);
    k.box(W + 1.6, 1, L + 0.3, SNOWC, 0, 1, 0);
    if (o.lights) k.gsph(0.35, '#FFC46B', 0, -0.9, 0);
  },
  tunnel_portal(k, o) { // portal frame at a tunnel mouth: pillars both sides, header with hazard stripes, light bar
    const W = (o.width || 30) + 2, Ht = o.height || 8, mine = o.mine;
    if (o.iced) { for (const sx of [-1, 1]) { k.ice(4.5, Ht + 7, 4.5, '#BDE8FA', sx * (W / 2 + 1.8), (Ht + 4) / 2 - 1, 0, 3 + sx); k.ice(3, Ht + 1, 3, '#7CC9EE', sx * (W / 2 + 4.6), Ht / 2 - 1, 1.4, 7 + sx); } k.ice(W + 9, 4, 4.4, '#D6F2FC', 0, Ht + 2, 0, 5); for (let x = -W / 2 + 0.8; x < W / 2; x += 1.5) k.cyl(0.02, 0.24, 1 + ((x * 7.3) % 1 + 1) % 1 * 1.6, 4, '#E8F8FF', x, Ht - 0.6, -0.6, Math.PI, 0, 0); return; }
    const c1 = mine ? '#6E4A30' : CONC, c2 = mine ? '#8A5A3B' : '#8C93A0';
    for (const sx of [-1, 1]) { k.box(2.4, Ht + 3, 2.4, c1, sx * (W / 2 + 0.6), (Ht + 3) / 2 - 1, 0); k.box(2.8, 0.6, 2.8, c2, sx * (W / 2 + 0.6), Ht + 2.2, 0); }
    k.box(W + 4.6, 2.6, 2.2, c1, 0, Ht + 1.3, 0); k.box(W + 5.4, 0.9, 2.8, SNOWC, 0, Ht + 2.9, 0);
    for (let x = -W / 2, i = 0; x < W / 2; x += 1.6, i++) k.box(0.8, 0.7, 0.1, i % 2 ? INK : '#F2C230', x + 0.4, Ht + 0.6, -1.15, 0, 0, 0.5);
    k.box(W * 0.45, 1.3, 0.15, mine ? '#C4532E' : '#C8372D', 0, Ht + 1.6, -1.2);
    for (let x = -W / 2 + 2; x <= W / 2 - 2; x += 4) k.gbox(0.9, 0.3, 0.3, '#FFE7A8', x, Ht - 0.1, -0.9);
    if (!mine) for (const sx of [-1, 1]) k.box(0.5, 1.6, 0.5, '#F2C230', sx * (W / 2 - 0.6), 0.8, -1.6);
  },
  gantry(k, o) { // scaffold gantry over the run: two towers, a truss, a banner and a light bar (ride under it)
    const W = o.width || 30, Ht = o.height || 8, c = BOXCOLS[(o.seed | 0) % 4];
    for (const sx of [-1, 1]) {
      const cx = sx * (W / 2 + 1.2);
      for (const dx of [-1, 1]) for (const dz of [-1, 1]) k.cyl(0.09, 0.09, Ht + 4, 4, STEEL, cx + dx, (Ht + 4) / 2 - 3, dz);
      for (let y = -1; y < Ht; y += 2.2) { k.beam(cx - 1, y, -1, cx + 1, y + 2.2, -1, 0.05, STEEL); k.beam(cx - 1, y, 1, cx + 1, y + 2.2, 1, 0.05, STEEL); k.box(2.2, 0.08, 2.2, '#8A5A3B', cx, y + 2.2, 0); }
      k.box(2.4, 3.2, 0.1, c, cx, Ht - 3, -1.1); k.collide(cx, 0, 1.6, Ht + 1);
    }
    for (const y of [Ht, Ht + 1.6]) for (const z of [-0.8, 0.8]) k.cyl(0.11, 0.11, W + 4.4, 5, STEEL, 0, y, z, 0, 0, Math.PI / 2);
    for (let x = -W / 2 - 2; x < W / 2 + 2; x += 2) { k.beam(x, Ht, -0.8, x + 2, Ht + 1.6, -0.8, 0.05, STEEL); k.beam(x, Ht, 0.8, x + 2, Ht + 1.6, 0.8, 0.05, STEEL); }
    k.box(W * 0.7, 2.2, 0.12, '#FFFFFF', 0, Ht - 1.3, -0.9); k.box(W * 0.7, 0.4, 0.14, c, 0, Ht - 0.3, -0.92); k.box(W * 0.7, 0.4, 0.14, c, 0, Ht - 2.3, -0.92);
    for (let i = 0; i < 6; i++) k.box(W * 0.07, 1.2, 0.16, i % 2 ? INK : c, -W * 0.25 + i * W * 0.1, Ht - 1.3, -0.95, 0, 0, 0.3);
    for (let x = -W / 2 + 2; x <= W / 2 - 2; x += 5) { k.box(0.8, 0.5, 0.6, INK, x, Ht - 0.3, 0.6); k.gbox(0.6, 0.12, 0.45, '#FFF1C8', x, Ht - 0.6, 0.6); }
  },
  pipe_stack(k, o) {
    const L = o.length || 14;
    const P2 = [[-1.6, 1, '#E07B39'], [1.6, 1, '#9FB3C8'], [0, 2.7, '#C4532E']];
    for (const [x, y, c] of P2) { k.cyl(1, 1, L, 10, c, x, y, 0, 0, 0, Math.PI / 2); k.cyl(0.7, 0.7, L + 0.05, 10, INK, x, y, 0, 0, 0, Math.PI / 2); }
    k.box(L * 0.9, 0.4, 3.8, SNOWC, 0, 3.75, 0);
  },
  banner_flag(k, o) { // feather flag
    const c = o.color || BOXCOLS[(o.seed | 0) % BOXCOLS.length], h = 4.6;
    k.cyl(0.05, 0.06, h, 4, INK, 0, h / 2, 0);
    for (let i = 0; i < 6; i++) { const y = 1.4 + i * 0.52, w = 0.9 - Math.abs(i - 2.5) * 0.06; k.box(0.05, 0.54, w, i % 3 === 1 ? '#FFFFFF' : c, 0, y, w / 2 + 0.05 + i * 0.01); }
    k.box(0.1, 0.3, 0.5, INK, 0, 0.15, 0);
  },
  jumbo_screen(k, o) {
    const c = BOXCOLS[(o.seed | 0) % 4];
    for (const sx of [-1, 1]) { k.box(0.6, 9, 0.6, STEEL, sx * 4.4, 4.5, 0.6); k.collide(sx * 4.4, 0.6, 0.8, 9); }
    k.box(10, 6, 0.8, INK, 0, 9, 0); k.box(10.4, 0.5, 1, c, 0, 12.2, 0); k.box(10.4, 0.5, 1, c, 0, 5.8, 0);
    k.gbox(9, 5, 0.1, '#7FD3FF', 0, 9, -0.45); k.box(3, 1.2, 0.12, '#FFFFFF', -2, 10, -0.52); k.box(2.4, 1.2, 0.12, '#F2C230', 2.2, 8, -0.52);
  },
  scaffold(k, o) {
    const Ht = 8 + ((o.seed | 0) % 3) * 2, c = BOXCOLS[(o.seed | 0) % BOXCOLS.length];
    for (const dx of [-1.5, 1.5]) for (const dz of [-1.5, 1.5]) k.cyl(0.08, 0.08, Ht, 4, STEEL, dx, Ht / 2, dz);
    for (let y = 2; y <= Ht; y += 2) { k.box(3.2, 0.12, 3.2, '#8A5A3B', 0, y, 0); k.beam(-1.5, y - 2, -1.5, 1.5, y, -1.5, 0.05, STEEL); k.beam(1.5, y - 2, 1.5, -1.5, y, 1.5, 0.05, STEEL); }
    k.box(3.2, Ht * 0.45, 0.08, c, 0, Ht * 0.62, -1.6); k.box(2.2, Ht * 0.18, 0.1, '#FFFFFF', 0, Ht * 0.66, -1.65);
    k.box(0.9, 0.5, 0.6, INK, 0, Ht + 0.3, 0); k.gbox(0.7, 0.1, 0.45, '#FFF1C8', 0, Ht + 0.02, 0);
    k.collide(0, 0, 2.2, Ht);
  },
  light_pole(k, o) {
    const Ht = o.height || 9;
    k.cyl(0.12, 0.18, Ht, 6, STEEL, 0, Ht / 2, 0); k.box(3, 0.2, 0.2, STEEL, 0, Ht, 0);
    for (const x of [-1.3, 1.3]) { k.box(0.8, 0.45, 0.6, INK, x, Ht - 0.15, 0); k.gbox(0.62, 0.1, 0.45, '#FFF1C8', x, Ht - 0.42, 0); }
    k.box(0.5, 0.6, 0.5, CONC, 0, 0.3, 0); k.collide(0, 0, 0.35, Ht);
  },
  start_hut(k, o) {
    const c = o.color || '#C8372D';
    k.box(5, 3, 4, '#8A5A3B', 0, 1.5, 0); k.box(5.2, 0.6, 4.2, c, 0, 2.8, 0);
    k.box(6, 0.4, 5.4, SNOWC, 0, 3.4, 0, 0.12, 0, 0); k.box(1.2, 2, 0.1, INK, 1.2, 1, -2.02);
    k.gbox(1.6, 0.8, 0.1, '#FFD27A', -1.1, 1.8, -2.03);
    k.cyl(0.05, 0.05, 6, 4, INK, 2.8, 3, 2); k.box(0.05, 0.9, 1.6, c, 2.8, 5.4, 2.82);
    k.collide(0, 0, 3, 3.4);
  },
};
Object.assign(KIT, {
  serac(k, o) { // leaning glacier block, two or three stacked chunks
    const v = o.variant | 0;
    k.ice(6.4, 9, 5.6, '#CFEFFB', 0, 3.6, 0, v * 5 + 1, 0.06, 0.08); k.ice(4.2, 6, 3.8, '#8FD3F2', 3.2, 2, 1.4, v * 5 + 2, 0, -0.16);
    if (v) k.ice(3.6, 11, 3.4, '#E6F7FD', -2.6, 5, -0.8, v * 5 + 3, -0.08, 0.12); k.ice(4.8, 0.9, 4.4, SNOWC, 0.1, 8.2, 0, v * 5 + 4);
    k.collide(0, 0, 3.4, 9);
  },
  ice_roof(k, o) { // glacier tunnel roof, bottom at y = 0
    const W = (o.width || 30) + 2, L = o.length || 10.4, sd = (o.seed | 0) / 10;
    k.box(W + 8, 2.2, L + 0.2, '#9BD8F3', 0, 1.1, 0); k.box(W + 10, 1.4, L + 0.3, SNOWC, 0, 2.7, 0);
    for (const sx of [-1, 1]) k.box(5, 1.6, L, '#7CC9EE', sx * (W / 2 - 1.2), 0.1, 0, 0, 0, sx * 0.55);
    for (let i = 0; i < 7; i++) { const x = (hash2(i, sd, 5) - 0.5) * W * 0.8, h = 0.8 + hash2(i, sd, 6) * 2; k.cyl(0.02, 0.26, h, 4, '#E8F8FF', x, -h / 2 + 0.1, (hash2(i, sd, 7) - 0.5) * L * 0.8, Math.PI, 0, 0); }
    if (o.lights) for (const sx of [-1, 1]) k.gbox(0.5, 0.5, 2.2, '#6FE0FF', sx * W * 0.4, -0.3, 0);
  },
  ice_arch(k, o) { // natural ice bridge over a run
    const W = (o.width || 40) / 2, Ht = o.height || 15, n = 11, pts = [];
    for (let i = 0; i <= n; i++) { const t = i / n, a = Math.PI * t; pts.push([-Math.cos(a) * (W + 3), Math.sin(a) * Ht + (hash2(i, o.seed | 0, 3) - 0.5) * 1.4]); }
    for (let i = 0; i < n; i++) { const [ax, ay] = pts[i], [bx, by] = pts[i + 1], L = hyp(bx - ax, by - ay) + 2, th = 4 + 2.4 * Math.abs(i - (n - 1) / 2) / n * 2; k.ice(th * 0.8, L, 6, i % 2 ? '#BDE8FA' : '#A2DCF5', (ax + bx) / 2, (ay + by) / 2, 0, i + (o.seed | 0) * 3, 0, -Math.atan2(bx - ax, by - ay)); if (i > 2 && i < n - 3) k.ice(L * 0.9, 1.2, 5, SNOWC, (ax + bx) / 2, (ay + by) / 2 + th * 0.55, 0, i + 40); }
    for (const sx of [-1, 1]) { k.ice(8, 11, 9, '#8FD3F2', sx * (W + 5), 2, 0, 9 + sx); k.collide(sx * (W + 4.5), 0, 4, 12); }
    for (let i = 3; i < n - 2; i++) k.cyl(0.02, 0.35, 2.4, 4, '#E8F8FF', pts[i][0], pts[i][1] - 2.6, 1.2, Math.PI, 0, 0);
  },
  glow_crystal(k, o) {
    const c = [['#5BFFD0', '#2FB68F'], ['#7FD3FF', '#3E8FC8'], ['#D79BFF', '#8A56C8'], ['#8CFF9A', '#3FA65A']][(o.variant | 0) % 4], s = (o.scale || 1);
    for (let i = 0; i < 5; i++) { const a = i * 1.3 + (o.seed | 0), h = (i ? 2.6 + hash2(i, o.seed | 0, 4) * 3 : 7) * s, r = (i ? 1.6 : 0) * s, tl = i ? 0.35 : 0.05; const g = new THREE.CylinderGeometry(0.05, 0.62 * s * (i ? 0.7 : 1.1), h, 5); k.geo(g, i % 2 ? c[1] : c[0], Math.sin(a) * r, h * 0.42, Math.cos(a) * r, Math.cos(a) * tl, 0, -Math.sin(a) * tl, i % 2 === 0); }
    k.collide(0, 0, 1.6 * s, 6 * s);
  },
  speed_sign(k, o) { // big roadside radar board with chevrons
    const n = (o.seed | 0) % 3; for (const x of [-2, 2]) k.cyl(0.16, 0.2, 5, 5, STEEL, x, 2, 0); k.box(6.6, 4, 0.3, '#FF2E3B', 0, 6, 0); k.box(6, 3.4, 0.36, INK, 0, 6, 0);
    const c = ['#FFE330', '#FF7A3D', '#5BE14A'][n]; for (let i = 0; i < 3; i++) for (const u of [-1, 1]) k.gbox(0.55, 1.9, 0.2, c, -1.9 + i * 1.9, 6 + u * 0.62, -0.2, 0, 0, u * 0.7); k.collide(0, 0, 0.4, 8);
  },
  string_mast(k, o) { k.cyl(0.14, 0.2, 9, 6, '#F6F0E1', 0, 4.5, 0); for (let i = 0; i < 4; i++) k.box(0.42, 1, 0.42, i % 2 ? '#FF2FB9' : '#FFFFFF', 0, 1 + i * 2, 0); for (let i = 0; i < 8; i++) { const a = i / 8 * Math.PI * 2; k.gsph(0.26, ['#FFD27A', '#FF7ACB', '#7FD3FF'][i % 3], Math.sin(a) * 1.5, 8.6, Math.cos(a) * 1.5); k.beam(0, 9, 0, Math.sin(a) * 1.5, 8.6, Math.cos(a) * 1.5, 0.04, INK); } k.collide(0, 0, 0.5, 9); },
  city_block(k, o) { // plywood tower block: painted front with lit windows, scaffolding behind
    const v = o.variant | 0, W = [13, 10, 16, 11][v % 4], Ht = (o.height || [22, 30, 17, 36][v % 4]), c = ['#FF6FA8', '#22C7F0', '#FFE330', '#5BE14A', '#B98AE0', '#FF7A3D'][(o.seed | 0) % 6], d = shadeHex(c, 0.72);
    k.box(W, Ht, 5, c, 0, Ht / 2 - 1, 0); k.box(W + 0.7, 1, 5.6, INK, 0, Ht - 0.7, 0); k.box(W + 1, 0.6, 5.8, SNOWC, 0, Ht, 0); k.box(W + 0.4, 3.4, 5.3, INK, 0, 0.6, 0);
    const nx = Math.floor((W - 2) / 2.6), ny = Math.floor((Ht - 7) / 3.2);
    for (let i = 0; i < nx; i++) for (let j = 0; j < ny; j++) { const x = (i - (nx - 1) / 2) * 2.6, y = 5 + j * 3.2, h = hash2(i + v * 9, j, 70 + (o.seed | 0)); for (const f of [-1, 1]) if (h > 0.42) k.gbox(1.4, 1.8, 0.12, h > 0.8 ? '#FFE9A8' : '#FFC46B', x, y, f * 2.56); else k.box(1.4, 1.8, 0.12, d, x, y, f * 2.56); }
    for (const f of [-1, 1]) for (let i = 0; i < 3; i++) k.gbox(W * 0.22, 1.1, 0.14, ['#FF2FB9', '#22C7F0', '#FFE330'][(i + v) % 3], (i - 1) * W * 0.28, 1.4, f * 2.72);
    if (v % 2) { k.cyl(1.6, 1.6, 2.4, 8, '#8A5A3B', -W * 0.2, Ht + 1.6, 0); k.cyl(0.05, 1.9, 1.4, 8, '#C8372D', -W * 0.2, Ht + 3.4, 0); } else { k.box(W * 0.7, 3.2, 0.3, INK, 0, Ht + 2.2, 0); k.gbox(W * 0.6, 2.2, 0.4, '#FF2FB9', 0, Ht + 2.2, 0); }
    k.collide(-W / 4, 0, W / 3.4, Ht); k.collide(W / 4, 0, W / 3.4, Ht);
  },
  coaster_over(k, o) { // a hill of rollercoaster track crossing over the run
    const W = (o.width || 34) / 2 + 26, Ht = o.height || 19, n = 22, f = t => Ht * Math.pow(Math.sin(Math.PI * t), 1.3) + 1;
    let p = null; for (let i = 0; i <= n; i++) { const t = i / n, x = lerp(-W, W, t), y = f(t), z = Math.sin(t * Math.PI * 2) * 3; if (p) { for (const sz of [-1, 1]) k.beam(p[0], p[1], p[2] + sz, x, y, z + sz, 0.24, '#FF2FB9', 6); k.beam(p[0], p[1] - 1.1, p[2], x, y - 1.1, z, 0.3, '#F6F0E1', 6); k.beam(x, y, z - 1, x, y, z + 1, 0.12, '#FFE330'); k.beam(x, y, z, x, y - 1.1, z, 0.1, '#F6F0E1'); }
      if (i % 2 === 0 && Math.abs(x) > (o.width || 34) / 2 + 3) { for (const sz of [-1, 1]) k.beam(x, y - 1, z, x, -6, z + sz * 4, 0.2, '#F6F0E1'); if (y > 6) k.beam(x, y * 0.5, z - 2, x, y * 0.5, z + 2, 0.12, '#F6F0E1'); }
      if (i % 3 === 1) k.gsph(0.4, ['#FFD27A', '#FF7ACB', '#7FD3FF'][i % 3], x, y + 0.6, z); p = [x, y, z]; }
    const t = 0.36, cx = lerp(-W, W, t); for (let j = 0; j < 3; j++) { const u = t + j * 0.055, x = lerp(-W, W, u), y = f(u), r = Math.atan2(f(u + 0.02) - f(u - 0.02), W * 0.08); k.box(3.4, 1.5, 2.2, ['#C8372D', '#FFE330', '#22C7F0'][j], x, y + 1, Math.sin(u * Math.PI * 2) * 3, 0, 0, r); k.box(1.2, 1.2, 1.8, INK, x, y + 1.7, Math.sin(u * Math.PI * 2) * 3, 0, 0, r); }
    for (const sx of [-1, 1]) k.collide(sx * ((o.width || 34) / 2 + 6), 0, 1.6, 12);
  },
  coaster_loop(k, o) { // the big loop, standing across the run: ride through it
    const Rr = o.radius || 17, n = 34; let p = null;
    for (let i = 0; i <= n; i++) { const a = i / n * Math.PI * 2, x = Math.sin(a) * Rr, y = Rr - Math.cos(a) * Rr - 2, z = (i / n - 0.5) * 7; if (p) { for (const s2 of [-1, 1]) k.beam(p[0], p[1], p[2] + s2, x, y, z + s2, 0.3, '#FF2FB9', 6); k.beam(p[0] * 1.07, p[1], p[2], x * 1.07, y, z, 0.24, '#F6F0E1', 5); if (i % 2) k.gsph(0.36, i % 4 === 1 ? '#FFE330' : '#7FD3FF', x * 1.04, y, z); } k.beam(x, y, z - 1, x, y, z + 1, 0.13, '#FFE330'); p = [x, y, z]; }
    for (const sx of [-1, 1]) { k.beam(sx * Rr, Rr - 2, 0, sx * (Rr + 9), -6, 6, 0.35, '#F6F0E1', 6); k.beam(sx * Rr, Rr - 2, 0, sx * (Rr + 9), -6, -6, 0.35, '#F6F0E1', 6); k.beam(sx * Rr * 0.7, Rr * 1.7 - 2, 0, sx * (Rr + 9), -6, 0, 0.3, '#F6F0E1', 6); k.collide(sx * (Rr + 7), 0, 3, 14); }
  },
  drop_tower(k, o) {
    const Ht = 46; for (const x of [-1.6, 1.6]) for (const z of [-1.6, 1.6]) k.cyl(0.2, 0.26, Ht, 5, '#F6F0E1', x, Ht / 2, z); for (let y = 2; y < Ht; y += 4) { k.beam(-1.6, y, -1.6, 1.6, y + 4, -1.6, 0.1, '#B98AE0'); k.beam(1.6, y, 1.6, -1.6, y + 4, 1.6, 0.1, '#B98AE0'); k.gsph(0.4, (y / 4 | 0) % 2 ? '#FF7ACB' : '#FFE330', 1.9, y, -1.9); }
    k.cyl(4.4, 4.4, 2, 10, '#FF2FB9', 0, Ht * 0.7, 0); for (let i = 0; i < 10; i++) { const a = i / 10 * Math.PI * 2; k.box(1, 1.6, 0.9, i % 2 ? '#FFE330' : '#22C7F0', Math.sin(a) * 4.9, Ht * 0.7 - 1, Math.cos(a) * 4.9); } k.cyl(0.2, 3.4, 4, 8, '#C8372D', 0, Ht + 1.6, 0); k.gsph(1, '#FF5040', 0, Ht + 4, 0); k.cyl(6, 6.4, 1.6, 12, '#4B3A6E', 0, 0.5, 0); k.collide(0, 0, 6, Ht);
  },
  carousel(k, o) {
    k.cyl(8, 8.4, 1.4, 14, '#B98AE0', 0, 0.4, 0); k.cyl(1.4, 1.6, 7, 8, '#FFE330', 0, 4, 0); for (let i = 0; i < 14; i++) { const a = i / 14 * Math.PI * 2; const g = new THREE.CylinderGeometry(0.1, 9.2, 3.6, 14, 1, true, a, Math.PI * 2 / 14); k.geo(g, i % 2 ? '#FF6FA8' : '#FFF8EC', 0, 9, 0); k.gsph(0.3, '#FFD27A', Math.sin(a) * 9, 7.1, Math.cos(a) * 9); }
    for (let i = 0; i < 8; i++) { const a = i / 8 * Math.PI * 2, x = Math.sin(a) * 5.6, z = Math.cos(a) * 5.6; k.cyl(0.08, 0.08, 6, 4, '#FFE330', x, 4, z); k.box(0.8, 1, 2, i % 2 ? '#FFFFFF' : '#22C7F0', x, 2.8 + (i % 3) * 0.5, z, 0, a + Math.PI / 2, 0); k.box(0.4, 1.1, 0.5, i % 2 ? '#FFFFFF' : '#22C7F0', x + Math.cos(a) * 1, 3.7 + (i % 3) * 0.5, z - Math.sin(a) * 1, 0, a + Math.PI / 2, 0); } k.collide(0, 0, 9, 9);
  },
  clown_gate(k, o) { // ride into Frostland through the clown's mouth
    const W = (o.width || 30) / 2 + 4; const face = (r, hx, x, y, z, sx, sy, sz, gl) => { const g = new THREE.SphereGeometry(r, 14, 10); g.scale(sx || 1, sy || 1, sz || 1); k.geo(g, hx, x, y, z, 0, 0, 0, gl); };
    for (const s2 of [-1, 1]) { k.box(6, 17, 5, '#FFF8EC', s2 * (W + 2), 7, 0); k.box(2.4, 15, 6.2, '#FF1F33', s2 * (W - 1), 6.4, 0); face(5.4, '#FF7A3D', s2 * (W + 7), 18, 0, 1, 1.3, 0.8); k.collide(s2 * (W + 2), 0, 3.6, 16); }
    k.box(W * 2 + 9, 12, 5, '#FFF8EC', 0, 20, 0); k.box(W * 2, 2.6, 6.4, '#FF1F33', 0, 13.8, 0); for (let x = -W + 2.6; x < W - 1; x += 3.6) k.box(3, 3.2, 1.2, '#FFFFFF', x, 11.6, -2.6);
    for (const s2 of [-1, 1]) { face(3.4, '#22C7F0', s2 * 8.5, 21.5, -2, 1, 1.25, 0.4); face(2.4, '#FFE330', s2 * 8.5, 21.2, -3, 1, 1.1, 0.4, true); face(0.9, INK, s2 * 8, 21, -4, 1, 1, 0.4); } face(3.4, '#FF2E3B', 0, 17.4, -3.4); face(7, '#FFF8EC', 0, 25, 0, 2, 0.8, 0.35); k.cyl(0.1, 4, 8, 10, '#5BE14A', 0, 33, 0); k.gsph(1.2, '#FF2FB9', 0, 37.4, 0);
  },
  bone_rib(k, o) { // one pair of ribs meeting at the spine overhead
    const W = (o.width || 30) / 2 + 3, Ht = o.height || 15, n = 8;
    for (const sx of [-1, 1]) { let p = null; for (let i = 0; i <= n; i++) { const a = i / n * Math.PI / 2 * 1.12 - 0.19, x = sx * Math.cos(a) * W * (1 + 0.1 * Math.sin(a * 2)), y = Math.sin(a) * Ht, z = -Math.sin(i / n * 2.6) * 1.8; if (p) k.beam(p[0], p[1], p[2], x, y, z, 0.42 + 0.55 * i / n, i % 2 ? '#FFE7B4' : '#F2CF8E', 7); p = [x, y, z]; } k.collide(sx * (W + 0.4), 0, 1.5, Ht); }
    const v = new THREE.SphereGeometry(1.9, 8, 6); v.scale(1, 0.9, 1.5); k.geo(v, '#F2CF8E', 0, Ht + 0.5, 0); k.beam(0, Ht + 1, 0, 0, Ht + 5, 1.6, 0.55, '#FFE7B4', 6); for (const sx of [-1, 1]) k.beam(0, Ht + 0.6, 0, sx * 3.4, Ht + 1.8, 0.4, 0.4, '#FFE7B4', 5);
  },
  bone_skull(k, o) { // the big one: you come out between the teeth
    const W = (o.width || 30) / 2 + 4, B = '#FFE7B4', B2 = '#E6BF7C', s = (r, c, x, y, z, a, b, d, gl) => { const g = new THREE.SphereGeometry(r, 14, 10); g.scale(a, b, d); k.geo(g, c, x, y, z, 0, 0, 0, gl); };
    s(1, B, 0, 19, -4, W + 3, 10, 15, 0); k.box(W * 2 - 2, 6, 14, B2, 0, 13.6, 8, 0.12, 0, 0); k.box(W * 1.25, 5.5, 13, B, 0, 14.6, 12, 0.1, 0, 0); s(1, B, 0, 20, 10, W * 0.3, 7, 7, 0); { const g = new THREE.ConeGeometry(3.2, 6, 3); g.rotateY(Math.PI); g.scale(1, 1, 0.35); k.geo(g, '#1C1412', 0, 19, 17.2, 0, 0, 0); }
    for (const sx of [-1, 1]) { s(5.6, '#1C1412', sx * W * 0.56, 21.4, 9.4, 1.1, 1, 0.7, 0); s(2.2, '#6BFF7A', sx * W * 0.56, 21.2, 13.2, 1, 1, 0.5, true);  k.beam(sx * W * 0.2, 25.4, 12, sx * W * 0.98, 28, 8, 1.4, B2, 7);
      k.beam(sx * (W + 1), 13, -8, sx * (W + 2), -3, -4, 1.7, B, 7); k.beam(sx * (W + 2), -2, -5, sx * (W - 1), -1.4, 20, 1.6, B2, 7); k.collide(sx * (W + 2), -3, 2.6, 13); k.collide(sx * (W + 1), 8, 2.2, 5);
      let p = null; for (let i = 0; i <= 6; i++) { const t = i / 6, x = sx * (W * 0.7 + Math.sin(t * 2.4) * 9), y = 14 - t * 13 + t * t * 10, z = 14 + t * 20; if (p) k.beam(p[0], p[1], p[2], x, y, z, 1.5 * (1 - t * 0.75), '#FFFBE8', 7); p = [x, y, z]; } }
    for (let x = -W + 3; x <= W - 3; x += 3) { const nt = Math.abs(x) < W * 0.62, tz = nt ? 17.6 : 14; k.box(2.5, nt ? 4.6 : 3.4, 1.6, '#FFFBE8', x, nt ? 10.4 : 9.8, tz); } for (let i = 0; i < 4; i++) k.beam(0, 27, -10 - i * 5, 0, 31 - i, -13 - i * 5, 0.8, B2, 6);
  },
  bone_tusk(k, o) { let p = null; const sd = o.seed | 0, h = 5 + (sd % 4) * 1.6; for (let i = 0; i <= 5; i++) { const t = i / 5, x = Math.sin(t * 1.7) * h * 0.55, y = -0.6 + t * h; if (p) k.beam(p[0], p[1], 0, x, y, 0, 0.75 * (1.15 - t), '#FFE7B4', 6); p = [x, y]; } k.collide(0, 0, 0.9, h); },
  penguin(k, o) { const g = new THREE.SphereGeometry(0.62, 9, 7); g.scale(1, 1.45, 0.95); k.geo(g, INK, 0, 0.95, 0); const b = new THREE.SphereGeometry(0.5, 8, 6); b.scale(1, 1.4, 0.7); k.geo(b, '#FFFFFF', 0, 0.9, -0.3); k.geo(new THREE.SphereGeometry(0.4, 8, 6), INK, 0, 2, 0); k.geo(new THREE.ConeGeometry(0.14, 0.4, 5), '#FF9A2E', 0, 1.95, -0.5, -Math.PI / 2, 0, 0); for (const s2 of [-1, 1]) { k.box(0.1, 0.9, 0.4, INK, s2 * 0.68, 1, 0, 0, 0, s2 * 0.35); k.box(0.35, 0.12, 0.5, '#FF9A2E', s2 * 0.26, 0.08, -0.2); k.geo(new THREE.SphereGeometry(0.09, 5, 4), '#FFFFFF', s2 * 0.17, 2.1, -0.34); } if ((o.variant | 0) === 1) { k.cyl(0.4, 0.4, 0.08, 9, INK, 0, 2.36, 0); k.cyl(0.28, 0.28, 0.6, 9, INK, 0, 2.7, 0); k.cyl(0.29, 0.29, 0.12, 9, '#C8372D', 0, 2.48, 0); } },
  podium(k, o) { k.box(3.4, 1.4, 2.6, '#6E4A30', 0, 0.7, 0); k.box(3.8, 0.3, 3, '#8A5A3B', 0, 1.45, 0); k.box(1.6, 0.9, 0.12, '#FFE330', 0, 0.8, -1.35); k.cyl(0.05, 0.05, 1.2, 4, STEEL, 0.9, 2.1, -0.9); k.collide(0, 0, 1.8, 2); },
  igloo(k, o) { k.geo(new THREE.SphereGeometry(4.2, 12, 6, 0, Math.PI * 2, 0, Math.PI / 2), '#EAF6FC', 0, -0.3, 0); k.cyl(1.7, 1.7, 3, 8, '#D6ECF7', 0, 0.3, -4.4, Math.PI / 2, 0, 0); k.cyl(1.15, 1.15, 3.1, 8, INK, 0, 0.3, -4.45, Math.PI / 2, 0, 0); k.gbox(0.9, 0.7, 0.2, '#FFC46B', 0, 0.8, -5.9); k.collide(0, 0, 4.2, 4); },
  red_gate(k, o) { const W = 7; for (const sx of [-1, 1]) { k.cyl(0.42, 0.5, 9, 8, '#E8412E', sx * W, 4.2, 0); k.cyl(0.6, 0.6, 0.8, 8, INK, sx * W, 0.3, 0); k.collide(sx * W, 0, 0.6, 9); } k.box(W * 2 + 5, 0.9, 1.1, '#E8412E', 0, 8.6, 0); k.box(W * 2 + 6, 0.5, 1.5, INK, 0, 9.3, 0); k.box(W * 2 + 6.4, 0.3, 1.6, SNOWC, 0, 9.65, 0); k.box(W * 2 + 1, 0.6, 0.8, '#E8412E', 0, 6.7, 0); k.box(1.4, 1.6, 0.5, INK, 0, 7.7, 0); for (const sx of [-1, 1]) k.gsph(0.5, '#FFB04A', sx * (W - 1.4), 5.8, 0); },
  yeti(k, o) { // sat in his chair
    const F = '#F4F8FC', F2 = '#DCE7F2'; const s = (r, c, x, y, z, a, b, d) => { const g = new THREE.IcosahedronGeometry(r, 1); g.scale(a, b, d); k.geo(g, c, x, y, z); };
    k.box(11, 5, 9, '#7A3A2E', 0, 1.6, 2); k.box(11.6, 11, 2.6, '#8C4436', 0, 6, 6.6); for (const sx of [-1, 1]) { k.box(2.6, 4, 9, '#8C4436', sx * 6, 4.6, 2); s(2, F, sx * 5.4, 8.4, -0.6, 1, 1, 2); s(1.4, '#8FA6BE', sx * 5.6, 7.6, -4.4, 1.2, 0.9, 1.2); s(2.2, F2, sx * 2.6, 4.4, -4, 1, 1, 2.2); s(1.9, '#8FA6BE', sx * 2.8, 2.6, -8.6, 1.1, 0.7, 1.5); s(0.5, INK, sx * 1.2, 14.6, -2.7, 1, 1, 0.6); k.cyl(0.05, 0.6, 2.4, 6, '#C9B48A', sx * 2.4, 17.6, 0, 0, 0, -sx * 0.4); }
    s(4.6, F, 0, 8, 1.4, 1.05, 1.15, 0.95); s(3, F, 0, 14.6, 0, 1, 1.05, 0.95); s(1.9, '#8FA6BE', 0, 13.8, -1.6, 1, 0.9, 0.7); k.box(1.9, 0.35, 0.3, INK, 0, 13, -2.9); s(0.8, '#C8372D', 6.2, 9, -5, 0.7, 1.4, 0.7); k.collide(0, 2, 7, 16);
  },
  old_tv(k, o) { k.box(7, 5, 3.6, '#6E4A30', 0, 3, 0); k.gbox(5, 3.6, 0.2, '#8FE3FF', -0.6, 3.2, -1.86); k.box(0.9, 3.4, 0.24, INK, 2.7, 3.2, -1.82); k.beam(0, 5.5, 0, -2.6, 9, 0, 0.07, STEEL); k.beam(0, 5.5, 0, 2.6, 9, 0, 0.07, STEEL); k.collide(0, 0, 3.4, 5); },
  hot_tub(k, o) { k.cyl(4.4, 4.2, 2.2, 14, '#8A5A3B', 0, 0.9, 0); k.cyl(4.7, 4.7, 0.3, 14, '#6E4A30', 0, 2, 0); k.geo(new THREE.CylinderGeometry(4, 4, 0.12, 14), '#6FE8FF', 0, 2.12, 0, 0, 0, 0, true); for (let i = 0; i < 9; i++) { const g = new THREE.IcosahedronGeometry(0.8 + (i % 3) * 0.6, 0); k.geo(g, '#EEF6FC', Math.sin(i * 2.1) * 2.6, 3.6 + i * 0.8, Math.cos(i * 1.7) * 2.2); } for (const [x, c] of [[-1.8, '#EFE3C6'], [1.6, '#FFFFFF']]) { k.geo(new THREE.SphereGeometry(0.85, 9, 7), c, x, 2.9, 0.6); k.box(1.2, 0.3, 0.3, INK, x, 3, -0.2); } k.collide(0, 0, 4.6, 2.4); },
  saucer(k, o) { // nose down in the snow
    const m = (g, c, x, y, z, gl) => { g.rotateX(0.42); g.rotateZ(0.16); k.geo(g, c, x, y, z, 0, 0, 0, gl); }; const d = new THREE.SphereGeometry(13, 22, 8); d.scale(1, 0.2, 1); m(d, '#9FB3C8', 0, 5, 0); const r = new THREE.TorusGeometry(12.6, 0.8, 6, 26); r.rotateX(Math.PI / 2); m(r, '#5E6878', 0, 5, 0); const c = new THREE.SphereGeometry(5, 14, 8, 0, Math.PI * 2, 0, Math.PI / 2); c.translate(0, 1.6, 0); m(c, '#7DFFB0', 0, 5, 0, true);
    for (let i = 0; i < 12; i++) { const a = i / 12 * Math.PI * 2, b = new THREE.SphereGeometry(0.8, 7, 5); b.translate(Math.sin(a) * 10, 1.4, Math.cos(a) * 10); m(b, i % 2 ? '#7DFFB0' : '#FF7ACB', 0, 5, 0, true); } for (const sx of [-1, 1]) { k.geo(new THREE.SphereGeometry(0.75, 8, 7), '#7CCB6A', sx * 12 - 3, 2.5, 14); k.cyl(0.25, 0.4, 1.6, 6, '#7CCB6A', sx * 12 - 3, 1, 14); k.box(0.7, 0.16, 0.1, INK, sx * 12 - 3, 2.5, 13.3); } k.collide(0, 0, 11, 9);
  },
  ghost_train(k, o) { for (let i = 0; i < 3; i++) { const z = (i - 1) * 13, y = 2.6 + (i === 2 ? 0.8 : 0), rx = i === 2 ? 0.1 : 0; k.box(4, 4.2, 12, i ? '#5B6E63' : '#43564C', 0, y, z, rx, 0, i === 1 ? 0.06 : 0); k.box(4.6, 0.7, 12.4, SNOWC, 0, y + 2.3, z, rx, 0, 0); for (let j = 0; j < 4; j++) for (const sx of [-1, 1]) k.gbox(0.1, 1.2, 1.6, '#9CFFC4', sx * 2.05, y + 0.5, z - 4 + j * 2.6); for (const sx of [-1, 1]) for (const dz of [-4, 4]) k.cyl(0.8, 0.8, 0.4, 9, INK, sx * 1.8, 0.6, z + dz, 0, 0, Math.PI / 2); k.collide(0, z - 3.4, 2.6, 6); k.collide(0, z + 3.4, 2.6, 6); } k.cyl(0.7, 0.5, 2.4, 8, INK, 0, 6, -17); k.gsph(0.8, '#9CFFC4', 0, 3.4, -19.2); },
  big_screen(k, o) { for (const x of [-12, 0, 12]) { k.box(0.8, 20, 0.8, '#6E4A30', x, 8, 1.6); k.beam(x, 14, 1.6, x, -1, 9, 0.35, '#6E4A30'); } k.box(32, 15, 1, INK, 0, 12, 0.6); k.gbox(30, 13, 0.2, '#BFE6FF', 0, 12, -0.1); for (let i = 0; i < 9; i++) k.gbox(4 + (i * 7) % 11, 0.6, 0.24, i % 2 ? '#7F9FC0' : '#FFFFFF', (i * 37) % 22 - 11, 6.6 + i * 1.3, -0.14); k.box(34, 1, 1.6, SNOWC, 0, 19.9, 0.6); for (const x of [-12, 0, 12]) k.collide(x, 1, 3, 18); },
  galleon(k, o) { // tall ship frozen in at an angle
    const W1 = '#6E4A30', W2 = '#8A5A3B'; for (let i = 0; i < 9; i++) { const t = i / 8, z = -18 + i * 4.5, w = 9.5 * Math.sin(Math.min(1, t * 1.5 + 0.12) * Math.PI / 2) * (t > 0.9 ? 0.9 : 1), h = 8 + Math.pow(Math.abs(t - 0.45) * 2, 2) * 3.6; k.box(w, h, 4.7, i % 2 ? W1 : W2, 0, h / 2 - 2, z, 0, 0, 0.1); k.box(w + 0.6, 0.5, 4.7, '#E3A93B', 0, h - 2.2, z, 0, 0, 0.1); k.box(w * 0.86, 0.5, 4.6, SNOWC, 0, h - 1.7, z, 0, 0, 0.1); }
    k.beam(0, 8, -20, 0, 13, -32, 0.4, W2, 6); for (const [z, h] of [[-9, 25], [3, 31], [14, 22]]) { k.beam(0, 4, z, -3, h, z, 0.45, W1, 6); for (const y of [0.55, 0.8]) k.beam(-9 * (1.25 - y) - 2, h * y, z, 9 * (1.25 - y) - 2, h * y + 1, z, 0.22, W1, 5); k.box(12, h * 0.24, 0.3, '#EDE3CF', -1.6, h * 0.67, z - 0.5, 0.12, 0, 0.09); k.box(7, h * 0.2, 0.3, '#EDE3CF', -2.4, h * 0.9, z - 0.4, 0.1, 0, 0.09); } k.box(4, 2.4, 0.2, INK, -5, 31.6, 3); k.gbox(4, 1.6, 0.3, '#FFC46B', 0, 6, 20.6); for (const x of [-3, 3]) k.gsph(0.6, '#FFD27A', x, 10.6, 20); for (const z of [-15, -7, 1, 9, 17]) k.collide(0, z, 5.4, 12);
  },
  standing_stone(k, o) { const s2 = o.seed | 0; k.ice(3.4, 11 + (s2 % 3), 2.2, s2 % 2 ? '#7D8494' : '#8B8F9A', 0, 4, 0, s2, 0, ((s2 % 5) - 2) * 0.03); if (o.lintel) { k.ice(3.2, 10.6, 2.2, '#858A97', 8, 4, 0, s2 + 9); k.ice(13, 2.2, 2.8, '#767C8C', 4, 10.6, 0, s2 + 4); k.collide(8, 0, 1.8, 11); } k.box(3, 0.5, 2, SNOWC, 0, 9.8 + (s2 % 3), 0); k.collide(0, 0, 1.9, 11); },
  old_chair(k, o) { k.cyl(0.3, 0.45, 13, 6, '#7A5B47', 0, 5.6, 0); k.box(7, 0.5, 0.5, '#7A5B47', 0, 12, 0); for (const sx of [-1, 1]) { k.beam(sx * 3.2, 12, 0, sx * 3.2, 5.6, 0, 0.08, STEEL); k.box(2.4, 0.2, 1, '#B0452F', sx * 3.2, 5.4, 0, 0, 0, sx * 0.2); k.box(2.4, 1.2, 0.16, '#B0452F', sx * 3.2, 6, 0.5, 0, 0, sx * 0.2); } k.box(7.4, 0.3, 0.9, SNOWC, 0, 12.4, 0); k.collide(0, 0, 0.7, 12); },
  gold_flag(k, o) { k.cyl(0.04, 0.05, 2, 4, INK, 0, 1, 0); k.box(0.05, 0.6, 1, '#F2C230', 0, 1.7, 0.5); },
  camp_fire(k, o) { for (let i = 0; i < 5; i++) { const a = i * 1.25; k.beam(Math.sin(a) * 1.4, 0.2, Math.cos(a) * 1.4, 0, 1.5, 0, 0.2, '#6E4A30', 5); } k.geo(new THREE.ConeGeometry(0.9, 2.6, 6), '#FF9A2E', 0, 1.6, 0, 0, 0, 0, true); k.geo(new THREE.ConeGeometry(0.5, 1.7, 5), '#FFE9A8', 0.1, 1.5, -0.1, 0, 0, 0, true); k.collide(0, 0, 1.2, 2); },
  trilithon(k, o) { const s2 = o.seed | 0; for (const sx of [-1, 1]) { k.ice(3.6, 12, 3, sx > 0 ? '#7D8494' : '#8B8F9A', sx * 9.6, 4.4, 0, s2 + sx); k.collide(sx * 9.6, 0, 1.9, 11); } k.ice(25, 2.8, 3.6, '#767C8C', 0, 11.4, 0, s2 + 5); k.box(21, 0.5, 2.8, SNOWC, 0, 12.9, 0); },
  serac_big(k, o) { KIT.serac(k, { variant: 1 }); },
  couch(k, o) { k.box(7, 1.6, 3, '#5E8C5A', 0, 0.9, 0); k.box(7, 3, 1, '#6B9C66', 0, 2, 1.4); for (const sx of [-1, 1]) k.box(1, 2.4, 3, '#6B9C66', sx * 3.4, 1.3, 0); k.box(2, 0.2, 2, '#D9A933', 1.4, 1.8, 0, 0, 0.3, 0); k.collide(0, 0, 3, 3); },

});
function shadeHex(hex, k) { _kc.set(hex); _kc.multiplyScalar(k); return '#' + _kc.getHexString(); }
function kitBuild(type, opts) { const k = new Kit(); KIT[type](k, opts || {}); const g = k.done(); g.userData.kitType = type; return g; }

// ---- rails: tubes / boxes / logs on posts, following the snow, harvested into RAILS
function buildCourseRails(merger) {
  let n = 0;
  for (const r of COURSE_RAILS) {
    if (r.rideOn || !r.pts) continue;
    const W = []; let prev = 0;
    for (const [x, z, h, mode] of r.pts) { const y = mode === 'p' ? prev + h : sampleH(x, z) + h; W.push([x, y, z]); prev = y; }
    // keep every point clear of the snow (a bump under a straight segment would bury it)
    for (let i = 0; i < W.length - 1; i++) {
      const [ax, ay, az] = W[i], [bx, by, bz] = W[i + 1];
      let lift = 0; for (let t = 0.1; t < 1; t += 0.1) { const g = sampleH(lerp(ax, bx, t), lerp(az, bz, t)) + 0.32 - lerp(ay, by, t); if (g > lift) lift = g; }
      if (lift > 0) { W[i][1] += lift; W[i + 1][1] += lift; }
    }
    const k = new Kit(), o = W[0], kind = r.kind, c = r.color;
    const rad = kind === 'coaster' ? 0.2 : kind === 'log' ? 0.24 : kind === 'pipe' ? 0.2 : 0.075;
    for (let i = 0; i < W.length - 1; i++) {
      const a = W[i], b = W[i + 1], ax = a[0] - o[0], ay = a[1] - o[1], az = a[2] - o[2], bx = b[0] - o[0], by = b[1] - o[1], bz = b[2] - o[2];
      if (kind === 'box') {
        const len = hyp(bx - ax, bz - az), L3 = Math.hypot(bx - ax, by - ay, bz - az), hd = Math.atan2(bx - ax, bz - az), pitch = Math.atan2(ay - by, len);
        k.box(0.55, 0.16, L3, '#C9CED6', (ax + bx) / 2, (ay + by) / 2 - 0.08, (az + bz) / 2, pitch, hd, 0);
        k.box(0.62, 0.28, L3 + 0.05, c === '#2B1B17' ? '#F2C230' : c, (ax + bx) / 2, (ay + by) / 2 - 0.3, (az + bz) / 2, pitch, hd, 0);
      } else if (kind === 'log') k.beam(ax, ay - rad, az, bx, by - rad, bz, rad, i % 2 ? '#7A4E33' : '#8A5A3B', 7);
      else if (kind === 'fence') { k.beam(ax, ay - 0.05, az, bx, by - 0.05, bz, 0.08, '#F6F0E1', 5); }
      else if (kind === 'coaster') { // two tubes with ties: a real piece of track
        const l = hyp(bx - ax, bz - az) || 1, px = (bz - az) / l * 0.75, pz = -(bx - ax) / l * 0.75; k.beam(ax, ay - rad, az, bx, by - rad, bz, rad, '#FFE330', 6);
        for (const sd of [-1, 1]) k.beam(ax + px * sd, ay - 0.35, az + pz * sd, bx + px * sd, by - 0.35, bz + pz * sd, 0.13, c, 5);
        for (let t = 0.12; t < 1; t += 0.25) k.beam(lerp(ax, bx, t) - px, lerp(ay, by, t) - 0.38, lerp(az, bz, t) - pz, lerp(ax, bx, t) + px, lerp(ay, by, t) - 0.38, lerp(az, bz, t) + pz, 0.08, '#F6F0E1', 4);
      }
      else k.beam(ax, ay - rad, az, bx, by - rad, bz, rad, c, 6);
      RAILS.push({ a: [r1(a[0]), +(a[1]).toFixed(2), r1(a[2])], b: [r1(b[0]), +(b[1]).toFixed(2), r1(b[2])], type: 'course_' + kind, name: r.name });
      // posts (and pickets for a fence rail)
      const len = Math.hypot(bx - ax, bz - az), np = Math.max(1, Math.round(len / (kind === 'fence' ? 1.2 : kind === 'coaster' ? 8 : 3.2)));
      for (let j = 0; j <= np; j++) {
        if (j === 0 && i > 0) continue;
        const t = j / np, px = lerp(ax, bx, t), pz = lerp(az, bz, t), py = lerp(ay, by, t), gy = sampleH(px + o[0], pz + o[2]) - o[1];
        const top = py - (kind === 'box' ? 0.4 : rad * 2), hgt = top - gy + 0.3; if (hgt < 0.05) continue;
        if (kind === 'fence') k.box(0.12, hgt + 0.25, 0.1, '#F6F0E1', px, gy + (hgt + 0.25) / 2 - 0.3, pz);
        else if (kind === 'log') { if (j === 0 || j === np) k.box(0.3, hgt, 0.9, '#6E4A30', px, gy + hgt / 2 - 0.3, pz, 0, Math.atan2(bx - ax, bz - az), 0); }
        else if (kind === 'coaster') { k.cyl(0.14, 0.18, hgt, 5, '#F6F0E1', px, gy + hgt / 2 - 0.3, pz); }
        else { k.cyl(0.055, 0.055, hgt, 4, kind === 'box' ? STEEL : INK, px, gy + hgt / 2 - 0.3, pz); k.box(0.5, 0.06, 0.5, STEEL, px, gy - 0.25, pz); }
      }
    }
    const obj = k.done(); obj.position.set(o[0], o[1], o[2]); obj.updateMatrixWorld(true); merger.add(obj, 'small'); n++;
  }
  return n;
}
// ---- edge poles: one merged mesh per 320 m chunk
function buildMarkers(merger) {
  const by = new Map();
  for (const m of MARKERS) { const ch = chunkOf(m.x, m.z); let a = by.get(ch); if (!a) by.set(ch, a = []); a.push(m); }
  for (const [, list] of by) {
    const k = new Kit(), o = list[0], oy = sampleH(o.x, o.z);
    for (const m of list) {
      const x = m.x - o.x, z = m.z - o.z, y = sampleH(m.x, m.z) - oy - 0.3, h = m.h;
      k.cyl(0.055, 0.07, h + 0.3, 4, '#FFFFFF', x, y + (h + 0.3) / 2, z);
      k.cyl(0.075, 0.075, 0.55, 4, m.color, x, y + h + 0.05, z); k.cyl(0.075, 0.075, 0.18, 4, INK, x, y + h - 0.5, z);
      if (m.flag) k.box(0.04, 0.42, 0.75, m.color, x, y + h, z + 0.4);
    }
    const obj = k.done(); obj.position.set(o.x, oy, o.z); obj.updateMatrixWorld(true); merger.add(obj, 'mid');
  }
  return by.size;
}

// ---- built-jump side walls: every man-made kicker gets painted side boards that follow its profile (SSX-style built hits)
const KSIDE = { resort: ['#3E7CC4', '#FFFFFF'], park: ['#FF6A2B', '#2B1B17'], industrial: ['#F2C230', '#2B1B17'], ice: ['#6FB3D9', '#FFFFFF'], suburb: ['#C8372D', '#FFFFFF'], forest: ['#8A5A3B', '#C49A6C'], canyon: ['#C4532E', '#F0B060'], village: ['#B8743F', '#F6F0E1'], cat: ['#E3A93B', '#2B1B17'] };
function buildKickerSides(merger) {
  let n = 0;
  for (const f of SETPIECES) {
    if (f.t !== 'kicker' || f.natural || f.H < 1.5 || f.surf === 1) continue;
    const sx = Math.sin(f.hd), cz = Math.cos(f.hd), nx = cz, nz = -sx, hw = f.w / 2 + 0.25;
    const th = f.theme || (f.course ? 'park' : 'resort'), C = KSIDE[th] || KSIDE.park;
    const uEnd = f.gap ? 0.5 : (f.T || 0) > 0 ? f.T : 0.5, k = new Kit(), ox = f.x, oz = f.z, oy = sampleH(f.x, f.z);
    for (const sd of [-1, 1]) {
      const top = [], bot = [], cols = []; let i = 0;
      for (let u = -f.L + 0.5; u <= uEnd + 0.01; u += 1.2, i++) {
        const cxw = f.x + sx * u + nx * sd * hw, czw = f.z + cz * u + nz * sd * hw;
        const tp = sampleH(cxw - nx * sd * 0.8, czw - nz * sd * 0.8) + 0.6, bt = Math.min(tp - 0.6, sampleH(cxw + nx * sd * 1.2, czw + nz * sd * 1.2) - 0.5);
        top.push([cxw - ox, tp - oy, czw - oz]); bot.push([cxw - ox, bt - oy, czw - oz]); cols.push(Math.floor(i / 2) % 2 ? C[1] : C[0]);
      }
      if (top.length > 2) k.strip(top, bot, [nx * sd, nz * sd], cols, 0.18);
    }
    if (!k.g.length) continue;
    const obj = k.done(); obj.position.set(ox, oy, oz); obj.updateMatrixWorld(true); merger.add(obj, 'mid'); n++;
  }
  return n;
}

// ------------------------------------------------------------------ terrain meshes: 12 x 12 chunks, coarse (8 m) always, fine (4 m) built near the camera
const _col = new THREE.Color(), _c2 = new THREE.Color();
function terrainColorFallback(sid, slope, h, x, z, out) {
  const snow = [0.97, 0.97, 0.99], shade = [0.55, 0.64, 0.86];
  let c;
  switch (sid) {
    case 1: c = [1, 1, 1]; break;
    case 2: c = [0.72, 0.88, 0.96]; break;
    case 3: c = [0.77, 0.45, 0.28]; break;
    case 4: c = [0.62, 0.55, 0.5]; break;
    case 5: c = [0.54, 0.35, 0.23]; break;
    case 6: c = [0.99, 0.98, 0.95]; break;
    default: c = snow;
  }
  const k = (slope > 0.45 ? 0.8 : slope > 0.2 ? 0.4 : 0.06) * (sid === 3 || sid === 4 ? 0.35 : 1);
  return out.setRGB(lerp(c[0], shade[0], k), lerp(c[1], shade[1], k), lerp(c[2], shade[2], k));
}
// one generic tile mesher: vertices every `st` metres over [x0, x0+size] x [z0, z0+size], heights from the unified grid
const CHM_T = 480, TCN = Math.round((MAXX - MINX) / CHM_T), QS = CHM_T / 2; // terrain chunk size, chunks per axis, fine quad size
function makeTile(x0, z0, size, st, colorFn, soft) {
  const cols = Math.round(size / st) + 1, rows = cols, skirtN = 4 * cols;
  const nv = cols * rows + skirtN;
  const pos = new Float32Array(nv * 3), nor = new Float32Array(nv * 3), col = new Float32Array(nv * 3), sur = new Float32Array(nv);
  const rIn = new Uint8Array(cols * rows), HS = new Float32Array(cols * rows);
  let v = 0;
  const e = st <= 4 ? 2.5 : st <= 8 ? 5 : 8;   // v8: tighter normals on the near levels so kickers, rollers and berms read
  const put = (x, z, y, dy) => {
    const gx = (sampleH(x + e, z) - sampleH(x - e, z)) / (2 * e), gz = (sampleH(x, z + e) - sampleH(x, z - e)) / (2 * e), l = Math.hypot(gx, 1, gz);
    const nx = -gx / l, ny = 1 / l, nz = -gz / l;
    pos[v * 3] = x; pos[v * 3 + 1] = y + dy; pos[v * 3 + 2] = z;
    nor[v * 3] = nx; nor[v * 3 + 1] = ny; nor[v * 3 + 2] = nz;
    const c = cellIdx(x, z); let sid = SURF[c]; if (sid === 255) sid = 0;
    sur[v] = sid;
    colorFn(sid, 1 - ny, y, x, z, _col);
    let cr = _col.r, cg = _col.g, cb = _col.b;
    if (soft) { // soften surface borders (roads, ice, dirt) so they don't stair-step
      const sl = 1 - ny, r0 = cr, g0 = cg, b0 = cb; let wsum = 2; cr *= 2; cg *= 2; cb *= 2;
      for (let k = 0; k < 4; k++) {
        const qx = x + (k === 0 ? st : k === 1 ? -st : 0), qz = z + (k === 2 ? st : k === 3 ? -st : 0);
        let s2 = SURF[cellIdx(qx, qz)]; if (s2 === 255) s2 = 0;
        if (s2 === sid) { cr += r0; cg += g0; cb += b0; }
        else { colorFn(s2, sl, y, x, z, _c2); cr += _c2.r; cg += _c2.g; cb += _c2.b; }
        wsum++;
      }
      cr /= wsum; cg /= wsum; cb /= wsum;
    }
    col[v * 3] = cr; col[v * 3 + 1] = cg; col[v * 3 + 2] = cb;
    return v++;
  };
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
    const x = x0 + c * st, z = z0 + r * st, y = sampleH(x, z); HS[r * cols + c] = y;
    rIn[r * cols + c] = hyp(x, z) < CLIP_R ? 1 : 0;
  }
  const quadOk = (r, c) => rIn[r * cols + c] | rIn[r * cols + c + 1] | rIn[(r + 1) * cols + c] | rIn[(r + 1) * cols + c + 1];
  let any = false;
  for (let r = 0; r < rows - 1 && !any; r++) for (let c = 0; c < cols - 1; c++) if (quadOk(r, c)) { any = true; break; }
  if (!any) return null;
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) put(x0 + c * st, z0 + r * st, HS[r * cols + c], 0);
  const idx = [];
  for (let r = 0; r < rows - 1; r++) for (let c = 0; c < cols - 1; c++) {
    if (!quadOk(r, c)) continue;
    const a = r * cols + c, b = a + 1, cc = a + cols, d = cc + 1;
    idx.push(a, cc, b, b, cc, d);
  }
  const sk = st >= 16 ? 14 : st >= 8 ? 8 : 5;
  // skirts on all four edges hide cracks between neighbours of different detail
  const edge = (list, flip) => {
    const s0 = v; for (const [c, r] of list) put(x0 + c * st, z0 + r * st, HS[r * cols + c], -sk);
    for (let k = 0; k < list.length - 1; k++) {
      const a = list[k][1] * cols + list[k][0], b = list[k + 1][1] * cols + list[k + 1][0], sa = s0 + k, sb = s0 + k + 1;
      if (!rIn[a] && !rIn[b]) continue;
      if (flip) idx.push(a, sa, b, b, sa, sb); else idx.push(a, b, sa, sa, b, sb);
    }
  };
  const L = [], Rt = [], B = [], T = [];
  for (let r = 0; r < rows; r++) { L.push([0, r]); Rt.push([cols - 1, r]); }
  for (let c = 0; c < cols; c++) { B.push([c, 0]); T.push([c, rows - 1]); }
  edge(L, true); edge(Rt, false); edge(B, false); edge(T, true);
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(pos.subarray(0, v * 3), 3));
  g.setAttribute('normal', new THREE.BufferAttribute(nor.subarray(0, v * 3), 3));
  g.setAttribute('color', new THREE.BufferAttribute(col.subarray(0, v * 3), 3));
  g.setAttribute('surface', new THREE.BufferAttribute(sur.subarray(0, v), 1));
  g.setIndex(v > 65535 ? new THREE.Uint32BufferAttribute(idx, 1) : new THREE.Uint16BufferAttribute(idx, 1));
  g.computeBoundingSphere(); g.computeBoundingBox();
  return g;
}
// levels: 0 = fine (4 quads at 4 m), 1 = mid (8 m), 2 = low (16 m), 3 = far (32 m, always resident)
const TCHUNKS = []; let FINE_R = 260, MID_R = 820, LOW_R = 1900, TMAT = null, TCOLOR = null, TROOT = null; const _tPos = { x: 1e9, z: 1e9 };
const TSTEP = [4, 8, 16, 32];
function tMesh(g, name) { const m = new THREE.Mesh(g, TMAT); m.matrixAutoUpdate = false; m.updateMatrix(); m.name = name; m.userData.terrain = true; TROOT.add(m); MAP.stats.lodVerts += g.attributes.position.count; return m; }
function tDrop(m) { if (!m) return; TROOT.remove(m); m.geometry.dispose(); MAP.stats.lodVerts -= m.geometry.attributes.position.count; }
const TGROUPS = []; // 2 x 2 chunks share one far mesh (fewer draw calls for the distant mountain)
function buildTerrain(root, tmat, colorFn) {
  TMAT = tmat; TCOLOR = colorFn; TROOT = root; MAP.stats.lodVerts = 0;
  let tv = 0; const gmap = new Map();
  for (let cj = 0; cj < TCN; cj++) for (let ci = 0; ci < TCN; ci++) {
    const x0 = MINX + ci * CHM_T, z0 = MINZ + cj * CHM_T, x1 = x0 + CHM_T, z1 = z0 + CHM_T;
    const rmin = hyp(Math.max(x0, 0, -x1), Math.max(z0, 0, -z1));
    if (rmin > CLIP_R) continue;
    const gk = (ci >> 1) + (cj >> 1) * 64;
    let G = gmap.get(gk);
    if (!G) { G = { gi: ci >> 1, gj: cj >> 1, members: [], mesh: null, on: true }; gmap.set(gk, G); TGROUPS.push(G); }
    const c = { ci, cj, x0, z0, x1, z1, rmin, lv: [null, null, null, null], quads: [null, null, null, null], cur: 3, grp: G };
    G.members.push(c); TCHUNKS.push(c);
  }
  for (const G of TGROUPS) {
    const g = makeTile(MINX + G.gi * 2 * CHM_T, MINZ + G.gj * 2 * CHM_T, 2 * CHM_T, TSTEP[3], colorFn, false);
    if (g) { G.mesh = tMesh(g, 'terrain_far'); tv += g.attributes.position.count; }
  }
  return tv;
}
function updateTerrainLod(cx, cz, budget) {
  const jump = (cx - _tPos.x) ** 2 + (cz - _tPos.z) ** 2 > 500 * 500;
  _tPos.x = cx; _tPos.z = cz;
  if (jump) budget = 9999;
  const want = [];
  for (const c of TCHUNKS) {
    const dx = Math.max(c.x0 - cx, 0, cx - c.x1), dz = Math.max(c.z0 - cz, 0, cz - c.z1), d = hyp(dx, dz);
    c.d = d;
    const w = c.rmin > CLIP_R - 60 ? 3 : d < FINE_R + (c.cur === 0 ? 60 : 0) ? 0 : d < MID_R + (c.cur <= 1 ? 80 : 0) ? 1 : d < LOW_R + (c.cur <= 2 ? 100 : 0) ? 2 : 3;
    if (w === 0) { for (let q = 0; q < 4; q++) if (!c.quads[q]) want.push({ c, w, q, d }); }
    else if (w < 3 && !c.lv[w]) want.push({ c, w, d });
    // dispose far-away detail
    if (c.quads[0] || c.quads[1] || c.quads[2] || c.quads[3]) if (d > FINE_R + 420) { for (let q = 0; q < 4; q++) { if (c.quads[q] !== 'none') tDrop(c.quads[q]); c.quads[q] = null; } }
    if (c.lv[1] && d > MID_R + 500) { tDrop(c.lv[1]); c.lv[1] = null; }
    if (c.lv[2] && d > LOW_R + 600) { tDrop(c.lv[2]); c.lv[2] = null; }
    c.w = w;
  }
  want.sort((a, b) => a.d - b.d || a.w - b.w);
  for (const q of want) {
    if (budget <= 0) break;
    const c = q.c; budget--;
    if (q.w === 0) {
      if (c.quads[q.q]) continue;
      const qx = c.x0 + (q.q & 1) * QS, qz = c.z0 + (q.q >> 1) * QS;
      const g = makeTile(qx, qz, QS, TSTEP[0], TCOLOR, true);
      c.quads[q.q] = g ? tMesh(g, 'terrain_fine') : 'none';
      continue;
    }
    if (c.lv[q.w]) continue;
    const g = makeTile(c.x0, c.z0, CHM_T, TSTEP[q.w], TCOLOR, q.w === 1); if (!g) continue;
    c.lv[q.w] = tMesh(g, q.w === 1 ? 'terrain_mid' : 'terrain_low');
  }
  for (const G of TGROUPS) {
    const allFar = G.members.every(c => c.w === 3);
    G.on = allFar; if (G.mesh) G.mesh.visible = allFar;
    if (allFar) { for (const c of G.members) { for (let q = 0; q < 4; q++) { const m = c.quads[q]; if (m && m !== 'none') m.visible = false; } for (let L = 1; L < 4; L++) if (c.lv[L]) c.lv[L].visible = false; c.cur = 3; } continue; }
    for (const c of G.members) {
      const fineOk = c.quads[0] && c.quads[1] && c.quads[2] && c.quads[3];
      if (!c.lv[3] && (c.w === 3 || (!fineOk && !c.lv[1] && !c.lv[2]))) { const g = makeTile(c.x0, c.z0, CHM_T, TSTEP[3], TCOLOR, false); if (g) c.lv[3] = tMesh(g, 'terrain_far1'); }
      const has = L => L === 0 ? !!fineOk : !!c.lv[L];
      let use = c.w; if (!has(use)) { use = -1; for (const L of [c.w - 1, c.w + 1, c.w - 2, c.w + 2, c.w + 3, c.w - 3]) if (L >= 0 && L <= 3 && has(L)) { use = L; break; } }
      c.cur = use;
      for (let q = 0; q < 4; q++) { const m = c.quads[q]; if (m && m !== 'none') m.visible = use === 0; }
      for (let L = 1; L < 4; L++) if (c.lv[L]) c.lv[L].visible = L === use;
    }
  }
}
// fine detail everywhere within radius (prepareAt / spawns)
function forceTerrainAt(x, z) { updateTerrainLod(x, z, 9999); }

// ------------------------------------------------------------------ backdrop: valley rim + a full ring of far peaks (no borders anywhere)
const BACK_PEAKS = [ // [azimuth, radius, height, footprint radius]  (v5 ring, doubled)
  [8, 6000, 900, 1400], [32, 5300, 620, 1040], [52, 7000, 1250, 1640], [78, 5600, 740, 1200], [100, 6600, 1100, 1520], [126, 5200, 580, 960],
  [146, 7400, 1380, 1760], [170, 5800, 840, 1280], [196, 6800, 1160, 1560], [220, 5400, 680, 1120], [244, 7200, 1280, 1640], [268, 5700, 780, 1240],
  [290, 6500, 1030, 1400], [312, 7600, 1440, 1800], [334, 5500, 710, 1120], [352, 7000, 1120, 1520],
  [20, 10400, 2200, 2400], [70, 11200, 2400, 2600], [118, 10600, 2300, 2600], [165, 11400, 2500, 2600], [205, 10200, 2100, 2400], [245, 11600, 2600, 2800],
  [280, 10800, 2300, 2600], [318, 11200, 2400, 2600], [345, 10000, 2000, 2300],
].map(([a, r, h, rad]) => { const [x, z] = pol(a, r); return { x, z, h, rad, a }; });
function ringH(x, z) {
  const r = rOf(x, z), a = azOf(x, z);
  let h = PROF(Math.min(r, 4600)) + ss(3400, 3800, r) * (70 * Math.sin((a * 5 + 30) * D2R) * Math.sin((a * 3 + 70) * D2R) + 40 * Math.sin((a * 11 + 10) * D2R));
  h += ss(4400, 6400, r) * 110 * vnoise(x / 800, z / 800, 91);
  for (const p of BACK_PEAKS) {
    const dx = x - p.x, dz = z - p.z, d = hyp(dx, dz) / p.rad; if (d >= 1) continue;
    const th = Math.atan2(dz, dx), arm = 1 + 0.35 * Math.cos(4 * th + p.a) + 0.15 * Math.cos(9 * th + p.a * 2);
    const rid = 1 - Math.abs(vnoise(x / 320, z / 320, 33));
    h += p.h * Math.pow(1 - d, 1.25 + 0.6 * (1 - arm)) * (0.85 + 0.15 * arm) * (0.9 + 0.25 * (rid * rid - 0.3));
  }
  return h;
}
function buildBackdrop(colorFn) {
  const RR = [3756, 3812, 3900, 4000, 4150, 4300, 4500, 4700, 4900, 5120, 5360, 5600, 5860, 6120, 6400, 6700, 7000, 7320, 7660, 8000, 8400, 8840, 9300, 9800, 10300, 10800, 11400, 12000, 12800, 13800, 15000];
  const AS = 640, nr = RR.length, nv = nr * (AS + 1);
  const pos = new Float32Array(nv * 3), col = new Float32Array(nv * 3), sur = new Float32Array(nv), H2 = new Float32Array(nv);
  for (let k = 0; k < nr; k++) for (let s = 0; s <= AS; s++) {
    const a = s / AS * 360, r = RR[k], [x, z] = pol(a, r), v = k * (AS + 1) + s;
    const h = r < 3830 ? sampleH(x, z) - 2.5 : ringH(x, z);
    pos[v * 3] = x; pos[v * 3 + 1] = h; pos[v * 3 + 2] = z; H2[v] = h;
  }
  const idx = [];
  for (let k = 0; k < nr - 1; k++) for (let s = 0; s < AS; s++) { const a = k * (AS + 1) + s, b = a + 1, c = a + AS + 1, d = c + 1; idx.push(a, c, b, b, c, d); }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(pos, 3));
  g.setIndex(new THREE.Uint32BufferAttribute(idx, 1));
  g.computeVertexNormals();
  const nrm = g.attributes.normal, pine = new THREE.Color('#2E5C4C'), rock = new THREE.Color('#6E7C9C');
  for (let v = 0; v < nv; v++) {
    const x = pos[v * 3], z = pos[v * 3 + 2], h = H2[v], ny = nrm.getY(v), slope = 1 - ny, r = rOf(x, z);
    const snowLine = 420 + 70 * vnoise(x / 1000, z / 1000, 5);
    const sid = h > snowLine ? 1 : 0;
    colorFn(sid, slope, h, x, z, _col);
    const forest = ss(snowLine + 10, snowLine - 120, h) * ss(3860, 4300, r) * (1 - ss(5800, 6800, r)) * 0.75 * ss(-0.15, 0.35, vnoise(x / 520, z / 520, 17));
    _col.lerp(pine, forest);
    if (slope > 0.6 && h > snowLine) _col.lerp(rock, ss(0.6, 1.0, slope) * 0.45);
    col[v * 3] = _col.r; col[v * 3 + 1] = _col.g; col[v * 3 + 2] = _col.b; sur[v] = sid;
  }
  g.setAttribute('color', new THREE.BufferAttribute(col, 3));
  g.setAttribute('surface', new THREE.BufferAttribute(sur, 1));
  g.computeBoundingSphere();
  return g;
}

// ------------------------------------------------------------------ gondola & toy train (animated, unmerged)
const ANIM = [];
function buildGondola(root, merger, GONDOLA) {
  const st = GONDOLA.stations, chair = !!GONDOLA.chair;
  let towerH = 17.6;
  const pts = [];
  for (let L = 0; L < st.length - 1; L++) {
    const [ax, az] = st[L], [bx, bz] = st[L + 1], len = hyp(bx - ax, bz - az), n = Math.max(2, Math.round(len / 160));
    pts.push({ x: ax, z: az, station: true });
    for (let k = 1; k < n; k++) {
      let t = k / n, x = lerp(ax, bx, t), z = lerp(az, bz, t);
      for (let tries = 0; tries < 8 && (CLR[cellIdx(x, z)] < 6 || slopeAt(x, z) > 1.2); tries++) { t += (tries % 2 ? -1 : 1) * (tries + 1) * 10 / len; x = lerp(ax, bx, t); z = lerp(az, bz, t); }
      pts.push({ x, z });
    }
  }
  pts.push({ x: st[st.length - 1][0], z: st[st.length - 1][1], station: true });
  const hd = (a, b) => Math.atan2(b.x - a.x, b.z - a.z);
  for (let i = 0; i < pts.length; i++) {
    const p = pts[i], y = sampleH(p.x, p.z);
    if (!p.station) {
      const prev = pts[i - 1], next = pts[i + 1];
      const tw = buildProp('gondola_tower', { seed: i });
      tw.position.set(p.x, y - 0.3, p.z); tw.rotation.y = hd(prev, next);
      if (tw.userData.cableHeight) towerH = tw.userData.cableHeight; else if (tw.userData.placeholder) towerH = 16;
      tw.updateMatrixWorld(true); harvest(tw, { type: 'gondola_tower' }); harvestLights(tw, null); merger.add(tw);
      GONDOLA.towers.push({ x: p.x, z: p.z });
    }
    p.y = y + (p.station ? 5 : towerH);
  }
  // keep the cable clear of the snow between towers
  for (let i = 0; i < pts.length - 1; i++) {
    const a = pts[i], b = pts[i + 1];
    for (let t = 0.1; t < 1; t += 0.1) { const g = sampleH(lerp(a.x, b.x, t), lerp(a.z, b.z, t)) + 12, c = lerp(a.y, b.y, t); if (c < g) { const k = g - c; if (!a.station) a.y += k; if (!b.station) b.y += k; } }
  }
  GONDOLA.line = pts;
  for (const off of [-3, 3]) {
    const a2 = []; for (let i = 0; i < pts.length; i++) { const a = pts[Math.max(0, i - 1)], b = pts[Math.min(pts.length - 1, i + 1)], h = hd(a, b); a2.push(pts[i].x + Math.cos(h) * off, pts[i].y, pts[i].z - Math.sin(h) * off); }
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(a2, 3));
    const line = new THREE.Line(g, new THREE.LineBasicMaterial({ color: 0x2B1B17 })); line.matrixAutoUpdate = false; root.add(line);
  }
  const segLen = []; let total = 0; for (let i = 0; i < pts.length - 1; i++) { const l = hyp(pts[i + 1].x - pts[i].x, pts[i + 1].z - pts[i].z); segLen.push(l); total += l; }
  const posAt = (s, out) => { s = ((s % total) + total) % total; let i = 0; while (i < segLen.length - 1 && s > segLen[i]) { s -= segLen[i]; i++; } const a = pts[i], b = pts[i + 1], t = s / segLen[i]; out.x = lerp(a.x, b.x, t); out.y = lerp(a.y, b.y, t) - 0.3 - Math.sin(Math.PI * t) * 2.2; out.z = lerp(a.z, b.z, t); out.h = Math.atan2(b.x - a.x, b.z - a.z); return out; };
  const cabins = new THREE.Group(); cabins.name = chair ? 'chairCabins' : 'gondolaCabins'; root.add(cabins);
  const ncab = chair ? 24 : 26, list = [];
  for (let k = 0; k < ncab; k++) { const c = buildProp('gondola_cabin', { seed: k + (chair ? 50 : 0), variant: chair ? 2 : k % 3, scale: chair ? 0.8 : 1 }); if (chair) c.scale.setScalar(0.8); if (c.userData.placeholder) c.position.y = -4; cabins.add(c); list.push({ obj: c, s: (k / ncab) * total * 2 }); }
  const tmp = {};
  const anim = (t) => {
    for (const c of list) {
      const s = c.s + t * 6, ss2 = s % (total * 2), up = ss2 > total, d = up ? total * 2 - ss2 : ss2;
      posAt(d, tmp); const off = up ? 3 : -3;
      c.obj.position.set(tmp.x + Math.cos(tmp.h) * off, tmp.y, tmp.z - Math.sin(tmp.h) * off); c.obj.rotation.y = tmp.h;
      const ddx = c.obj.position.x - _lodPos.x, ddz = c.obj.position.z - _lodPos.z; c.obj.visible = ddx * ddx + ddz * ddz < 820 * 820;   // v8: far cabins are specks: skip their draw calls
    }
  };
  anim(0); cabins.userData.animate = anim; ANIM.push(anim);
}
function trainBridgeY(b) { const [ax, az] = pol(b.a - b.len / 2 / (TRAIN.r + UP) / D2R, TRAIN.r), [bx, bz] = pol(b.a + b.len / 2 / (TRAIN.r + UP) / D2R, TRAIN.r); return Math.max(sampleH(ax, az), sampleH(bx, bz)); }
function buildTrain(root) {
  const tr = buildProp('train', { seed: 3 }), g = new THREE.Group(); g.add(tr); g.name = 'toyTrain'; root.add(g);
  const pts = TRAIN.pts, segL = []; let total = 0; for (let i = 0; i < pts.length - 1; i++) { const l = hyp(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]); segL.push(l); total += l; }
  for (const b of TRAIN.bridges) b.y = trainBridgeY(b);
  const yAt = (x, z) => { const a = azOf(x, z); for (const b of TRAIN.bridges) if (Math.abs(adiff(a, b.a)) * D2R * (TRAIN.r + UP) < b.len / 2) return b.y + 1.2; return sampleH(x, z); };
  const anim = (t) => {
    const p = (t * 9) % (total * 2), fwd = p < total; let s = fwd ? p : total * 2 - p, i = 0;
    while (i < segL.length - 1 && s > segL[i]) { s -= segL[i]; i++; }
    const a = pts[i], b = pts[i + 1], k = s / segL[i], x = lerp(a[0], b[0], k), z = lerp(a[1], b[1], k);
    g.position.set(x, yAt(x, z), z); g.rotation.y = Math.atan2(b[0] - a[0], b[1] - a[1]) + (fwd ? 0 : Math.PI);
    if (tr.userData.animate) { try { tr.userData.animate(t); } catch (e) { } }
  };
  anim(0); g.userData.animate = anim; ANIM.push(anim);
}

// ------------------------------------------------------------------ wind turbine rotors: one instanced mesh, spun every frame
const ROTORS = [];
function buildRotors(root) {
  if (!ROTORS.length) return;
  const geos = [];
  for (let k = 0; k < 3; k++) { const b = new THREE.BoxGeometry(1.6, 26, 0.35); b.translate(0, 13.5, 0); b.rotateZ(k * Math.PI * 2 / 3); geos.push(b.index ? b.toNonIndexed() : b); }
  for (const g of geos) if (g.attributes.uv) g.deleteAttribute('uv');
  const geo = THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false);
  const im = new THREE.InstancedMesh(geo, phMat('#F3F5F8'), ROTORS.length); im.name = 'turbineRotors'; im.frustumCulled = false; root.add(im);
  const m4 = new THREE.Matrix4(), q = new THREE.Quaternion(), qz = new THREE.Quaternion(), e = new THREE.Euler(), one = new THREE.Vector3(1, 1, 1), ax = new THREE.Vector3(0, 0, 1);
  const anim = t => {
    for (let i = 0; i < ROTORS.length; i++) {
      const R0 = ROTORS[i]; e.set(0, R0.rot, 0); q.setFromEuler(e); qz.setFromAxisAngle(ax, t * 1.1 + i * 1.7); q.multiply(qz);
      m4.compose(R0.p, q, one); im.setMatrixAt(i, m4);
    }
    im.instanceMatrix.needsUpdate = true;
  };
  anim(0); ANIM.push(anim);
}

// ------------------------------------------------------------------ night lights
let ARTGLOW = null; const _box = new THREE.Box3(), _sz = new THREE.Vector3(), _ctr = new THREE.Vector3();
const LIGHT_R = { light_pole: 18, gantry: 10, snowshed: 9, mine_roof: 8, tunnel_portal: 10, jumbo_screen: 12, scaffold: 10, start_hut: 8, floodlight: 34, wind_turbine: 10, lamp_post: 13, string_lights: 7, house_gingerbread: 9, house_wood: 9, house_suburb: 9, lodge: 16, church_bigtop: 14, shop_stall: 7, gondola_station: 12, weather_station: 10, observatory: 14, cabin_log: 8, garage: 7, banner_arch: 9 };
function glowColorOf(o) {
  const c = o.geometry.attributes.color; if (!c) return '#FFD27A';
  let r = 0, g = 0, b = 0; const n = Math.min(c.count, 60), step = Math.max(1, (c.count / n) | 0); let k = 0;
  for (let i = 0; i < c.count; i += step) { r += c.getX(i); g += c.getY(i); b += c.getZ(i); k++; }
  _col.setRGB(r / k, g / k, b / k); const m = Math.max(_col.r, _col.g, _col.b) || 1; _col.multiplyScalar(1 / m);
  return '#' + _col.getHexString();
}
function harvestLights(obj, p) {
  const type = p ? p.type : 'prop';
  obj.traverse(o => {
    if (!o.isMesh || !(o.userData.glow || (ARTGLOW && o.material === ARTGLOW))) return;
    const g = o.geometry; if (!g.boundingBox) g.computeBoundingBox();
    _box.copy(g.boundingBox).applyMatrix4(o.matrixWorld); _box.getSize(_sz); _box.getCenter(_ctr);
    const ext = Math.max(_sz.x, _sz.y, _sz.z), color = glowColorOf(o), r = LIGHT_R[type] || clamp(6 + ext, 6, 16);
    if (ext > 9 && /string_lights|banner|stall|wheel|dam/.test(type) || ext > 16) {
      const n = Math.min(12, Math.ceil(ext / 6)), ax = _sz.x >= _sz.z ? 'x' : 'z';
      for (let k = 0; k < n; k++) { const t = (k + 0.5) / n; LIGHTS.push({ x: r1(ax === 'x' ? lerp(_box.min.x, _box.max.x, t) : _ctr.x), y: r1(_ctr.y), z: r1(ax === 'z' ? lerp(_box.min.z, _box.max.z, t) : _ctr.z), color, r: Math.min(r, 8), kind: type }); }
    } else LIGHTS.push({ x: r1(_ctr.x), y: r1(_ctr.y), z: r1(_ctr.z), color, r, kind: type });
  });
}
const BEACONS = []; let NIGHT = false, beaconMesh = null;
function buildBeacons(root) {
  if (!BEACONS.length) return;
  const geos = [];
  for (const b of BEACONS) { const g = new THREE.SphereGeometry(1.3, 8, 6); g.translate(b.x, b.y, b.z); const n = g.attributes.position.count, c = new THREE.Color(b.color), a = new Float32Array(n * 3); for (let i = 0; i < n; i++) { a[i * 3] = c.r; a[i * 3 + 1] = c.g; a[i * 3 + 2] = c.b; } g.setAttribute('color', new THREE.BufferAttribute(a, 3)); g.deleteAttribute('uv'); geos.push(g); }
  const mg = THREE.BufferGeometryUtils.mergeBufferGeometries(geos, false);
  beaconMesh = new THREE.Mesh(mg, ARTGLOW || GLOWMAT || new THREE.MeshBasicMaterial({ vertexColors: true })); beaconMesh.name = 'beacons'; beaconMesh.matrixAutoUpdate = false; beaconMesh.visible = false; root.add(beaconMesh);
  ANIM.push(t => { if (beaconMesh) beaconMesh.visible = NIGHT && (t % 1.6) < 0.9; });
}
function setNight(on) { NIGHT = !!on; if (beaconMesh) beaconMesh.visible = NIGHT; MAP.isNight = NIGHT; }

// ------------------------------------------------------------------ build
function build(scene, ART, onProgress) {
  const t0 = performance.now();
  const prog = (k, msg) => { if (onProgress) try { onProgress(k, msg); } catch (e) { } };
  ARTREF = ART || null;
  if (ART && Array.isArray(ART.types)) ARTTYPES = new Set(ART.types);
  ARTGLOW = (ART && ART.materials && ART.materials.glow) || null; if (ARTGLOW) GLOWMAT = ARTGLOW;
  prog(0.05, 'Sculpting the mountain');
  gen();
  const root = new THREE.Group(); root.name = 'MAP'; scene.add(root); MAP.root = root;
  prog(0.35, 'Laying snow');
  const colorFn = (ART && typeof ART.surfaceColor === 'function') ? ((s, sl, h, x, z, out) => { try { ART.surfaceColor(s, sl, h, x, z, out); return out; } catch (e) { return terrainColorFallback(s, sl, h, x, z, out); } }) : terrainColorFallback;
  const tmat = (ART && ART.terrainMaterial) || new THREE.MeshLambertMaterial({ vertexColors: true });
  const tT = performance.now();
  const tv = buildTerrain(root, tmat, colorFn);
  try { const bd = buildBackdrop(colorFn); const bm = new THREE.Mesh(bd, tmat); bm.name = 'backdrop'; bm.matrixAutoUpdate = false; root.add(bm); MAP.stats.backdropVerts = bd.attributes.position.count; } catch (e) { console.warn('MAP backdrop failed', e); }
  MAP.stats.terrainMeshMs = Math.round(performance.now() - tT);
  MAP.terrainTiles = TGROUPS.map(G => G.mesh).filter(Boolean);
  prog(0.55, 'Building Alpenglow Village');
  const tP = performance.now();
  const merger = new Merger(), lmMerger = new Merger({ global: true });
  const counts = {};
  const TPL = new Map();
  for (const p of PROPS) {
    let obj;
    if (!p._rf) { p._rf = 1; const rt = resolveType(p.type); if (!rt.kit) { if (rt.rot) p.rot += rt.rot; if (rt.fix) p.opts = Object.assign({}, p.opts, rt.fix(p.opts)); } }
    if (p.course && !p.rideOn) { const o = p.opts, key = p.type + '|' + (o.variant | 0) + '|' + ((o.seed | 0) % 3) + '|' + (o.length || '') + '|' + (o.width || '') + '|' + (o.text || '') + '|' + (o.color || '') + '|' + (o.lights ? 1 : 0) + '|' + (o.scale || ''); let t = TPL.get(key); if (!t) { t = buildProp(p.type, o); TPL.set(key, t); } obj = t.clone(); }
    else obj = buildProp(p.type, p.opts);
    let y = sampleH(p.x, p.z);
    if (p.deckBridge) { const d = DECKS.find(q => q.name === p.deckBridge.name); y = (d.y0 + d.y1) / 2; p.pitch = Math.atan2(d.y0 - d.y1, d.len); }
    else if (p.trainBridge) y = trainBridgeY(p.trainBridge);
    else if (p.onPipeDeck) y = sampleH(p.x, p.z);
    else if (p.onQP) { const f = p.onQP; const u = f.deckU + (f.deck || 6) - 1; p.x = f.x + Math.sin(f.hd) * u; p.z = f.z + Math.cos(f.hd) * u; y = sampleH(p.x, p.z) - 0.3; }
    else if (p.onKicker) {
      const f = p.onKicker, sx = Math.sin(f.hd), cz = Math.cos(f.hd);
      const y0 = sampleH(f.x - sx * f.L, f.z - cz * f.L), y1 = sampleH(f.x, f.z) - f.H;
      y = (y0 + y1) / 2 - 0.15; p.pitch = Math.atan2(y0 - y1, f.L);
    }
    else if (p.onMega) {
      const f = p.onMega, sx = Math.sin(f.hd), cz = Math.cos(f.hd), y0 = f._P[f.A - f.L], y1 = f._P[f.A];
      p.x = f.x - sx * f.L / 2; p.z = f.z - cz * f.L / 2; y = (y0 + y1) / 2 - 0.2; p.pitch = Math.atan2(y0 - y1, f.L);
    }
    else if (p.onLip) { const f = p.onLip, sx = Math.sin(f.hd), cz = Math.cos(f.hd), h0 = sampleH(f.x - sx * 0.6, f.z - cz * 0.6), h1 = sampleH(f.x - sx * 2.6, f.z - cz * 2.6); p.x = f.x - sx * 0.6; p.z = f.z - cz * 0.6; p.rot = f.hd; y = h0 + 0.02; p.pitch = -Math.atan((h0 - h1) / 2); }
    else if (p.roofOf != null) y = sampleH(p.x, p.z) + p.roofOf;
    else if (p.rideOn) {
      const ro = p.rideOn, sx = Math.sin(p.rot), cz = Math.cos(p.rot);
      obj.position.set(0, 0, 0); obj.rotation.set(0, 0, 0); obj.updateMatrixWorld(true); _box.setFromObject(obj);
      const top = _box.max.y, z0 = _box.min.z, z1 = _box.max.z, L = z1 - z0;
      const g = (sampleH(p.x, p.z) - sampleH(p.x + sx * L, p.z + cz * L)) / L, a = Math.atan(Math.max(0, g) * ro.k);
      p.x -= sx * z0 * Math.cos(a); p.z -= cz * z0 * Math.cos(a); p.pitch = a;
      y = sampleH(p.x + sx * z0, p.z + cz * z0) + ro.h0 - (top * Math.cos(a) - z0 * Math.sin(a));
      p._ride = { top, z0, z1 };
    }
    else if (p.damOf) { const f = p.damOf; p.x = f.x + Math.sin(f.hd) * 3; p.z = f.z + Math.cos(f.hd) * 3; y = f.lipY - 1; }
    else if (p.pad) y = sampleH(p.x, p.z);
    else {
      const r = Math.min(3, (p.clear || 2) * 0.5); y = Math.min(y, sampleH(p.x + r, p.z), sampleH(p.x - r, p.z), sampleH(p.x, p.z + r), sampleH(p.x, p.z - r));
    }
    obj.position.set(p.x, y + (p.dy || 0), p.z);
    obj.rotation.y = p.rot;
    if (p.pitch) obj.rotation.set(p.pitch, p.rot, 0, 'YXZ');
    if (p.log) { obj.rotation.set(0, p.rot, Math.PI / 2, 'YXZ'); obj.position.y += 0.5; }
    if (p.track) { const [x0, z0, x1, z1] = p.track, a = sampleH(x0, z0), b = sampleH(x1, z1), L = hyp(x1 - x0, z1 - z0); obj.position.y = (a + b) / 2; obj.rotation.set(-Math.atan2(b - a, L), p.rot, 0, 'YXZ'); }
    obj.updateMatrixWorld(true);
    if (p._ride) { const { top, z0, z1 } = p._ride, A = xf(obj.matrixWorld, 0, top + 0.03, z0 + 0.4), a = [r1(A.x), +A.y.toFixed(2), r1(A.z)], B = xf(obj.matrixWorld, 0, top + 0.03, z1 - 0.3); RAILS.push({ a, b: [r1(B.x), +B.y.toFixed(2), r1(B.z)], type: 'course_box', name: p.type === 'bus' ? 'Bus Roof' : p.type === 'car' ? 'Car Roof' : 'Container' }); }
    if (p.stackOf > 1) { _box.setFromObject(obj); const top = obj.clone(); top.position.y += _box.max.y - _box.min.y - 0.25; top.rotation.y += 0.06; top.updateMatrixWorld(true); merger.add(top, tierOf(p.type)); }
    harvest(obj, { type: p.type, noCollide: p.noCollide || p.arch || p.damOf || p.type === 'banner_arch' || p.type === 'string_lights' || /kicker_deco/.test(p.type) });
    if (p.arch) {
      const ud = obj.userData; let got = 0;
      if (ud.colliders) for (const c of ud.colliders) { if (Math.abs(c.x || 0) < 5) continue; const w = xf(obj.matrixWorld, c.x || 0, 0, c.z || 0); addCollider(w.x, w.z, (c.r || 1) * obj.scale.x, y, (c.h || 5) * obj.scale.x, 'rock_arch'); got++; }
      if (!got) { const s = obj.scale.x * ((p.opts && p.opts.scale) || 1); for (const sd of [-1, 1]) addCollider(p.x + Math.cos(p.rot) * sd * 13 * s, p.z - Math.sin(p.rot) * sd * 13 * s, 3 * s, y, 14, 'rock_arch'); }
    }
    if (p.damOf) { const f = p.damOf, W = (p.opts.width || 140) / 2, g0 = p.opts.gap / 2; for (const sd of [-1, 1]) for (let x = g0 + 4; x < W; x += 8) addCollider(p.x + Math.cos(f.hd) * sd * x, p.z - Math.sin(f.hd) * sd * x, 4.5, y - 30, 32, 'dam'); }
    if (/^(flag|lawn_inflatable|checkpoint_gate|picket_fence|fence)$/.test(p.type)) delete obj.userData.animate;
    harvestLights(obj, p);
    if (p.beacon) { obj.updateMatrixWorld(true); let bp; if (obj.userData.beacon) { const b = obj.userData.beacon; const w = xf(obj.matrixWorld, b[0], b[1], b[2]); bp = { x: w.x, y: w.y, z: w.z }; } else { _box.setFromObject(obj); bp = { x: p.x, y: _box.max.y + 1.5, z: p.z }; } BEACONS.push({ x: bp.x, y: bp.y, z: bp.z, color: p.beacon }); LIGHTS.push({ x: r1(bp.x), y: r1(bp.y), z: r1(bp.z), color: p.beacon, r: 30, kind: 'beacon' }); }
    if (obj.userData.hub) { const hb = obj.userData.hub, w = xf(obj.matrixWorld, hb[0], hb[1], hb[2]); ROTORS.push({ p: new THREE.Vector3(w.x, w.y, w.z), rot: p.rot }); }
    if (p.landmark) { _box.setFromObject(obj); LANDMARKS.push({ name: p.landmark, type: p.type, x: r1(p.x), z: r1(p.z), y: r1(y), top: r1(_box.max.y) }); }
    if (p.landmark || LANDMARK_PH[p.type]) lmMerger.add(obj); else merger.add(obj, tierOf(p.type), p.type + '|' + ((p.opts && p.opts.variant) || 0) + '|' + ((p.opts && p.opts.scale) || 1));
    counts[p.type] = (counts[p.type] || 0) + 1;
  }
  // floodlights over the big arenas (ground light pools at night)
  for (const [a, r] of [[2, 3196], [19, 2100], [-6, 2680], [140, 2140], [96, 2860], [186, 1480], [-15, 1120], [47, 1396], [5, 1300], [252, 2240], [119, 2600]]) { const [x, z] = pol(a, r); LIGHTS.push({ x: r1(x), y: r1(sampleH(x, z) + 14), z: r1(z), color: '#FFF1C8', r: 46, kind: 'flood' }); }
  // event gates
  const gatePts = [];
  const placeGate = (type, x, z, hd, opts) => { if (gatePts.some(g => g.type === type && hyp(g.x - x, g.z - z) < 30)) return; gatePts.push({ type, x, z }); const o = buildProp(type, opts); if (type === 'checkpoint_gate') delete o.userData.animate; o.position.set(x, sampleH(x, z), z); o.rotation.y = hd; o.updateMatrixWorld(true); harvest(o, { type, noCollide: true }); harvestLights(o, { type }); merger.add(o, 'small'); counts[type] = (counts[type] || 0) + 1; };
  for (const ev of EVENTS) {
    const tr = PATHS[ev.trail];
    const startW = tr ? pathAt(tr, nearestS(tr, ev.start.x, ev.start.z).s).w : 20;
    const sh0 = ev.start.heading || 0; // polish: gate stands 7 m ahead of the start line, so the riders (and the chase camera) start behind it, not inside it
    placeGate('start_gate', ev.start.x + Math.sin(sh0) * 7, ev.start.z + Math.cos(sh0) * 7, ev.start.heading, { text: ev.name.toUpperCase(), length: Math.round(clamp(startW * 0.8, 10, 30)) });
    const fq = tr ? pathAt(tr, nearestS(tr, ev.finish.x, ev.finish.z).s) : { hd: 0 };
    placeGate('finish_gate', ev.finish.x, ev.finish.z, fq.hd, { text: 'FINISH', length: Math.round(clamp(ev.finish.r * 1.3, 16, 46)) });
    if (ev.type === 'slalom' && ev.gates) for (const g of ev.gates) placeGate('checkpoint_gate', g.x, g.z, g.heading, { length: 11, variant: g.side > 0 ? 0 : 1, text: 'SLALOM' });
  }
  MAP.stats.courseRails = buildCourseRails(merger); MAP.stats.markerChunks = buildMarkers(merger); MAP.stats.markers = MARKERS.length; MAP.stats.kickerSides = buildKickerSides(merger);
  for (const L of LANDMARKS_LATE) LANDMARKS.push({ name: L.name, type: L.type, x: r1(L.x), z: r1(L.z), y: r1(sampleH(L.x, L.z)) });
  MAP.stats.propsMs = Math.round(performance.now() - tP);
  prog(0.75, 'Planting Pinecrest Woods');
  const tI = performance.now();
  const inst = buildInstanced(root);
  MAP.stats.instMs = Math.round(performance.now() - tI);
  prog(0.85, 'Stringing the gondola');
  for (const gd of GONDOLAS) buildGondola(root, merger, gd);
  buildTrain(root);
  buildRotors(root);
  buildBeacons(root);
  const merged = merger.flush(root) + lmMerger.flush(root);
  const live = new Set();
  root.traverse(o => { if (o.userData && o.userData.animate) o.traverse(c => live.add(c)); });
  root.traverse(o => { if (o === root || live.has(o)) return; o.updateMatrix(); o.matrixAutoUpdate = false; });
  root.updateMatrixWorld(true);
  // self-driving LOD + animation (MAP.update(t, camera) does the same if the game calls it)
  const ticker = new THREE.Mesh(new THREE.BufferGeometry(), new THREE.MeshBasicMaterial({ visible: true }));
  ticker.geometry.setAttribute('position', new THREE.Float32BufferAttribute([0, -9999, 0, 0, -9999, 0, 0, -9999, 0], 3));
  ticker.frustumCulled = false; ticker.name = 'MAP.ticker'; ticker.renderOrder = -1e9;
  let lastT = -1; ticker.onBeforeRender = (r, sc, cam) => { if (cam && cam.isPerspectiveCamera) { const e = cam.matrixWorld.elements; updateLod(cam.position.x, cam.position.z, false, -e[8], -e[10]); updateTerrainLod(cam.position.x, cam.position.z, 1); } const t = performance.now() / 1000; if (t - lastT > 0.012) { lastT = t; for (const a of ANIM) a(t); } };
  root.add(ticker);
  updateTerrainLod(0, 0, 999); updateLod(0, 0, true);
  if (ART && ART.isNight) setNight(true);
  MAP.stats.buildMs = Math.round(performance.now() - t0);
  MAP.stats.terrainVerts = tv; MAP.stats.terrainChunks = TCHUNKS.length; MAP.stats.terrainGroups = TGROUPS.length; MAP.stats.propDrawables = merged; MAP.stats.instancedDraws = inst.draws; MAP.stats.instances = inst.inst;
  MAP.stats.props = counts; MAP.stats.colliders = COLLIDERS.length; MAP.stats.rails = RAILS.length; MAP.stats.lights = LIGHTS.length; MAP.stats.placeholders = [...USED_PH];
  MAP.stats.megas = SETPIECES.filter(f => f.t === 'mega').map(f => ({ name: f.name, lipH: f.Hk, gap: f.G, lipAngle: f.lipAngle, landSlope: +f.sL.toFixed(2), landLen: f.LL, approachGrade: +f.gA.toFixed(2), maxDev: f.maxDev, lipY: Math.round(f.lipY), x: Math.round(f.x), z: Math.round(f.z), designSpeed: f.designSpeed, airTime: f.airTime, peakOver: f.peakOver, flights: f.flights }));
  prog(1, 'Ready');
  return root;
}

// ------------------------------------------------------------------ round illustrated map (gondola / drop-in screen)
const MM_CACHE = new Map(); const MM_EXT = 3880 + UP;
function mmGeom(w, h) { const R = Math.min(w, h) / 2 * 0.9; return { cx: w / 2, cy: h / 2 + (h > w * 1.3 ? h * 0.02 : 0), R, k: R / MM_EXT }; }
function toMinimap(x, z, w, h) { const g = mmGeom(w, h); return [g.cx + x * g.k, g.cy + z * g.k]; }
function hexRGB(h) { const n = parseInt(h.slice(1), 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; }
function mmIcon(g, kind, s) {
  g.lineWidth = 1.3; g.strokeStyle = '#2B1B17'; g.lineJoin = 'round';
  const tri = (fill, pts) => { g.fillStyle = fill; g.beginPath(); pts.forEach(([x, y], i) => i ? g.lineTo(x * s, y * s) : g.moveTo(x * s, y * s)); g.closePath(); g.fill(); g.stroke(); };
  const circ = (fill, x, y, r) => { g.fillStyle = fill; g.beginPath(); g.arc(x * s, y * s, r * s, 0, 7); g.fill(); g.stroke(); };
  switch (kind) {
    case 'radar_dish': g.fillStyle = '#D8C6A3'; g.fillRect(-1 * s, -2 * s, 2 * s, 8 * s); g.strokeRect(-1 * s, -2 * s, 2 * s, 8 * s); g.fillStyle = '#FFFFFF'; g.beginPath(); g.ellipse(0, -4 * s, 7 * s, 4 * s, -0.5, 0, Math.PI); g.closePath(); g.fill(); g.stroke(); circ('#E8413C', 3, -9, 1.3); break;
    case 'observatory': g.fillStyle = '#D8C6A3'; g.fillRect(-6 * s, -1 * s, 12 * s, 6 * s); g.strokeRect(-6 * s, -1 * s, 12 * s, 6 * s); g.fillStyle = '#E9EEF5'; g.beginPath(); g.arc(0, -1 * s, 6 * s, Math.PI, 0); g.fill(); g.stroke(); g.fillStyle = '#2B1B17'; g.fillRect(-1 * s, -7 * s, 2 * s, 5 * s); break;
    case 'radio_tower': tri('#C8372D', [[0, -13], [4, 6], [-4, 6]]); g.beginPath(); g.moveTo(-2.6 * s, 0); g.lineTo(2.6 * s, 0); g.moveTo(-1.4 * s, -6 * s); g.lineTo(1.4 * s, -6 * s); g.stroke(); circ('#FF5040', 0, -14, 1.4); break;
    case 'ferris_wheel': g.beginPath(); g.moveTo(-5 * s, 8 * s); g.lineTo(0, 0); g.lineTo(5 * s, 8 * s); g.stroke(); circ('rgba(255,255,255,0)', 0, -1, 7); for (let i = 0; i < 8; i++) { const a = i / 8 * 6.28; circ(['#C8372D', '#F2C230', '#3E7CC4', '#2F6B4F'][i % 4], Math.cos(a) * 7, -1 + Math.sin(a) * 7, 1.6); } break;
    case 'dam': g.fillStyle = '#C9C2B4'; g.fillRect(-9 * s, -3 * s, 18 * s, 6 * s); g.strokeRect(-9 * s, -3 * s, 18 * s, 6 * s); g.fillStyle = '#BFE6F2'; g.fillRect(-2.5 * s, -3 * s, 5 * s, 6 * s); g.strokeRect(-2.5 * s, -3 * s, 5 * s, 6 * s); break;
    case 'blimp_wreck': g.save(); g.rotate(0.35); g.fillStyle = '#E8413C'; g.beginPath(); g.ellipse(0, 0, 11 * s, 4.5 * s, 0, 0, 7); g.fill(); g.stroke(); g.fillStyle = '#F2C230'; g.fillRect(-2 * s, -4.4 * s, 2.5 * s, 8.8 * s); tri('#3E7CC4', [[9, -1], [14, -6], [13, 0]]); g.restore(); break;
    case 'lighthouse': tri('#FFF8EC', [[-3, 7], [3, 7], [1.8, -7], [-1.8, -7]]); g.fillStyle = '#C8372D'; g.fillRect(-2.6 * s, 0, 5.2 * s, 3 * s); circ('#FFE08A', 0, -9, 2.4); break;
    case 'pine_snowy': tri('#2F6B4F', [[0, -13], [7, 6], [-7, 6]]); for (const [x, y, c] of [[-2, -2, '#E8413C'], [2, 1, '#F2C230'], [0, -7, '#3E7CC4'], [-3, 3, '#F2C230']]) circ(c, x, y, 1.2); circ('#F2C230', 0, -14, 1.8); break;
    case 'ice_sculpture': tri('#BFE6F2', [[0, -10], [5, 0], [0, 9], [-5, 0]]); circ('#E8413C', 0, -3, 1.3); break;
    case 'church_bigtop': g.fillStyle = '#FFF8EC'; g.fillRect(-5 * s, -2 * s, 10 * s, 7 * s); g.strokeRect(-5 * s, -2 * s, 10 * s, 7 * s); tri('#C8372D', [[-6.5, -2], [0, -8], [6.5, -2]]); g.fillStyle = '#E3A93B'; g.fillRect(-1 * s, -14 * s, 2 * s, 7 * s); g.strokeRect(-1 * s, -14 * s, 2 * s, 7 * s); break;
    case 'wind_turbine': g.fillStyle = '#FFFFFF'; g.fillRect(-0.8 * s, -9 * s, 1.6 * s, 15 * s); g.strokeRect(-0.8 * s, -9 * s, 1.6 * s, 15 * s); for (let k = 0; k < 3; k++) { const a = k * 2.094 - 1.2; g.beginPath(); g.moveTo(0, -9 * s); g.lineTo(Math.cos(a) * 8 * s, -9 * s + Math.sin(a) * 8 * s); g.lineWidth = 2 * s; g.strokeStyle = '#2B1B17'; g.stroke(); } circ('#C8372D', 0, -9, 1.4); break;
    case 'water_tower': g.fillStyle = '#8A5A3B'; g.fillRect(-4 * s, -8 * s, 8 * s, 7 * s); g.strokeRect(-4 * s, -8 * s, 8 * s, 7 * s); g.beginPath(); g.moveTo(-3 * s, -1 * s); g.lineTo(-4 * s, 6 * s); g.moveTo(3 * s, -1 * s); g.lineTo(4 * s, 6 * s); g.stroke(); break;
    case 'cabin_log': g.fillStyle = '#8A5A3B'; g.fillRect(-5 * s, -2 * s, 10 * s, 6 * s); g.strokeRect(-5 * s, -2 * s, 10 * s, 6 * s); tri('#FFFFFF', [[-6.5, -2], [0, -7], [6.5, -2]]); break;
    case 'lodge': g.fillStyle = '#8A5A3B'; g.fillRect(-7 * s, -2 * s, 14 * s, 7 * s); g.strokeRect(-7 * s, -2 * s, 14 * s, 7 * s); tri('#C8372D', [[-9, -2], [0, -9], [9, -2]]); break;
    case 'mega': g.fillStyle = '#F2C230'; g.beginPath(); for (let i = 0; i < 10; i++) { const r = i % 2 ? 3 : 7.5, a = i * Math.PI / 5 - Math.PI / 2; g.lineTo(Math.cos(a) * r * s, Math.sin(a) * r * s); } g.closePath(); g.fill(); g.stroke(); break;
    case 'pipe': g.fillStyle = '#FFF8EC'; g.fillRect(-3.5 * s, -12 * s, 7 * s, 24 * s); g.strokeRect(-3.5 * s, -12 * s, 7 * s, 24 * s); g.beginPath(); g.moveTo(0, -10 * s); g.lineTo(0, 10 * s); g.stroke(); break;
    case 'peak': tri('#FFFFFF', [[0, -11], [10, 6], [-10, 6]]); tri('#A9BCD8', [[0, -11], [10, 6], [3, 6]]); g.fillStyle = '#C8372D'; g.fillRect(0, -19 * s, 6 * s, 4 * s); g.beginPath(); g.moveTo(0, -11 * s); g.lineTo(0, -19 * s); g.stroke(); break;
    case 'flag': g.fillStyle = '#FFF8EC'; g.fillRect(-1 * s, -10 * s, 1.6 * s, 13 * s); g.fillStyle = '#C8372D'; g.fillRect(0.6 * s, -10 * s, 8 * s, 5 * s); g.strokeRect(0.6 * s, -10 * s, 8 * s, 5 * s); break;
    case 'lake': g.fillStyle = '#BFE6F2'; g.beginPath(); g.ellipse(0, 0, 4 * s, 2 * s, 0, 0, 7); g.fill(); break;
    case 'secret': circ('#F2C230', 0, 0, 6); g.fillStyle = '#2B1B17'; g.font = 'bold ' + Math.round(9 * s) + 'px sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText('?', 0, 0.5 * s); break;
    default: circ('#F2C230', 0, 0, 3);
  }
}
function renderMinimapBase(w, h) {
  if (!READY) gen();
  const cv = document.createElement('canvas'); cv.width = w; cv.height = h; const g = cv.getContext('2d');
  const { cx, cy, R, k } = mmGeom(w, h), s = Math.max(0.7, R / 175);
  // paper
  g.fillStyle = '#F3EAD8'; g.fillRect(0, 0, w, h);
  for (let i = 0; i < 900; i++) { const x = hash2(i, 1, 9) * w, y = hash2(i, 2, 9) * h; g.fillStyle = hash2(i, 3, 9) > 0.5 ? 'rgba(43,27,23,0.05)' : 'rgba(255,255,255,0.35)'; g.fillRect(x, y, 2, 2); }
  // the far ring of peaks drawn round the rim like a cartographer's border
  for (let i = 0; i < 64; i++) {
    const a = i / 64 * Math.PI * 2 + hash2(i, 4, 9) * 0.05, rr = R * (1.02 + hash2(i, 5, 9) * 0.03), ph = (9 + hash2(i, 6, 9) * 14) * s, pw = (8 + hash2(i, 7, 9) * 6) * s;
    const px = cx + Math.sin(a) * rr, py = cy + Math.cos(a) * rr, ux = Math.sin(a), uy = Math.cos(a), tx = uy, ty = -ux;
    g.fillStyle = '#E9EEF5'; g.strokeStyle = '#2B1B17'; g.lineWidth = 1.1;
    g.beginPath(); g.moveTo(px - tx * pw, py - ty * pw); g.lineTo(px + ux * ph, py + uy * ph); g.lineTo(px + tx * pw, py + ty * pw); g.closePath(); g.fill(); g.stroke();
    g.fillStyle = '#9DB2D6'; g.beginPath(); g.moveTo(px + ux * ph, py + uy * ph); g.lineTo(px + tx * pw, py + ty * pw); g.lineTo(px + tx * pw * 0.2, py + ty * pw * 0.2); g.closePath(); g.fill();
  }
  // hill-shaded disc
  const x0 = Math.max(0, Math.floor(cx - R)), x1 = Math.min(w, Math.ceil(cx + R)), y0 = Math.max(0, Math.floor(cy - R)), y1 = Math.min(h, Math.ceil(cy + R));
  const img = g.getImageData(0, 0, w, h), D = img.data, inv = 1 / k;
  const S = { 0: [250, 251, 255], 1: [255, 255, 255], 2: [196, 232, 246], 3: [222, 150, 98], 4: [186, 172, 160], 5: [150, 100, 66], 6: [255, 253, 246] };
  const dcol = {}; for (const d of DISTRICTS) dcol[d.id] = hexRGB(d.color);
  const shade = [120, 140, 196], ink = [43, 27, 23], forest = [52, 104, 82];
  for (let py = y0; py < y1; py++) for (let px = x0; px < x1; px++) {
    const dx = px + 0.5 - cx, dy = py + 0.5 - cy, rr = hyp(dx, dy); if (rr > R) continue;
    const x = dx * inv, z = dy * inv, r = rr * inv - UP;
    const hh = sampleH(x, z), e = 1.5 * inv, gx = (sampleH(x + e, z) - sampleH(x - e, z)) / (2 * e), gz = (sampleH(x, z + e) - sampleH(x, z - e)) / (2 * e);
    const lit = clamp(0.62 + (gx * 0.55 + gz * 0.45) * 0.9 - hyp(gx, gz) * 0.12, 0, 1);
    const band = lit > 0.7 ? 1 : lit > 0.45 ? 0.8 : 0.6;
    let sid = SURF[cellIdx(x, z)]; if (sid === 255) sid = 0; const base = S[sid] || S[0];
    const d = districtAt(x, z), dc = d ? dcol[d.id] : base, tint = d && d.id !== 'summit' ? 0.13 : 0;
    const fz = r > 3300 ? ss(3300, 3520, r) * 0.75 : 0;
    const o = (py * w + px) * 4;
    for (let c = 0; c < 3; c++) { let v = lerp(base[c], dc[c], tint); v = lerp(v, forest[c], fz); D[o + c] = lerp(shade[c], v, band); }
    const step = 100, a0 = Math.floor(hh / step), b0 = Math.floor(sampleH(x + inv, z) / step), c0 = Math.floor(sampleH(x, z + inv) / step);
    if (a0 !== b0 || a0 !== c0) for (let c = 0; c < 3; c++) D[o + c] = lerp(D[o + c], ink[c], 0.16);
    D[o + 3] = 255;
  }
  g.putImageData(img, 0, 0);
  const T = (x, z) => [cx + x * k, cy + z * k];
  g.save(); g.beginPath(); g.arc(cx, cy, R, 0, 7); g.clip();
  // forests as little felt trees
  g.fillStyle = '#2F6B4F';
  for (let i = 0; i < SCATTER.length; i += 9) { const t = SCATTER[i]; if (!/pine/.test(t.type)) continue; const [px, py] = T(t.x, t.z); g.beginPath(); g.moveTo(px, py - 2.2 * s); g.lineTo(px - 1.5 * s, py + 1.2 * s); g.lineTo(px + 1.5 * s, py + 1.2 * s); g.fill(); }
  g.lineCap = 'round'; g.lineJoin = 'round';
  for (const id in ROADS) { const Rd = ROADS[id]; g.strokeStyle = '#8A7A6A'; g.lineWidth = Math.max(1.5, Rd.E[0][0] * k); g.beginPath(); for (let i = 0; i < Rd.n; i += 3) { const [px, py] = T(Rd.X[i], Rd.Z[i]); i ? g.lineTo(px, py) : g.moveTo(px, py); } g.stroke(); }
  for (const p of PROPS) { if (!/house|garage|lodge|station|stall|cabin_log|grandstand|tent/.test(p.type) || p.landmark) continue; const [px, py] = T(p.x, p.z), q = (/lodge|tent/.test(p.type) ? 2.6 : 1.5) * s; g.fillStyle = /tent/.test(p.type) ? '#E8413C' : /suburb|garage/.test(p.type) ? '#E58C76' : '#B8743F'; g.fillRect(px - q, py - q, q * 2, q * 2); }
  // trails: ink casing then colour; traverses dashed
  const line = Pth => { g.beginPath(); for (let i = 0; i < Pth.n; i += 2) { const [px, py] = T(Pth.X[i], Pth.Z[i]); i ? g.lineTo(px, py) : g.moveTo(px, py); } const [lx, ly] = T(Pth.X[Pth.n - 1], Pth.Z[Pth.n - 1]); g.lineTo(lx, ly); };
  for (const t of TRAIL_DEFS) {
    if (t.secret && !FOUND.has(t.id)) continue;
    const Pth = PATHS[t.id], lw = (t.id === 'main' || t.id === 'loop' ? 3.4 : t.cat ? 2.2 : 2.7) * s;
    g.setLineDash([]); g.strokeStyle = '#2B1B17'; g.lineWidth = lw + 2 * s; line(Pth); g.stroke();
    g.strokeStyle = t.color; g.lineWidth = lw; if (t.cat && !t.closed) g.setLineDash([4 * s, 3 * s]); else if (t.difficulty >= 3) g.setLineDash([6 * s, 2.5 * s]); line(Pth); g.stroke(); g.setLineDash([]);
  }
  // gondola
  for (const GD of GONDOLAS) {
    g.strokeStyle = '#2B1B17'; g.lineWidth = 1.2 * s; g.setLineDash([3 * s, 2 * s]); g.beginPath(); GD.stations.forEach(([x, z], i) => { const [px, py] = T(x, z); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); g.setLineDash([]);
    for (const [x, z] of GD.stations) { const [px, py] = T(x, z); g.fillStyle = '#4E8F8C'; g.beginPath(); g.arc(px, py, 2.6 * s, 0, 7); g.fill(); g.stroke(); }
  }
  { g.strokeStyle = '#8A5A3B'; g.lineWidth = 1.8 * s; g.setLineDash([2 * s, 2 * s]); g.beginPath(); TRAIN.pts.forEach(([x, z], i) => { const [px, py] = T(x, z); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); g.setLineDash([]); }
  g.restore();
  // rim ink
  g.strokeStyle = '#2B1B17'; g.lineWidth = 3 * s; g.beginPath(); g.arc(cx, cy, R, 0, 7); g.stroke();
  // landmark icons
  const icon = (x, z, kind, sc) => { const [px, py] = T(x, z); g.save(); g.translate(px, py); mmIcon(g, kind, s * (sc || 1)); g.restore(); };
  const seen = new Set();
  for (const L of LANDMARKS) { if (seen.has(L.type + (L.type === 'radar_dish' ? '' : L.name))) continue; seen.add(L.type + (L.type === 'radar_dish' ? '' : L.name)); if (L.type === 'snowman' || L.type === 'lawn_inflatable' || L.type === 'house_wood' || L.type === 'wind_turbine') continue; icon(L.x, L.z, L.type, L.type === 'radar_dish' ? 1.1 : 1); }
  for (const p of PROPS) if (p.type === 'radar_dish' && !p.landmark) icon(p.x, p.z, 'radar_dish', 0.7);
  for (const p of PROPS) if (p.type === 'wind_turbine') icon(p.x, p.z, 'wind_turbine', 0.75);
  for (const f of SETPIECES) if (f.t === 'mega') icon(f.x, f.z, 'mega', 0.85);
  for (const f of SETPIECES) if (f.t === 'pipe') { icon(f.x + Math.sin(f.hd) * f.len / 2, f.z + Math.cos(f.hd) * f.len / 2, 'pipe', 0.8); }
  for (const t of SECRET_DEFS) if (FOUND.has(t.id)) { const q = pathAt(PATHS[t.id], PATHS[t.id].len / 2); icon(q.x, q.z, 'secret', 1); }
  icon(0, 0, 'peak', 1.1); icon(...pol(2, 3200), 'flag', 1);
  // district labels
  g.textAlign = 'center'; g.textBaseline = 'middle';
  const fs = Math.max(8, Math.round(8.6 * s));
  g.font = `${fs}px 'Lilita One', 'Nunito', system-ui, sans-serif`;
  const LBL = { crown: [172, -20], mach: [163, 1560], bonk: [76, 2080], frostland: [300, 1500], boneyard: [204, 1480], aurora: [337, 1980], summit: [20, -480], cloudnine: [352, 1000], park: [-12, 1840], village: [62, 1120], glacier: [92, 560], canyon: [102, 2300], quarry: [124, 2900], array: [150, 1240], cliffs: [178, 2360], forest: [222, 1560], turbines: [256, 1000], suburb: [282, 2840], bowl: [326, 1400], lake: [328, 2860], base: [-10, 3520] };
  const LB = DISTRICTS.map(d => { const [lx, lz] = pol(...(LBL[d.id] || [d.az, (d.r0 + d.r1) / 2])), [px, py] = T(lx, lz); return { d, px, py, tw: g.measureText(d.name).width + 9 * s }; });
  // nudge overlapping names apart
  for (let it = 0; it < 80; it++) { let hit = false; for (let i = 0; i < LB.length; i++) for (let j = i + 1; j < LB.length; j++) { const A = LB[i], B = LB[j], ox = (A.tw + B.tw) / 2 + 3 * s - Math.abs(A.px - B.px), oy = fs + 9 * s - Math.abs(A.py - B.py); if (ox <= 0 || oy <= 0) continue; hit = true; if (oy < ox * 1.4) { const m = oy * 0.3 * (A.py < B.py ? -1 : 1); A.py += m; B.py -= m; } else { const m = ox * 0.3 * (A.px < B.px ? -1 : 1); A.px += m; B.px -= m; } } if (!hit) break; }
  for (const { d, px, py, tw } of LB) {
    g.save(); g.translate(px, py); g.rotate((hash2(d.x | 0, d.z | 0, 5) - 0.5) * 0.14);
    g.fillStyle = '#FFF8EC'; g.strokeStyle = '#2B1B17'; g.lineWidth = 1.5;
    const rh = fs + 5 * s; g.beginPath(); if (g.roundRect) g.roundRect(-tw / 2, -rh / 2, tw, rh, 3 * s); else g.rect(-tw / 2, -rh / 2, tw, rh); g.fill(); g.stroke();
    g.fillStyle = d.color; g.fillRect(-tw / 2 + 2, rh / 2 - 2.6 * s, tw - 4, 1.8 * s);
    g.fillStyle = '#2B1B17'; g.fillText(d.name, 0, 0.5); g.restore();
  }
  // title banner
  if (h > R * 2.15) {
    const ty = Math.max(24 * s, cy - R * 1.17 - 26 * s), tf = Math.round(20 * s);
    g.font = `${tf}px 'Lilita One', 'Nunito', system-ui, sans-serif`; const tw = g.measureText('THUNDERHEAD PEAK').width + 30 * s;
    g.save(); g.translate(w / 2, ty); g.rotate(-0.025); g.fillStyle = '#C8372D'; g.strokeStyle = '#2B1B17'; g.lineWidth = 2.5;
    g.beginPath(); g.moveTo(-tw / 2 - 12 * s, 0); g.lineTo(-tw / 2, -tf * 0.8); g.lineTo(tw / 2, -tf * 0.8); g.lineTo(tw / 2 + 12 * s, 0); g.lineTo(tw / 2, tf * 0.8); g.lineTo(-tw / 2, tf * 0.8); g.closePath(); g.fill(); g.stroke();
    g.fillStyle = '#FFF8EC'; g.fillText('THUNDERHEAD PEAK', 0, 1); g.restore();
  }
  return cv;
}
function minimap(ctx, w, h) {
  w = w | 0; h = h | 0; if (w < 2 || h < 2) return;
  const key = w + 'x' + h;
  let cv = MM_CACHE.get(key);
  if (!cv) { cv = renderMinimapBase(w, h); MM_CACHE.set(key, cv); }
  ctx.drawImage(cv, 0, 0, w, h);
}

// ------------------------------------------------------------------ export
const MAP = {
  build,
  bounds: { minX: MINX, maxX: MAXX, minZ: MINZ, maxZ: MAXZ },
  name: 'Thunderhead Peak', version: 8,
  center: { x: 0, z: 0 }, baseRadius: BASE_R, summit: { x: 0, z: 0, y: 2446 }, playRadius: 3720 + UP,
  height, normal, surface,
  districts: DISTRICTS, districtAt,
  get spawns() { if (!READY) gen(); return SPAWNS; },
  get secrets() { if (!READY) gen(); return SECRETS; },
  setFound(ids) { FOUND.clear(); for (const i of ids || []) FOUND.add(i); MM_CACHE.clear(); },
  get secretTrails() { if (!READY) gen(); return SECRET_DEFS.map(d => trailOut(TRAIL_DEFS.find(t => t.id === d.id))); },
  get trails() { if (!READY) gen(); return TRAILS_OUT; },
  get events() { if (!READY) gen(); return EVENTS; },
  get rings() { if (!READY) gen(); return RINGS; },
  get boostPads() { if (!READY) gen(); return BOOSTS; },
  get lights() { return LIGHTS; },
  get landmarks() { return LANDMARKS; },
  colliders: COLLIDERS, rails: RAILS, nearColliders,
  minimap, toMinimap,
  setNight, isNight: false,
  roads: ROAD_DEFS.map(r => ({ id: r.id, name: r.name, width: r.width, points: r.xz.map(p => [+p[0].toFixed(1), +p[1].toFixed(1)]) })),
  decks: DECKS,
  update(t, camera) { for (const a of ANIM) a(t); if (camera) { const e = camera.matrixWorld.elements; updateLod(camera.position.x, camera.position.z, false, -e[8], -e[10]); updateTerrainLod(camera.position.x, camera.position.z, 1); } },
  prepareAt(x, z) { updateLod(x, z, true); updateTerrainLod(x, z, 99); },
  updateLod: (x, z) => { updateLod(x, z, true); updateTerrainLod(x, z, 99); },
  setLodDistance(d, propFar, fineR, midR, lowR) { if (d) LOD_NEAR = d; if (propFar) PROP_FAR = propFar; if (fineR) FINE_R = fineR; if (midR) MID_R = midR; if (lowR) LOW_R = lowR; updateLod(_lodPos.x, _lodPos.z, true); },
  setPieces: () => SETPIECES.map(f => { let x = f.x, z = f.z, hd = f.hd || 0; if (x == null && f.a) { x = (f.a[0] + f.b[0]) / 2; z = (f.a[1] + f.b[1]) / 2; } else if (x == null && f.trail) { const q = pathAt(PATHS[f.trail], f.s != null ? f.s : (f.s0 + f.s1) / 2); x = q.x; z = q.z; hd = q.hd; } return { type: f.t, name: f.name, x, z, heading: hd, H: f.H || f.Hk || f.drop || 0, gap: f.G || f.gap || 0, lipY: f.lipY, width: f.w, trail: f.trail, hip: f.hip, tunnel: !!f.tunnel }; }),
  courses: () => { if (!READY) gen(); const out = {}; for (const id in COURSE_LOG) out[id] = { hits: COURSE_LOG[id].slice(), sections: COURSE_SECTIONS.filter(s => s.trail === id) }; return out; },
  courseSections: () => COURSE_SECTIONS,
  _occ: id => { const w = []; trailOcc(id, w); return w; },
  // designSpeed (m/s) = take-off speed that lands ~12 m past the knuckle; airTime (s) and peakOver (m, highest point above the
  // ground below) are for that speed at gravity = designGravity. flights = the same check at 16-25 m/s.
  megaKickers: () => SETPIECES.filter(f => f.t === 'mega').map(f => ({ name: f.name, x: +f.x.toFixed(1), z: +f.z.toFixed(1), heading: +f.hd.toFixed(3), lipY: +f.lipY.toFixed(1), lipHeight: f.Hk, lipAngle: f.lipAngle, gap: f.G, knuckleY: +f._P[clamp(Math.round(f.G + f.A), 0, f._n - 1)].toFixed(1), landSlope: +f.sL.toFixed(2), landLength: f.LL, approachGrade: +f.gA.toFixed(2), width: f.w, trail: f.trail, designSpeed: f.designSpeed, designGravity: MEGA_G, airTime: f.airTime, peakOver: f.peakOver, flights: f.flights })),
  gondola: GONDOLA, gondolas: GONDOLAS,
  surfaceNames: ['snow', 'powder', 'ice', 'dirt', 'road', 'wood', 'groomed'],
  cell: CELL,
  stats: {},
};
window.MAP = MAP;
})();
