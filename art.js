/* Peak Tour - art.js  (v13: textured, physically lit look on the v6 arcade resort mountain: board / ski / sled riders)
   Look: punchy, saturated, high-contrast arcade-snowboard daylight (white snow, cobalt shadows, deep blue sky,
   blue aerial perspective) on toon-banded cartoon props and riders with confident ink outlines.
   Real shadow map around the focus point, rim-lit riders, snow sparkles, spray / powder / trick-trail juice,
   and a full night mode (stars, moon, moonlit snow, glowing windows + light halos and ground pools).
   Plain script, global THREE r128 + THREE.BufferGeometryUtils. Exposes window.ART only. */
(() => {
'use strict';
const T = THREE;

/* ------------------------------------------------------------------ palette */
const PAL = {
  snow: '#FAFCFF', snowShadow: '#8FA6EC', deepShadow: '#5D6CCB', ink: '#221A33',
  skyTop: '#0F47B8', skyMid: '#2F80E3', horizon: '#AFD6FF', cloud: '#FFFFFF', cloudShade: '#BCCBF2',
  red: '#E0322A', green: '#1B7A50', pine: '#2A8A5C', gold: '#F6B623', wood: '#9C5E34', ginger: '#CC7638',
  mustard: '#EFB420', avocado: '#9BB23A', salmon: '#F7866A', teal: '#16A3A0', beige: '#E8D4A8',
  nose: '#F22E2A', yellow: '#FFD12A', blue: '#2F78EA',
  skin1: '#F6C9A0', skin2: '#CC8A5C', skin3: '#8A5232', cheek: '#F27E8C', white: '#FFFFFF',
  ice1: '#B6EBFF', ice2: '#52B6F0', ice3: '#FFFFFF', warm1: '#F27A30', warm2: '#D24A26', warm3: '#FFB24A',
  // extra working colours
  cream: '#FFF3DC', icing: '#FFFFFF', rock: '#6E6478', rock2: '#8C8296', rock3: '#4E4760', dirt: '#8E5534',
  slush: '#C99A72', road: '#57536A', darkwood: '#5A3420', bark: '#6A3F26', mint: '#7FE0BC', cocoa: '#5C2F1E',
  tire: '#2E2633', metal: '#8F96AE', glass: '#8FC6EE', night: '#272347', plum: '#7A3E78', peach: '#FFB48A',
  cherry: '#B21F2E', lilac: '#A898E0', fogc: '#A9CDF2', steel: '#C9D2E6', concrete: '#B9B6C4', neon: '#FF3FA4',
  purple: '#6A4BD8', lime: '#B6E43A', orange: '#FF8A1E', navy: '#1D2E6E'
};
const _colCache = {};
function col(k) {
  if (k && k.isColor) return k;
  const key = typeof k === 'number' ? '#' + k.toString(16).padStart(6, '0') : (PAL[k] || k);
  return _colCache[key] || (_colCache[key] = new T.Color(key));
}

/* ------------------------------------------------------------------ seeded randomness */
function rng(seed) {
  let a = (seed >>> 0) || 0x9e3779b9;
  return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
function hashStr(s) { let h = 2166136261; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); } return h >>> 0; }
function hash3(x, y, z) { let h = Math.imul(x | 0, 374761393) + Math.imul(y | 0, 668265263) + Math.imul(z | 0, 2147483647); h = Math.imul(h ^ (h >>> 13), 1274126177); return ((h ^ (h >>> 16)) >>> 0) / 4294967296; }
function vnoise3(x, y, z) {
  const xi = Math.floor(x), yi = Math.floor(y), zi = Math.floor(z);
  let xf = x - xi, yf = y - yi, zf = z - zi;
  xf = xf * xf * (3 - 2 * xf); yf = yf * yf * (3 - 2 * yf); zf = zf * zf * (3 - 2 * zf);
  const l = (a, b, t) => a + (b - a) * t;
  return l(l(l(hash3(xi, yi, zi), hash3(xi + 1, yi, zi), xf), l(hash3(xi, yi + 1, zi), hash3(xi + 1, yi + 1, zi), xf), yf),
           l(l(hash3(xi, yi, zi + 1), hash3(xi + 1, yi, zi + 1), xf), l(hash3(xi, yi + 1, zi + 1), hash3(xi + 1, yi + 1, zi + 1), xf), yf), zf);
}
function vnoise2(x, z) { return vnoise3(x, 0.37, z); }

/* ------------------------------------------------------------------ shared noise texture (RGBA tileable)
   R: soft blotches, G: medium mottling, B: fine grain, A: band-wobble noise */
function makeNoiseTex() {
  const N = 256, out = new Uint8Array(N * N * 4);
  const chan = (seed, periods, weights) => {
    const r = rng(seed), res = new Float32Array(N * N);
    periods.forEach((p, oi) => {
      const lat = new Float32Array(p * p); for (let i = 0; i < p * p; i++) lat[i] = r();
      const w = weights[oi], s = p / N;
      for (let y = 0; y < N; y++) {
        const fy = y * s, iy = Math.floor(fy); let ty = fy - iy; ty = ty * ty * (3 - 2 * ty);
        const y0 = (iy % p) * p, y1 = ((iy + 1) % p) * p;
        for (let x = 0; x < N; x++) {
          const fx = x * s, ix = Math.floor(fx); let tx = fx - ix; tx = tx * tx * (3 - 2 * tx);
          const x0 = ix % p, x1 = (ix + 1) % p;
          const a = lat[y0 + x0] + (lat[y0 + x1] - lat[y0 + x0]) * tx, b = lat[y1 + x0] + (lat[y1 + x1] - lat[y1 + x0]) * tx;
          res[y * N + x] += w * (a + (b - a) * ty);
        }
      }
    });
    let mn = 1e9, mx = -1e9; for (let i = 0; i < res.length; i++) { mn = Math.min(mn, res[i]); mx = Math.max(mx, res[i]); }
    for (let i = 0; i < res.length; i++) res[i] = (res[i] - mn) / (mx - mn);
    return res;
  };
  const R = chan(11, [4, 8, 16, 32], [0.45, 0.3, 0.17, 0.08]);
  const G = chan(23, [8, 16, 32, 64], [0.4, 0.3, 0.2, 0.1]);
  const B = chan(37, [64, 128, 256, 256], [0.2, 0.3, 0.3, 0.2]);
  const A = chan(51, [4, 8, 16], [0.55, 0.3, 0.15]);
  for (let i = 0; i < N * N; i++) { out[i * 4] = R[i] * 255; out[i * 4 + 1] = G[i] * 255; out[i * 4 + 2] = B[i] * 255; out[i * 4 + 3] = A[i] * 255; }
  const t = new T.DataTexture(out, N, N, T.RGBAFormat);
  t.wrapS = t.wrapT = T.RepeatWrapping; t.magFilter = T.LinearFilter; t.minFilter = T.LinearMipmapLinearFilter;
  t.generateMipmaps = true; t.needsUpdate = true;
  return t;
}
const noiseTex = makeNoiseTex();

/* ------------------------------------------------------------------ v13 material detail: tileable surface textures, built once at boot.
   One texture array, 6 layers. RG = tangent-space normal, B = colour / height variation (0.5 = neutral), A = roughness.
   0 coursed stone wall, 1 broken rock, 2 wood planks, 3 painted / bare metal panel, 4 snow crust, 5 weave / moss / needles */
const HAS_GL2 = (() => { try { return !!document.createElement('canvas').getContext('webgl2'); } catch (e) { return false; } })();
const DN = 256;
function makeDetailTex() {
  const N = DN, L = 6, out = new Uint8Array(N * N * 4 * L), nz = noiseTex.image.data;
  const W = v => ((v % N) + N) % N;
  const nx = (x, y, c) => nz[(W(y | 0) * N + W(x | 0)) * 4 + c] / 255;   // both tile at N = 256
  const h = new Float32Array(N * N), alb = new Float32Array(N * N), rgh = new Float32Array(N * N);
  const flush = (l, k) => { for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
    const i = y * N + x, o = (l * N * N + i) * 4;
    const dx = (h[y * N + W(x + 1)] - h[y * N + W(x - 1)]) * k, dy = (h[W(y + 1) * N + x] - h[W(y - 1) * N + x]) * k, q = 1 / Math.sqrt(1 + dx * dx + dy * dy);
    out[o] = (-dx * q * 0.5 + 0.5) * 255; out[o + 1] = (-dy * q * 0.5 + 0.5) * 255;
    out[o + 2] = Math.max(0, Math.min(255, alb[i] * 255)); out[o + 3] = Math.max(0, Math.min(255, rgh[i] * 255)); } };
  const sm = (a, b, v) => { v = Math.max(0, Math.min(1, (v - a) / (b - a))); return v * v * (3 - 2 * v); };
  // 0 stone wall: 8 courses, staggered blocks of uneven length, rounded faces, recessed mortar, chips
  { const r = rng(91), rows = 8, rh = N / rows, cuts = [];
    for (let i = 0; i < rows; i++) { const n = 3 + (r() * 3 | 0), c = []; let off = r() * N; for (let k = 0; k < n; k++) c.push(W(off + (k + (r() - 0.5) * 0.45) * N / n)); c.sort((a, b) => a - b); cuts.push(c.map(v => [v, r()])); }
    for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
      const i = y * N + x, wob = (nx(x, y, 1) - 0.5) * 7, yy = W(y + wob), row = Math.min(rows - 1, yy / rh | 0), fy = yy - row * rh, c = cuts[row], xx = W(x + (nx(x + 90, y, 1) - 0.5) * 7);
      let a = c.length - 1; for (let k = 0; k < c.length; k++) if (xx >= c[k][0]) a = k; if (xx < c[0][0]) a = c.length - 1;
      const x0 = c[a][0], x1 = c[(a + 1) % c.length][0], dl = W(xx - x0), dr = W(x1 - xx), e = Math.min(dl, dr, fy, rh - fy), f = sm(0.6, 5, e), id = c[a][1];
      const pit = sm(0.62, 0.8, nx(x * 2, y * 2, 1)), gr = nx(x, y, 2);
      h[i] = f * (0.75 + 0.25 * id) + gr * 0.09 - pit * 0.12 * f; alb[i] = (0.3 + 0.2 * id + 0.12 * nx(x, y, 0) + (gr - 0.5) * 0.14 - pit * 0.08) * (0.45 + 0.55 * f) + 0.06; rgh[i] = 0.95 - 0.2 * f * id; }
    flush(0, 3.2); }
  // 1 broken rock: ridged noise with sharp fracture lines and strata
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = y * N + x, a = nx(x, y, 0), b = nx(x + 40, y + 90, 1), g = nx(x, y, 2);
    const c = nx(x * 2 + 31, y * 2 + 7, 0), d = nx(x * 3 - y, y * 2 + x, 1), r1 = 1 - Math.abs(a * 2 - 1), r2 = 1 - Math.abs(c * 2 - 1);
    const st = ((y * 3 + a * 34 + d * 16) / 64) % 1, ed = sm(0, 0.35, st) * (1 - st * 0.7);   // tilted strata, worn round
    h[i] = r1 * 0.55 + r2 * 0.28 + ed * 0.30 + b * 0.5 + d * 0.24 + g * 0.10; alb[i] = 0.16 + 0.20 * r2 + 0.12 * ed + 0.24 * b + 0.10 * d + (g - 0.5) * 0.2; rgh[i] = 0.75 + 0.2 * g; }
  flush(1, 4.2);
  // 2 planks: grain runs along u, 8 boards per tile, knots, seams, nail heads
  { const r = rng(17), tone = Array.from({ length: 8 }, () => r()), sh = Array.from({ length: 8 }, () => r() * N), cutAt = Array.from({ length: 8 }, () => r() * N);
    for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = y * N + x, b = y >> 5, fy = y & 31, xs = W(x + sh[b]);
      const wv = nx(xs, y, 0), gn = nx(xs * 0.25 | 0, y * 3 + wv * 26, 2) * 0.6 + nx(xs * 0.5 | 0, y * 7, 2) * 0.4, seam = sm(0, 2.6, Math.min(fy, 31 - fy)), dc = Math.abs(W(x - cutAt[b])), cut = sm(0, 2, Math.min(dc, N - dc));
      const nd = Math.hypot(Math.min(W(x - cutAt[b] - 7), W(cutAt[b] + 7 - x)), Math.abs(fy - 16) - 8), nail = nd < 2.2 ? 1 : 0, f = seam * cut;
      h[i] = f * 0.8 + gn * 0.22 + nail * 0.2; alb[i] = (0.3 + tone[b] * 0.2 + (gn - 0.5) * 0.42) * (0.35 + 0.65 * f) + 0.05 - nail * 0.14; rgh[i] = 0.85 - gn * 0.2; }
    flush(2, 2.6); }
  // 3 panel: plates with seams, rivets, brushed scratches and pitting
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = y * N + x, fx = x & 127, fy = y & 127, e = Math.min(fx, 127 - fx, fy, 127 - fy), seam = sm(0.5, 3, e);
    const rx = ((fx + 8) & 31) - 16, ry = Math.min(Math.abs(fy - 9), Math.abs(fy - 118)), d = Math.hypot(rx, ry), rv = d < 3.4 ? Math.sqrt(1 - (d / 3.4) ** 2) : 0;
    const br = nx(x * 0.12 | 0, y * 5, 2), sc = sm(0.86, 0.95, nx(x * 0.3 + y * 0.4 | 0, y * 3 - x, 2)), pit = sm(0.68, 0.85, nx(x, y, 1));
    h[i] = seam * 0.7 + rv * 0.8 + br * 0.03 - sc * 0.08; alb[i] = 0.48 * (0.55 + 0.45 * seam) + (br - 0.5) * 0.1 + sc * 0.14 - pit * 0.1 + rv * 0.06; rgh[i] = 0.42 + pit * 0.35 + (br - 0.5) * 0.12 - sc * 0.1; }
  flush(3, 2.4);
  // 4 snow crust: soft lumps, wind ripples, grains
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = y * N + x, a = nx(x, y, 0), b = nx(x, y, 1), g = nx(x, y, 2), g2 = nx(x * 2, y * 2, 2);
    const rp = Math.sin((y / N * 14 + a * 2.2) * 6.2832) * 0.5 + 0.5;
    h[i] = a * 0.9 + b * 0.6 + rp * 0.14 * sm(0.3, 0.7, a) + g * 0.1 + g2 * 0.05; alb[i] = 0.44 + 0.1 * b + (g - 0.5) * 0.08; rgh[i] = 0.55 + 0.3 * g; }
  flush(4, 5);
  // 5 fibres: short crossing strands (cloth weave close up, moss and needles further out)
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = y * N + x, a = nx(x * 3 + y, y * 0.6 | 0, 2), b = nx(x * 3 - y, y * 0.6 + 80 | 0, 2), c = nx(x, y, 1), w = ((x >> 1) + (y >> 1)) & 1;
    h[i] = Math.max(a, b) * 0.8 + c * 0.35 + w * 0.05; alb[i] = 0.16 + Math.max(a, b) * 0.44 + (c - 0.5) * 0.24; rgh[i] = 0.92; }
  flush(5, 2.4);
  const t = new T.DataTexture2DArray(out, N, N, L);
  t.format = T.RGBAFormat; t.type = T.UnsignedByteType; t.wrapS = t.wrapT = T.RepeatWrapping; t.magFilter = T.LinearFilter; t.minFilter = T.LinearMipmapLinearFilter;
  t.generateMipmaps = true; t.needsUpdate = true;
  return t;
}
const detailTex = HAS_GL2 ? makeDetailTex() : null;

/* ------------------------------------------------------------------ lighting looks (day / night) */
const SUN_DIR = new T.Vector3(0.56, 0.5, -0.62).normalize(); // polish: lower sun (31°) so the cone's far faces fall into blue shade
const MOON_DIR = new T.Vector3(-0.45, 0.62, 0.64).normalize();
const LOOK = {
  // v13: late-afternoon sun (warm key, cool sky fill) / moonlight with warm practical lights
  day: {
    light: SUN_DIR, sun: [1.46, 1.16, 0.82], amb: [0.33, 0.43, 0.68], gnd: [0.36, 0.36, 0.44], exp: 1.28, rim: '#FFE9C8',
    fog: '#86A9DC', fogSun: '#FFD9A6', glow: 0, night: 0,
    skyTop: '#1B4CA8', skyMid: '#5C95DC', skyHor: '#D9E4F2', skyLow: '#B9CBE6', sunCol: '#FFF6DC', sunGlow: '#FFC477',
    back: '#FFFFFF', snowfall: [1, 1, 1], ink: '#1A1626'
  },
  night: {
    light: MOON_DIR, sun: [0.38, 0.47, 0.68], amb: [0.065, 0.10, 0.23], gnd: [0.05, 0.065, 0.15], exp: 1.62, rim: '#A9C6FF',
    fog: '#0F1E4A', fogSun: '#35518F', glow: 1, night: 1,
    skyTop: '#020715', skyMid: '#081A42', skyHor: '#1E3A73', skyLow: '#12224C', sunCol: '#F4F1E0', sunGlow: '#6F8FDC',
    back: '#33457E', snowfall: [0.75, 0.82, 1.0], ink: '#070612'
  }
};
const shared = {
  uNoise: { value: noiseTex },
  uSunDir: { value: SUN_DIR.clone() },
  uSunC: { value: new T.Vector3(1.4, 1.1, 0.8) }, uAmbS: { value: new T.Vector3(0.3, 0.43, 0.78) }, uAmbG: { value: new T.Vector3(0.34, 0.36, 0.5) }, uExp: { value: 1.5 },
  uEnvTop: { value: new T.Color() }, uEnvHor: { value: new T.Color() },
  uDet: { value: detailTex }, uLN: { value: 0 }, uLP: { value: [0, 1, 2, 3].map(() => new T.Vector4(0, -1e4, 0, 1)) }, uLC: { value: [0, 1, 2, 3].map(() => new T.Vector3()) },
  uRim: { value: new T.Color('#E9F6FF') },
  uInk: { value: new T.Color(PAL.ink) },
  uPR: { value: 1 },
  uTime: { value: 0 },
  uNight: { value: 0 },
  uGlow: { value: 0 },
  uCamPos: { value: new T.Vector3() },
  uFogCol: { value: new T.Color(LOOK.day.fog) }, uFogSun: { value: new T.Color(LOOK.day.fogSun) },
  uFogStart: { value: 60 }, uFogDen: { value: 1 / 1500 }, uFogMax: { value: 0.8 }, uFogH: { value: 1 / 700 },
  uShadow: { value: null }, uShadowM: { value: new T.Matrix4() }, uShadowOn: { value: 0 }, uShadowTex: { value: new T.Vector2(1 / 1024, 1 / 1024) },
};
// blend colour normally but leave the destination alpha (the post pass reads it as the surface class) untouched
function keepAlpha(m) { m.blending = T.CustomBlending; m.blendEquation = T.AddEquation; m.blendSrc = T.SrcAlphaFactor; m.blendDst = T.OneMinusSrcAlphaFactor;
  m.blendEquationAlpha = T.AddEquation; m.blendSrcAlpha = T.ZeroFactor; m.blendDstAlpha = T.OneFactor; return m; }
function uni(extra) { const u = {}; for (const k in shared) u[k] = shared[k]; return Object.assign(u, extra || {}); }

const GLSL_COMMON = `
uniform sampler2D uNoise; uniform vec3 uSunDir, uSunC, uAmbS, uAmbG, uEnvTop, uEnvHor, uRim, uInk; uniform float uPR, uTime, uNight, uGlow, uExp;
uniform vec3 uCamPos, uFogCol, uFogSun; uniform float uFogStart, uFogDen, uFogMax, uFogH;
uniform sampler2D uShadow; uniform mat4 uShadowM; uniform float uShadowOn; uniform vec2 uShadowTex;
uniform float uLN; uniform vec4 uLP[4]; uniform vec3 uLC[4];
#ifdef DETAIL
uniform mediump sampler2DArray uDet;
vec4 det(vec2 uv, float l) { return texture(uDet, vec3(uv, l)); }
#else
vec4 det(vec2 uv, float l) { return vec4(0.5, 0.5, 0.5, 0.8); }
#endif
varying vec3 vN; varying vec3 vW; varying vec3 vC; varying float vDepth;
float lum(vec3 c) { return dot(c, vec3(0.299, 0.587, 0.114)); }
float sDepth(vec2 uv) { vec4 c = texture2D(uShadow, uv); return c.r + c.g / 255.0; }
float shTap(vec2 st, float z) {
  vec2 o = uShadowTex, tc = st / o - 0.5, f = fract(tc), b = (floor(tc) + 0.5) * o;
  return mix(mix(step(z, sDepth(b)), step(z, sDepth(b + vec2(o.x, 0.0))), f.x), mix(step(z, sDepth(b + vec2(0.0, o.y))), step(z, sDepth(b + o)), f.x), f.y);
}
float shadowAt(vec3 wp, float ndl) {
  if (uShadowOn < 0.5) return 1.0;
  vec3 s = (uShadowM * vec4(wp, 1.0)).xyz * 0.5 + 0.5;
  if (s.x < 0.0 || s.x > 1.0 || s.y < 0.0 || s.y > 1.0 || s.z > 1.0) return 1.0;
  float z = s.z - (0.0012 + 0.0035 * (1.0 - clamp(ndl, 0.0, 1.0)));
  float sh = shTap(s.xy, z) * 0.5 + shTap(s.xy + uShadowTex * vec2(1.3, 0.7), z) * 0.25 + shTap(s.xy - uShadowTex * vec2(0.9, 1.4), z) * 0.25;
  vec2 e = min(s.xy, 1.0 - s.xy);
  return mix(1.0, sh, smoothstep(0.0, 0.07, min(e.x, e.y)));
}
// what a mirror pointing along d would see: sky gradient, sun glow, snow below
vec3 envAt(vec3 d) {
  vec3 c = mix(uEnvHor, uEnvTop, smoothstep(0.0, 0.65, d.y));
  c += uSunC * pow(max(dot(d, uSunDir), 0.0), 24.0) * 0.6;
  return mix(uAmbG * 1.3, c, smoothstep(-0.12, 0.06, d.y));
}
// sun / moon (GGX highlight), sky + snow-bounce fill, sky reflection, up to four nearby lamps. sss = light that soaks through (snow, needles, skin)
vec3 lightUp(vec3 alb, vec3 n, vec3 V, float rough, float f0, float sh, float ao, float sss) {
  float nl = dot(n, uSunDir), nv = max(dot(n, V), 0.001);
  float dif = mix(max(nl, 0.0), max((nl + 0.45) / 1.45, 0.0), sss);
  vec3 amb = mix(uAmbG, uAmbS, n.y * 0.5 + 0.5) * ao;
  vec3 c = alb * (uSunC * dif * sh + amb);
  c += alb * uSunC * sss * pow(max(dot(-V, uSunDir), 0.0), 3.0) * 0.35 * sh;
  float a = max(rough * rough, 0.03), a2 = a * a;
  vec3 H = normalize(uSunDir + V); float nh = max(dot(n, H), 0.0), q = nh * nh * (a2 - 1.0) + 1.0;
  float fr = f0 + (1.0 - f0) * pow(1.0 - nv, 5.0);
  c += uSunC * sh * max(nl, 0.0) * min(a2 / (3.1416 * q * q) * 0.3, 5.0) * (f0 + (1.0 - f0) * pow(1.0 - max(dot(V, H), 0.0), 5.0));
  c += envAt(reflect(-V, n)) * fr * (1.0 - rough) * (1.0 - rough) * ao;
  if (uLN > 0.5) for (int i = 0; i < 4; i++) {
    vec3 L = uLP[i].xyz - vW; float d2 = dot(L, L), r2 = uLP[i].w * uLP[i].w, w = max(1.0 - d2 / r2, 0.0);
    L *= inversesqrt(d2 + 0.01);
    c += alb * uLC[i] * (w * w / (1.0 + d2 * 14.0 / r2)) * mix(max(dot(n, L), 0.0), 1.0, 0.25 + 0.3 * sss);
  }
  return c;
}
vec3 bump(vec3 n, vec3 p, vec2 uv, vec2 nm, float k) {
  vec3 px = dFdx(p), py = dFdy(p); vec2 ux = dFdx(uv), uy = dFdy(uv);
  vec3 r1 = cross(py, n), r2 = cross(n, px); vec3 t = r1 * ux.x + r2 * uy.x, b = r1 * ux.y + r2 * uy.y;
  float m = max(dot(t, t), dot(b, b)); if (m < 1e-12) return n;
  float inv = inversesqrt(m); return normalize(n + (t * nm.x + b * nm.y) * inv * k);
}
vec3 tone(vec3 c) { return 1.0 - exp(-max(c, vec3(0.0)) * uExp); }
// atmospheric scattering: blue extinction with distance and height, warm forward glow round the sun
vec3 aerial(vec3 c, float amt) {
  float d = max(vDepth - uFogStart, 0.0);
  vec3 f = 1.0 - exp(-d * uFogDen * vec3(0.78, 1.0, 1.3));
  float hk = exp(-max(vW.y, 0.0) * uFogH);
  f = min(f * (0.6 + 0.6 * hk), vec3(uFogMax));
  vec3 V = normalize(vW - uCamPos);
  float sa = max(dot(V, uSunDir), 0.0);
  return mix(c, mix(uFogCol, uFogSun, sa * sa * sa * 0.75), f * amt);
}`;

const VS_PROP = `
#ifdef USE_MAP
varying vec2 vUv;
#endif
#ifdef USE_TINT
attribute float tint;
#endif
attribute vec4 aMat;   // v13: surface kind, height above the prop's foot, surface coordinates (cm)
varying vec4 vM;
varying vec3 vN; varying vec3 vW; varying vec3 vC; varying float vDepth;
void main() {
  vec4 wp = vec4(position, 1.0);
  vec3 n = normal;
#ifdef USE_INSTANCING
  wp = instanceMatrix * wp; n = mat3(instanceMatrix) * n;
#endif
  wp = modelMatrix * wp;
  vW = wp.xyz;
  vN = normalize(mat3(modelMatrix) * n);
  vC = vec3(1.0);
  vM = vec4(aMat.x, aMat.yzw * 0.01);
#ifdef USE_COLOR
  vC = color;
#endif
#ifdef USE_INSTANCING_COLOR
#ifdef USE_TINT
  vC = mix(vC, vC * instanceColor, tint);
#else
  vC *= instanceColor;
#endif
#endif
#ifdef USE_MAP
  vUv = uv;
#endif
  vec4 mv = viewMatrix * wp;
  vDepth = -mv.z;
  gl_Position = projectionMatrix * mv;
}`;

/* surface kinds (aMat.x): 0 plain, 1 stone wall, 2 wood, 3 metal, 4 raw rock, 5 painted / plaster, 6 snow, 7 needles, 8 ice + glass */
const FS_PROP = GLSL_COMMON + `
uniform vec3 uColor; uniform float uGrain, uBias, uRimAmt, uClass, uShadowRecv, uFill;
varying vec4 vM;
#ifdef USE_MAP
uniform sampler2D uMap; uniform vec4 uUvXf; varying vec2 vUv;
#endif
void main() {
  float bev = 1.0 - smoothstep(0.76, 0.93, length(vN));   // rounded box edges: the blended normal is short there
  vec3 n = normalize(vN);
  if (!gl_FrontFacing) n = -n;
  vec3 base = uColor * vC;
  float id = floor(vM.x + 0.5);
#ifdef FOLIAGE
  // needle fringe: the skirt of every fir tier breaks up into twigs
  if (id == 7.0 && vM.w > 0.62) { float nd = texture2D(uNoise, vec2(vM.z * 0.9, vM.w * 0.06)).b * 0.6 + texture2D(uNoise, vec2(vM.z * 0.23, 0.3)).b * 0.4; if (nd < (vM.w - 0.62) * 1.75) discard; }
#endif
#ifdef USE_EMIT
  // v9: emissive marker. Vertex colours x4 (> 2.5) or texture alpha 0.5..0.85 = self-lit (eyes, LEDs, runes)
  float em = step(2.5, max(vC.r, max(vC.g, vC.b)));
  base *= 1.0 - 0.75 * em;
#endif
#ifdef USE_MAP
  vec4 tx = texture2D(uMap, vUv * uUvXf.xy + uUvXf.zw);
  if (tx.a < 0.5) discard;
  base *= tx.rgb;
#ifdef USE_EMIT
  em = max(em, step(tx.a, 0.86));
#endif
#endif
  float isR = step(0.9, uClass);
  vec3 V = normalize(uCamPos - vW);
  vec3 an = abs(n);
  vec2 tp = an.y > max(an.x, an.z) ? vW.xz : (an.x > an.z ? vW.zy : vW.xy);
  float near = 1.0 - smoothstep(30.0, 110.0, vDepth);
  float rough = 0.72, f0 = 0.04, ao = 1.0, sss = 0.0;
  float g2 = texture2D(uNoise, tp * 0.07).g;
#ifdef DETAIL
  vec2 uv = vM.zw * 0.35; float lay = 5.0, amt = 0.5, bk = 0.35;
  if (id == 1.0) { uv = vM.zw * 0.27; lay = 0.0; amt = 1.0; bk = 1.0; }
  else if (id == 2.0) { uv = vM.zw * 0.5; lay = 2.0; amt = 1.0; bk = 0.8; }
  else if (id == 3.0) { uv = vM.zw * 0.45; lay = 3.0; amt = 0.7; bk = 0.7; }
  else if (id == 4.0) { uv = tp * 0.17; lay = 1.0; amt = 1.0; bk = 1.1; }
  else if (id == 5.0) { uv = vM.zw * 0.3; lay = 3.0; amt = 0.55; bk = 0.45; }
  else if (id == 6.0) { uv = tp * 0.22; lay = 4.0; amt = 0.3; bk = 0.5; }
  else if (id == 7.0) { uv = vec2(vM.z * 0.12, vM.w * 0.55); lay = 5.0; amt = 1.1; bk = 0.9; }
  else if (id == 8.0) { uv = vM.zw * 0.2; lay = 4.0; amt = 0.2; bk = 0.25; }
  else if (isR > 0.5) { uv = vM.zw * 1.6; amt = 0.35; bk = 0.3; }
  vec4 dt = det(uv, lay);
  n = bump(n, vW, uv, dt.rg * 2.0 - 1.0, bk * near);
  float hgt = (dt.b - 0.42) * 2.0;
  base *= 1.0 + hgt * amt * (0.35 + 0.65 * near);
  rough = dt.a;
#endif
  float big = texture2D(uNoise, tp * 0.021 + 0.3).r, md = texture2D(uNoise, tp * 0.16).g;
  if (id == 1.0 || id == 4.0) {        // warm grey stone, damp and mossy at the foot
    base = mix(base, lum(base) * vec3(1.16, 1.03, 0.88), 0.72);
    float mo = smoothstep(2.3, 0.1, vM.y + (md - 0.5) * 2.6 + (big - 0.5) * 1.5) * smoothstep(-0.5, 0.3, n.y + 0.35);
    vec3 moss = mix(vec3(0.10, 0.17, 0.05), vec3(0.34, 0.40, 0.13), clamp(md * 1.3 - 0.2, 0.0, 1.0));
    base = mix(base, moss, mo * 0.85); rough = mix(rough, 0.95, mo);
    ao *= 0.7 + 0.3 * smoothstep(0.0, 1.3, vM.y);
  } else if (id == 2.0) {              // sun-bleached boards, dark damp foot
    base = mix(base, vec3(lum(base)) * vec3(1.06, 1.02, 0.96), 0.32 * big);
    base *= 0.68 + 0.32 * smoothstep(0.0, 1.4, vM.y + md * 0.5);
  } else if (id == 3.0) {              // bare metal: rust blooms from seams and the foot
    float ru = smoothstep(0.60, 0.80, md * 0.7 + big * 0.4 + 0.12 * (1.0 - smoothstep(0.0, 1.0, vM.y)));
    base = mix(base, vec3(0.34, 0.15, 0.07) * (0.7 + 0.6 * md), ru * 0.75); f0 = mix(0.42, 0.04, ru); rough = mix(rough * 0.8, 0.9, ru);
  } else if (id == 5.0) {              // paint: grime streaks, chips on the edges
    float st = texture2D(uNoise, vec2(vM.z * 0.35, vM.w * 0.03)).b;
    base *= 1.0 - 0.28 * smoothstep(0.52, 0.8, st) - 0.18 * smoothstep(1.0, 0.0, vM.y); rough = mix(0.5, 0.8, big);
  } else if (id == 6.0) { rough = 0.6; sss = 0.8; base = mix(base, vec3(0.93, 0.95, 1.0), 0.5); }
  else if (id == 7.0) { rough = 0.85; sss = 0.55; base *= vec3(0.62, 0.72, 0.60) * (0.55 + 0.75 * smoothstep(0.1, 1.0, vM.w)); ao = 0.55 + 0.45 * smoothstep(0.15, 0.95, vM.w); }
  else if (id == 8.0) { rough = 0.16; f0 = 0.09; sss = 0.7; }
  else base *= 1.0 + (g2 - 0.5) * 0.22 * uGrain;
  if (id > 0.5 && id < 5.5) {
    // edge wear, then snow that settles on whatever faces up
    float wear = bev * smoothstep(0.32, 0.62, md + 0.12);
    base = mix(base, id == 3.0 ? vec3(0.72, 0.74, 0.78) : id == 2.0 ? base * 1.7 + 0.05 : base * 1.45 + 0.06, wear * 0.8);
    float dust = smoothstep(0.50, 0.80, n.y + (md - 0.5) * 0.7 + (big - 0.5) * 0.3) * (id == 4.0 || id == 1.0 ? 1.0 : 0.72);
    base = mix(base, vec3(0.92, 0.94, 0.99), dust); rough = mix(rough, 0.65, dust); sss = max(sss, dust * 0.7); f0 = mix(f0, 0.03, dust);
  }
  if (isR > 0.5) { rough = 0.55; sss = 0.35; }
  float ndl = dot(n, uSunDir);
  float sh = mix(1.0, shadowAt(vW, ndl), uShadowRecv);
  vec3 c = lightUp(base, n, V, rough, f0, sh, ao, sss);
  // riders stay readable: soft key from the camera side and a bright rim
  c += base * mix(vec3(0.20, 0.20, 0.22), vec3(0.62, 0.58, 0.60), uNight) * uFill * isR * (0.35 + 0.65 * max(dot(n, V), 0.0));
  float fr = 1.0 - max(dot(n, V), 0.0);
  c += uRim * uRimAmt * smoothstep(0.55, 1.0, fr) * (0.25 + 0.75 * smoothstep(-0.2, 0.6, n.y)) * mix(0.25, 0.9, isR);
#ifdef USE_EMIT
  c = mix(c, base * 3.0 + base * base, em);
#endif
  gl_FragColor = vec4(aerial(tone(c), 1.0), uClass);
}`;

/* glow: glass by day, warm lit windows and lamps at night */
const FS_GLOW = GLSL_COMMON + `
uniform vec3 uColor;
varying vec4 vM;
void main() {
  vec3 n = normalize(vN); if (!gl_FrontFacing) n = -n;
  vec3 base = uColor * vC;
  float l = lum(base), warm = smoothstep(0.62, 0.8, l) * step(base.b, base.r);
  vec3 V = normalize(uCamPos - vW);
  vec3 off = mix(base * 0.55, vec3(0.10, 0.15, 0.22), 0.25 + 0.55 * warm);
  vec3 day = tone(lightUp(off, n, V, 0.12, 0.10, shadowAt(vW, dot(n, uSunDir)), 1.0, 0.0));
  float h = fract(sin(dot(floor(vW * 0.7), vec3(12.9898, 78.233, 37.719))) * 43758.5453);
  float tw = 0.94 + 0.06 * sin(uTime * (2.0 + h * 5.0) + h * 40.0);
  // a hint of a room behind the pane: brighter low down, curtain folds, something standing in it
  float room = 0.72 + 0.4 * texture2D(uNoise, vec2(vM.z * 0.21 + h, vM.w * 0.12)).r - 0.2 * step(0.6, texture2D(uNoise, vec2(vM.z * 0.11 + h * 3.0, 0.4)).g);
  vec3 hot = (mix(base, base * vec3(1.18, 0.86, 0.52), warm) * 1.25 * mix(1.0, room, warm) + 0.06) * tw;
  hot += envAt(reflect(-V, n)) * 0.12 * pow(1.0 - max(dot(n, V), 0.0), 3.0);
  gl_FragColor = vec4(aerial(mix(day, hot, uGlow), 1.0 - 0.55 * uGlow), 0.78);
}`;

/* Terrain: vertex colour from ART.surfaceColor + per-surface pattern from the \`surface\` attribute. */
const VS_TERRAIN = `
attribute float surface;
varying vec3 vN; varying vec3 vW; varying vec3 vC; varying float vDepth;
varying vec4 vS1; varying vec3 vS2;
void main() {
  vec4 wp = modelMatrix * vec4(position, 1.0);
  vW = wp.xyz; vN = normalize(mat3(modelMatrix) * normal);
  vC = vec3(1.0);
#ifdef USE_COLOR
  vC = color;
#endif
  float s = floor(surface + 0.5);
  vS1 = vec4(s == 0.0 ? 1.0 : 0.0, s == 1.0 ? 1.0 : 0.0, s == 2.0 ? 1.0 : 0.0, s == 3.0 ? 1.0 : 0.0);
  vS2 = vec3(s == 4.0 ? 1.0 : 0.0, s == 5.0 ? 1.0 : 0.0, s == 6.0 ? 1.0 : 0.0);
  vec4 mv = viewMatrix * wp; vDepth = -mv.z;
  gl_Position = projectionMatrix * mv;
}`;
const FS_TERRAIN = GLSL_COMMON + `
varying vec4 vS1; varying vec3 vS2;
void main() {
  vec3 n0 = normalize(vN), n = n0;
  vec2 p = vW.xz;
  vec3 V = normalize(uCamPos - vW);
  float near = 1.0 - smoothstep(12.0, 70.0, vDepth), mid = 1.0 - smoothstep(60.0, 420.0, vDepth);
  float nBig = texture2D(uNoise, p * 0.006).r, nMed = texture2D(uNoise, p * 0.045).g;
  vec3 base = vC;
  float rough = 0.62, f0 = 0.03, sss = 0.75, ao = 1.0;
  float snowy = vS1.x + vS1.y + vS1.z + vS2.z, soft = vS1.x + vS1.y;
  // downhill frame: grooming lines run along the fall line on every face of the cone
  vec2 fl = n0.xz; float slopeL = length(fl); fl = slopeL > 1e-4 ? fl / slopeL : vec2(0.0, 1.0);
  float hasFall = smoothstep(0.03, 0.12, slopeL), wz = smoothstep(0.25, 0.75, fl.y * fl.y);
  // relief: wind-packed drifts far out, crust and grains close up
  vec4 d1 = det(p * 0.045, 4.0), d2 = det(p * 0.31 + 0.37, 4.0);
  vec2 nm = (d1.rg - 0.5) * 1.1 * mid * (0.35 + 0.65 * soft) + (d2.rg - 0.5) * 0.75 * near * snowy;
  // wind-carved sastrugi on open snow
  vec2 wq = vec2(p.x * 0.8 + p.y * 0.6, -p.x * 0.6 + p.y * 0.8);
  float sa0 = texture2D(uNoise, wq * vec2(0.012, 0.075) + nBig * 0.3).g, sa1 = texture2D(uNoise, (wq + vec2(0.0, 0.9)) * vec2(0.012, 0.075) + nBig * 0.3).g;
  nm += vec2(-0.6, 0.8) * (sa0 - sa1) * 3.2 * soft * (1.0 - smoothstep(150.0, 600.0, vDepth));
  // groomed: machine lanes and corduroy ridges as real relief
  float ph = mix(p.y, p.x, wz); vec2 ax = mix(vec2(0.0, 1.0), vec2(1.0, 0.0), step(0.5, wz));
  float fw = max(fwidth(p.x), fwidth(p.y));   // ridges finer than the pixels fade out instead of shimmering
  float cord = cos(ph * 14.0 + nMed * 3.0) * (1.0 - smoothstep(4.0, 16.0, vDepth)) * (1.0 - smoothstep(0.04, 0.11, fw)), lane = (ph / 4.6 + (nMed - 0.5) * 0.25);
  float lf = abs(fract(lane) - 0.5);
  nm += ax * (cord * 0.30 + cos(lane * 6.2832) * 0.07 * mid * (1.0 - smoothstep(0.4, 1.2, fw))) * hasFall * vS2.z;
  base *= 1.0 - 0.10 * smoothstep(0.44, 0.5, lf) * mid * vS2.z * hasFall;
  n = normalize(n + vec3(nm.x, 0.0, nm.y));
  base *= 1.0 + ((d1.b - 0.45) * 0.35 * mid + (d2.b - 0.45) * 0.35 * near) * (0.4 + 0.6 * snowy);
  // ice: polished, dark blue where thin, scratched along the fall line
  float ice = vS1.z;
  if (ice > 0.01) {
    float sc = mix(texture2D(uNoise, vec2(p.y * 0.35, p.x * 0.02)).b, texture2D(uNoise, vec2(p.x * 0.35, p.y * 0.02)).b, wz);
    vec3 ib = mix(vec3(0.20, 0.44, 0.62), vec3(0.62, 0.82, 0.92), smoothstep(0.35, 0.75, nMed)) + smoothstep(0.66, 0.86, sc) * 0.22 * mid;
    base = mix(base, ib, ice); rough = mix(rough, 0.13 + 0.25 * sc, ice); f0 = mix(f0, 0.08, ice); n = normalize(mix(n, n0 + vec3(nm.x, 0.0, nm.y) * 0.2, ice));
  }
  // dirt / slush, road and boards
  float dirt = vS1.w, road = vS2.x, wood = vS2.y;
  if (dirt + road > 0.01) {
    vec4 g = det(p * 0.33, 1.0);
    float wet = smoothstep(0.5, 0.66, nMed) * (dirt + road);   // puddles and tyre lanes mirror the sky
    n = normalize(n + vec3(g.r - 0.5, 0.0, g.g - 0.5) * 1.1 * (dirt + road) * (1.0 - wet) * mid);
    base = mix(base * (0.55 + g.b), base * 0.45, wet * 0.8); rough = mix(mix(rough, 0.85, dirt + road), 0.08, wet); f0 = mix(f0, 0.06, wet); sss *= 1.0 - (dirt + road);
  }
  if (wood > 0.01) { vec4 g = det(vec2(p.x, p.y) * 0.35, 2.0); base *= mix(1.0, 0.4 + 1.3 * g.b, wood); n = normalize(n + vec3(g.r - 0.5, 0.0, g.g - 0.5) * wood * mid); rough = mix(rough, 0.75, wood); sss *= 1.0 - wood; }
  // steep ground: the snow lets go and warm grey rock shows, moss in the lower valleys
  float rk = smoothstep(0.30, 0.44, 1.0 - n0.y + (nMed - 0.5) * 0.24 + (nBig - 0.5) * 0.12) * (vS1.x + vS1.y + vS2.z);
  if (rk > 0.01) {
    vec3 an = abs(n0); vec2 q = an.x > an.z ? vW.zy : vW.xy;
    vec4 r1 = det(q * 0.115, 1.0), r2 = det(q * 0.021, 1.0);
    vec3 rb = vec3(0.41, 0.37, 0.33) * (0.35 + r1.b * 0.85 + r2.b * 0.85);
    float mo = smoothstep(620.0, 160.0, vW.y + (nBig - 0.5) * 500.0) * smoothstep(0.42, 0.7, nMed);
    rb = mix(rb, vec3(0.19, 0.23, 0.09) * (0.5 + r1.b), mo * 0.7);
    float ledge = smoothstep(0.56, 0.72, r2.b + (r1.g - 0.5) * 0.5) * smoothstep(0.75, 0.45, 1.0 - n0.y);   // snow holds on the ledges
    rk *= 1.0 - ledge * 0.85;
    vec3 tq = an.x > an.z ? vec3(0.0, 0.0, 1.0) : vec3(1.0, 0.0, 0.0);
    n = normalize(mix(n, n0 + (tq * (r1.r - 0.5) + vec3(0.0, r1.g - 0.5, 0.0)) * 1.5 * mid + (tq * (r2.r - 0.5) + vec3(0.0, r2.g - 0.5, 0.0)) * 1.6, rk));
    base = mix(base, rb, rk); rough = mix(rough, 0.85, rk); sss *= 1.0 - rk; ao *= mix(1.0, 0.55 + r1.b * 0.7, rk); snowy *= 1.0 - rk;
  }
  float sh = shadowAt(vW, dot(n0, uSunDir));
  // far ranges: finer relief so peaks read as rock and snow, forests in the valleys
  float farK = smoothstep(1100.0, 3200.0, vDepth);
  if (farK > 0.0) {
    vec3 an = abs(n0); vec2 q = an.x > an.z ? vW.zy : vW.xy;
    vec4 r3 = det(q * 0.0016, 1.0), r4 = det(p * 0.0042, 1.0);
    n = normalize(n0 + vec3(r3.r - 0.5, 0.0, r3.g - 0.5) * 1.1 + vec3(r4.r - 0.5, 0.0, r4.g - 0.5) * 0.4);
    float rr = smoothstep(0.84, 0.66, n0.y + (r3.b - 0.45) * 0.55);
    vec3 fb = mix(vec3(0.92, 0.94, 0.99), vec3(0.30, 0.29, 0.31) * (0.5 + r3.b), rr);
    float fo = smoothstep(560.0, 380.0, vW.y + (nBig - 0.5) * 380.0) * smoothstep(0.62, 0.8, n0.y) * smoothstep(0.34, 0.5, texture2D(uNoise, p * 0.0021).g);
    fb = mix(fb, vec3(0.09, 0.14, 0.13) * (0.6 + r4.b), fo * 0.85);
    base = mix(base, fb, farK); snowy *= 1.0 - farK; sss *= 1.0 - farK * 0.6;
  }
  vec3 c = lightUp(base, n, V, rough, f0, sh, ao, sss * 0.9);
  // light soaking through the pack: turquoise in hollows and at the shadow edge
  float nl = dot(n, uSunDir);
  c += snowy * vec3(0.02, 0.075, 0.10) * (1.0 - sh * smoothstep(0.0, 0.5, nl)) * (1.0 - 0.6 * uNight);
  // ice glint stretched down the slope (anisotropic)
  if (ice > 0.01) { vec3 R = reflect(-V, n0); vec3 T1 = normalize(cross(n0, vec3(fl.x, 0.0, fl.y))); float al = dot(R - uSunDir, T1); c += ice * uSunC * exp(-al * al * 60.0) * smoothstep(0.0, 1.0, dot(R, uSunDir)) * 0.5 * sh; }
  // glitter: tiny crystals that wink as the camera moves
  vec2 gp = p * 5.0, cell = floor(gp);
  float h = fract(sin(dot(cell, vec2(12.9898, 78.233))) * 43758.5453);
  float dd = length(fract(gp) - (vec2(fract(h * 13.7), fract(h * 71.3)) * 0.6 + 0.2)), rad = 0.07 + vDepth * 0.006;
  float tw = pow(0.5 + 0.5 * sin(h * 60.0 + dot(V, vec3(47.0, 29.0, 43.0)) + uTime * 1.5), 6.0);
  float spk = step(0.90, h) * (1.0 - smoothstep(rad * 0.3, rad, dd)) * tw * (1.0 - smoothstep(12.0, 55.0, vDepth)) * snowy * (0.25 + 0.75 * sh);
  c += uSunC * spk * 1.6;
  gl_FragColor = vec4(aerial(tone(c), 1.0), 0.3 + 0.08 * step(0.3, spk));
}`;

/* shadow depth (ortho, linear) packed into r,g */
const VS_SHD = `
void main() {
  #include <begin_vertex>
  #include <project_vertex>
}`;
const FS_SHD = `
void main() {
  float z = gl_FragCoord.z;
  float hi = floor(z * 255.0) / 255.0, lo = fract(z * 255.0);
  gl_FragColor = vec4(hi, lo, 0.0, 1.0);
}`;

function makeToon(opts) {
  opts = opts || {};
  const defines = {};
  const u = uni({ uColor: { value: col(opts.color || '#ffffff').clone() }, uGrain: { value: opts.grain == null ? 1 : opts.grain }, uBias: { value: opts.bias || 0 },
    uRimAmt: { value: opts.rim == null ? 0.12 : opts.rim }, uClass: { value: opts.cls == null ? 0.65 : opts.cls }, uFill: { value: opts.fill == null ? 0.25 : opts.fill }, uShadowRecv: { value: opts.recv == null ? 1 : opts.recv } });
  if (opts.map) { defines.USE_MAP = ''; u.uMap = { value: opts.map }; u.uUvXf = { value: opts.uvXf || new T.Vector4(1, 1, 0, 0) }; }
  if (opts.tint) defines.USE_TINT = '';
  if (opts.emit) defines.USE_EMIT = '';
  if (opts.foliage) defines.FOLIAGE = '';
  if (HAS_GL2) defines.DETAIL = '';
  const m = new T.ShaderMaterial({ uniforms: u, vertexShader: VS_PROP, fragmentShader: FS_PROP, defines,
    vertexColors: opts.vertexColors !== false, fog: false, extensions: { derivatives: true }, side: opts.side == null ? T.FrontSide : opts.side });
  m.userData.art = 'toon';
  return m;
}
const propMat = makeToon({});
const foliageMat = makeToon({ foliage: true, side: T.DoubleSide });
const crowdMat = makeToon({ tint: true, bias: 0.1, rim: 0.3 });
const riderMat = makeToon({ bias: 0.18, rim: 0.85, cls: 1.0, grain: 0.4, fill: 0.8, emit: true });
const glowMat = new T.ShaderMaterial({ uniforms: uni({ uColor: { value: new T.Color(1, 1, 1) } }), vertexShader: VS_PROP, fragmentShader: FS_GLOW, vertexColors: true, fog: false, extensions: { derivatives: true }, defines: HAS_GL2 ? { DETAIL: '' } : {} });
glowMat.userData.art = 'glow';
const _glowCache = {};
function glowMaterial(c) {
  const k = col(c || '#FFD27A').getHexString();
  if (_glowCache[k]) return _glowCache[k];
  const m = new T.ShaderMaterial({ uniforms: uni({ uColor: { value: col(c || '#FFD27A').clone() } }), vertexShader: VS_PROP, fragmentShader: FS_GLOW, vertexColors: true, fog: false, extensions: { derivatives: true }, defines: HAS_GL2 ? { DETAIL: '' } : {} });
  m.userData.art = 'glow';
  return (_glowCache[k] = m);
}
const terrainMat = new T.ShaderMaterial({ uniforms: uni(), vertexShader: VS_TERRAIN, fragmentShader: FS_TERRAIN, vertexColors: true, fog: false, extensions: { derivatives: true }, defines: HAS_GL2 ? { DETAIL: '' } : {} });
terrainMat.userData.art = 'terrain';
const shadowDepthMat = new T.ShaderMaterial({ vertexShader: VS_SHD, fragmentShader: FS_SHD, side: T.DoubleSide });
const toonCache = {};
/* Shared toon material by colour (for anyone who wants an ART look on plain geometry without vertex colours). */
function toon(c, o) {
  const key = (c || '#fff') + JSON.stringify(o || {});
  if (toonCache[key]) return toonCache[key];
  return (toonCache[key] = makeToon(Object.assign({ color: c, vertexColors: false }, o || {})));
}

/* ------------------------------------------------------------------ post pipeline: outlines + grade + speed lines */
const VS_QUAD = `varying vec2 vUv; void main(){ vUv = uv; gl_Position = vec4(position.xy, 0.0, 1.0); }`;
const FS_POST = `
uniform sampler2D tColor, tDepth, tFx, uNoise, tBloom;
uniform vec2 uTexel, uSunUV; uniform float uBloomK, uSunK, uGrade, uCA, uMB, uNear, uFar;
uniform float uSeed, uThick, uSpeed, uTime, uAspect, uPR, uHasData, uPost, uNight;
uniform vec3 uInk, uSunTint; uniform mat4 uReproj;
varying vec2 vUv;
void main() {
  vec4 cc = texture2D(tColor, vUv);
  vec3 c = cc.rgb;
  vec4 fx = vec4(1.0, 0.0, 0.0, 0.0);
  float rider = smoothstep(0.88, 0.96, cc.a);
  if (uHasData > 0.5) {
    // motion blur from the camera's own movement; the rider is left out, so the subject stays sharp
    if (uMB > 0.02 && rider < 0.5) {
      vec4 q = uReproj * vec4(vUv * 2.0 - 1.0, texture2D(tDepth, vUv).r * 2.0 - 1.0, 1.0);
      vec2 v = (vUv - (q.xy / q.w * 0.5 + 0.5)) * uMB; float L = length(v); v *= min(1.0, 0.024 / max(L, 1e-5));
      if (L > 0.0012) { float w = 1.0; float jt = fract(52.9829 * fract(dot(gl_FragCoord.xy, vec2(0.06711, 0.00584)))) - 0.5;
        for (int i = 0; i < 4; i++) { vec4 t = texture2D(tColor, vUv + v * ((float(i) + jt + 0.5) * 0.25 - 0.5)); float k = 1.0 - smoothstep(0.86, 0.94, t.a); c += t.rgb * k; w += k; } c /= w; }
    }
    vec2 o = uTexel * 1.6;
    fx = (texture2D(tFx, vUv + vec2(o.x, o.y)) + texture2D(tFx, vUv + vec2(-o.x, o.y)) + texture2D(tFx, vUv + vec2(o.x, -o.y)) + texture2D(tFx, vUv - o)) * 0.25;
    c *= mix(vec3(0.30, 0.34, 0.52), vec3(1.0), fx.r);
  }
  // one thin dark line round the rider keeps the subject readable against snow
  if (uThick > 0.0 && rider < 0.9) {
    vec2 o = uTexel * uPR * uThick;
    float e = max(max(texture2D(tColor, vUv + vec2(o.x, 0.0)).a, texture2D(tColor, vUv - vec2(o.x, 0.0)).a), max(texture2D(tColor, vUv + vec2(0.0, o.y)).a, texture2D(tColor, vUv - vec2(0.0, o.y)).a));
    c = mix(c, uInk, smoothstep(0.86, 0.97, e) * (1.0 - rider) * 0.72);
  }
  if (uBloomK > 0.0) c += texture2D(tBloom, vUv).rgb * uBloomK;
  // light shafts: gathered from the bright sky, so ridges and trees cut them
  c += uSunTint * fx.g;
  if (uSunK > 0.01) {
    float occ = uHasData > 0.5 ? smoothstep(0.02, 0.10, texture2D(tFx, clamp(uSunUV, 0.02, 0.98)).g) : 1.0;
    float k = uSunK * occ;
    if (k > 0.01) {
      vec2 asp = vec2(uAspect, 1.0), d = (vUv - uSunUV) * asp; float r = length(d);
      c += uSunTint * (exp(-r * 7.0) * 0.30 + exp(-r * 2.0) * 0.07) * k;
      c += vec3(0.9, 0.85, 0.8) * exp(-abs(d.y) * 190.0) * exp(-abs(d.x) * 3.0) * 0.12 * k;
    }
  }
  // grade: gentle S-curve, warm highlights over cool shadows, film grain
  if (uPost > 0.5) {
    float l = dot(c, vec3(0.299, 0.587, 0.114));
    c = mix(vec3(l), c, 1.13);
    c = mix(c, c * c * (3.0 - 2.0 * c), 0.42 * uGrade);
    l = dot(clamp(c, 0.0, 1.0), vec3(0.299, 0.587, 0.114));
    c += (mix(vec3(0.030, 0.010, -0.028), vec3(0.020, 0.008, -0.006), uNight) * smoothstep(0.5, 1.0, l) + mix(vec3(-0.018, 0.0, 0.034), vec3(-0.012, 0.0, 0.026), uNight) * (1.0 - smoothstep(0.05, 0.5, l))) * uGrade;
    c += (texture2D(uNoise, gl_FragCoord.xy / uPR / 256.0 + vec2(uSeed * 0.31, uSeed * 0.17)).b - 0.5) * 0.022;
  }
  // speed: faint streaks at the very edge of the frame
  if (uSpeed > 0.01) {
    vec2 p = (vUv - 0.5) * vec2(uAspect, 1.0);
    float a = atan(p.y, p.x) / 6.2831853 + 0.5, r = length(p), b = floor(a * 170.0), f = fract(a * 170.0);
    float h = fract(sin(b * 12.9898 + floor(uTime * 14.0) * 78.233) * 43758.5453), len0 = 0.40 + 0.2 * fract(h * 7.31) - uSpeed * 0.08;
    float on = step(1.0 - 0.22 * uSpeed, h) * smoothstep(len0, len0 + 0.2, r) * (1.0 - smoothstep(0.1, 0.5, abs(f - 0.5)));
    c = mix(c, mix(vec3(1.0), vec3(0.75, 0.85, 1.0), uNight), on * 0.30 * uSpeed);
  }
  float vg = smoothstep(0.32, 0.85, length((vUv - 0.5) * vec2(1.0, 0.8)));
  c *= 1.0 - vg * vec3(0.42, 0.36, 0.26) * (0.75 + 0.35 * uNight + 0.2 * uSpeed);
  gl_FragColor = vec4(c, 1.0);
}`;
/* half-res helper: R = contact shading from depth, G = light shafts */
const FS_FX = `
uniform sampler2D tDepth, tColor; uniform vec2 uSunUV; uniform float uNear, uFar, uAspect, uShaft, uFocal;
varying vec2 vUv;
float iw(vec2 uv) { float d = texture2D(tDepth, uv).r; return (uFar - d * (uFar - uNear)) / (uNear * uFar); }   // 1 / view depth: linear across flat surfaces
void main() {
  float w = iw(vUv), z = 1.0 / w, ao = 1.0;
  float ign = fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(0.06711056, 0.00583715))));
  if (z < 160.0) {
    float occ = 0.0, a = ign * 3.14159;
    for (int i = 0; i < 4; i++) {
      float R = 0.35 + float(i) * 0.55, px = min(R * uFocal / z * 0.5, 0.12);
      vec2 o = vec2(cos(a) / uAspect, sin(a)) * px;
      float a1 = (iw(vUv + o) - w) * z * z / R, a2 = (iw(vUv - o) - w) * z * z / R, k = a1 + a2;      // both sides nearer than the middle = a crease
      occ += clamp(k * 1.1 - 0.28, 0.0, 1.0) * (1.0 - smoothstep(1.5, 3.0, max(abs(a1), abs(a2))));
      a += 2.3999;
    }
    ao = mix(1.0 - clamp(occ * 0.34, 0.0, 0.75), 1.0, smoothstep(70.0, 160.0, z));
  }
  float sh = 0.0;
  if (uShaft > 0.01) {
    vec2 d = (uSunUV - vUv) * 0.82; vec2 q = vUv + d * ign / 12.0; float wt = 1.0, tot = 0.0;
    for (int i = 0; i < 12; i++) { vec4 t = texture2D(tColor, clamp(q, 0.0, 1.0)); vec2 e = (q - uSunUV) * vec2(uAspect, 1.0); sh += wt * (1.0 - step(0.06, t.a)) * exp(-dot(e, e) * 9.0); tot += wt; wt *= 0.95; q += d / 12.0; }
    vec2 e0 = (vUv - uSunUV) * vec2(uAspect, 1.0);
    sh = sh / tot * exp(-dot(e0, e0) * 1.6) * uShaft;
  }
  gl_FragColor = vec4(ao, sh, 0.0, 1.0);
}`;

/* v8 bloom: bright-pass at 1/4 res keyed on the surface class in the colour alpha, then a separable blur */
const FS_BRIGHT = `
uniform sampler2D tColor; uniform vec2 uTexelIn; uniform float uNight;
varying vec2 vUv;
vec3 tap(vec2 uv) {
  vec4 c = texture2D(tColor, uv);
  float a = c.a, l = dot(c.rgb, vec3(0.299, 0.587, 0.114));
  float w = 0.0, th = 0.9;
  if (a < 0.06) { w = mix(0.7, 1.0, uNight); th = mix(0.93, 0.55, uNight); }                   // sky: sun / moon / bright cloud tops
  else if (a < 0.2) { w = 0.0; }                                               // particles
  else if (a < 0.34) { w = 0.0; }                                              // terrain
  else if (a < 0.45) { w = 1.0; th = 0.78; }                                   // snow sparkle / ice glint / sparks
  else if (a < 0.72) { w = 0.3 * uNight; th = 0.72; }                         // props
  else if (a < 0.85) { w = uNight; th = 0.42; }                                // glow surfaces (lit only at night)
  else { w = uNight * 0.35; th = 0.8; }                                        // riders
  return c.rgb * w * smoothstep(th, th + 0.25, l);
}
void main() {
  vec2 o = uTexelIn;
  vec3 c = tap(vUv + vec2(-o.x, -o.y)) + tap(vUv + vec2(o.x, -o.y)) + tap(vUv + vec2(-o.x, o.y)) + tap(vUv + vec2(o.x, o.y));
  gl_FragColor = vec4(c * 0.25, 1.0);
}`;
const FS_BLUR = `
uniform sampler2D tSrc; uniform vec2 uDir;
varying vec2 vUv;
void main() {
  vec3 c = texture2D(tSrc, vUv).rgb * 0.227;
  c += (texture2D(tSrc, vUv + uDir * 1.385).rgb + texture2D(tSrc, vUv - uDir * 1.385).rgb) * 0.316;
  c += (texture2D(tSrc, vUv + uDir * 3.231).rgb + texture2D(tSrc, vUv - uDir * 3.231).rgb) * 0.070;
  gl_FragColor = vec4(c, 1.0);
}`;
const st = {
  renderer: null, scene: null, camera: null, rtColor: null, rtData: null, rtShadow: null, postScene: null, postCam: null, postMat: null,
  w: 1, h: 1, pr: 1, time: 0, dt: 0, boilT: 0, speed: 0, speedTarget: 0, sky: null, clouds: [], backs: [], hemi: null, sun: null,
  particles: null, snow: null, trails: null, halos: null, pools: null, animated: [], quality: 'high', hasData: true, shadows: true, inited: false,
  night: false, lights: [], stats: { calls: 0, tris: 0 }, shadowCam: null, focus: null, focusSet: 0, terrainMeshes: [], noCast: [], rs: 1, terrainScanT: 99, fogNear: 450, fogFar: 9000
};

function makeRT(w, h, msaa) {
  const opts = { minFilter: T.LinearFilter, magFilter: T.LinearFilter, format: T.RGBAFormat, depthBuffer: true, stencilBuffer: false };
  let rt;
  if (msaa && T.WebGLMultisampleRenderTarget) { rt = new T.WebGLMultisampleRenderTarget(w, h, opts); rt.samples = 4; }
  else rt = new T.WebGLRenderTarget(w, h, opts);
  rt.texture.generateMipmaps = false;
  return rt;
}

function initPost() {
  const r = st.renderer;
  const isGL2 = !!(r.capabilities && r.capabilities.isWebGL2);
  st.rtColor = makeRT(2, 2, isGL2);
  // v13: depth comes along with the colour pass (WebGL2), so the scene is no longer drawn a second time for it
  st.canDepth = isGL2;
  if (isGL2) { const d = new T.DepthTexture(2, 2, T.UnsignedIntType); d.format = T.DepthFormat; d.minFilter = d.magFilter = T.NearestFilter; st.rtColor.depthTexture = d; }
  st.hasData = st.canDepth && st.quality !== 'low';
  st.rtShadow = new T.WebGLRenderTarget(1024, 1024, { minFilter: T.NearestFilter, magFilter: T.NearestFilter, format: T.RGBAFormat, depthBuffer: true, stencilBuffer: false });
  st.rtShadow.texture.generateMipmaps = false;
  shared.uShadow.value = st.rtShadow.texture;
  st.shadowCam = new T.OrthographicCamera(-45, 45, 45, -45, 1, 700);
  st.focus = new T.Vector3();
  st.postMat = new T.ShaderMaterial({
    uniforms: {
      tColor: { value: st.rtColor.texture }, tDepth: { value: st.rtColor.depthTexture || null }, tFx: { value: null }, uNoise: { value: noiseTex },
      uTexel: { value: new T.Vector2(1, 1) }, uSeed: { value: 0 }, uThick: { value: 0.8 }, uNear: { value: 0.3 }, uFar: { value: 3000 }, uMB: { value: 0 }, uReproj: { value: new T.Matrix4() },
      uSpeed: { value: 0 }, uTime: { value: 0 }, uAspect: { value: 0.5 }, uPR: { value: 1 }, uHasData: { value: 1 }, uPost: { value: 1 }, uNight: shared.uNight,
      uInk: { value: new T.Color(PAL.ink) }, uSunTint: { value: new T.Vector3(1, 0.8, 0.5) }
    },
    vertexShader: VS_QUAD, fragmentShader: FS_POST, depthTest: false, depthWrite: false
  });
  const pu = st.postMat.uniforms;
  st.rtBloomA = new T.WebGLRenderTarget(2, 2, { minFilter: T.LinearFilter, magFilter: T.LinearFilter, format: T.RGBAFormat, depthBuffer: false, stencilBuffer: false });
  st.rtBloomB = st.rtBloomA.clone(); st.rtBloomA.texture.generateMipmaps = st.rtBloomB.texture.generateMipmaps = false;
  pu.tBloom = { value: st.rtBloomB.texture }; pu.uBloomK = { value: 0 }; pu.uSunUV = { value: new T.Vector2(-9, -9) }; pu.uSunK = { value: 0 };
  pu.uGrade = { value: 1 }; pu.uCA = { value: 0 }; pu.uTexelIn = { value: new T.Vector2() };
  st.rtFx = st.rtBloomA.clone(); st.rtFx.texture.generateMipmaps = false; pu.tFx.value = st.rtFx.texture;
  st.fxMat = new T.ShaderMaterial({ uniforms: { tColor: pu.tColor, tDepth: pu.tDepth, uSunUV: pu.uSunUV, uNear: pu.uNear, uFar: pu.uFar, uAspect: pu.uAspect, uShaft: { value: 0 }, uFocal: { value: 1 } }, vertexShader: VS_QUAD, fragmentShader: FS_FX, depthTest: false, depthWrite: false });
  st.brightMat = new T.ShaderMaterial({ uniforms: { tColor: { value: st.rtColor.texture }, uTexelIn: { value: new T.Vector2() }, uNight: shared.uNight },
    vertexShader: VS_QUAD, fragmentShader: FS_BRIGHT, depthTest: false, depthWrite: false });
  st.blurMat = new T.ShaderMaterial({ uniforms: { tSrc: { value: null }, uDir: { value: new T.Vector2() } }, vertexShader: VS_QUAD, fragmentShader: FS_BLUR, depthTest: false, depthWrite: false });
  st.postScene = new T.Scene();
  const q = new T.Mesh(new T.PlaneGeometry(2, 2), st.postMat); q.frustumCulled = false;
  st.postScene.add(q); st.postQuad = q;
  st.postCam = new T.OrthographicCamera(-1, 1, 1, -1, 0, 1);
}

function syncSize() {
  const r = st.renderer, v = r.getDrawingBufferSize(_v2);
  const w = Math.max(2, Math.round(v.x * st.rs)), h = Math.max(2, Math.round(v.y * st.rs));
  if (w !== st.w || h !== st.h) {
    st.w = w; st.h = h;
    st.rtColor.setSize(w, h); st.rtFx.setSize(Math.max(2, w >> 1), Math.max(2, h >> 1));
    const bw = Math.max(2, w >> 2), bh = Math.max(2, h >> 2);
    st.rtBloomA.setSize(bw, bh); st.rtBloomB.setSize(bw, bh);
    st.brightMat.uniforms.uTexelIn.value.set(1 / w, 1 / h);
    st.postMat.uniforms.uTexel.value.set(1 / w, 1 / h);
    st.postMat.uniforms.uAspect.value = w / h;
  }
  const pr = r.getPixelRatio() * st.rs;
  st.pr = pr; shared.uPR.value = pr; st.postMat.uniforms.uPR.value = pr;
  const sc = h * 0.5 / Math.tan(((st.camera && st.camera.fov) || 60) * Math.PI / 360);
  for (const o of [st.particles, st.snow]) if (o) o.material.uniforms.uScale.value = sc;
}
const _v2 = new T.Vector2(), _sunW = new T.Vector3(), _sunC = new T.Vector3();
const _clear = new T.Color();

/* --- real shadow map around the focus point (rider), props + riders cast, terrain + props receive */
const _sR = new T.Vector3(), _sU = new T.Vector3(), _sF = new T.Vector3(), _sP = new T.Vector3();
function scanTerrain() {
  st.terrainMeshes.length = 0; st.noCast.length = 0;
  st.scene.traverse(o => { if (!o.isMesh) return; if (o.material === terrainMat) st.terrainMeshes.push(o); else if (o.name === 'scatter_lo' || o.name === 'scatter_far' || o.name === 'props_lo' || o.userData.noCast) st.noCast.push(o); });
}
function shadowPass(r, scene, cam) {
  const S = st.quality === 'low' ? 30 : 42;
  const sc = st.shadowCam;
  sc.left = -S; sc.right = S; sc.top = S; sc.bottom = -S;
  // focus: explicit (game) or a point ahead of the camera
  if (st.focusSet <= 0) {
    cam.getWorldDirection(_sF); _sF.y = 0; if (_sF.lengthSq() < 1e-6) _sF.set(0, 0, 1); _sF.normalize();
    st.focus.copy(cam.position).addScaledVector(_sF, 14); st.focus.y = cam.position.y - 4;
  }
  const L = shared.uSunDir.value;
  _sF.copy(L).negate();
  _sR.set(0, 1, 0).cross(_sF); if (_sR.lengthSq() < 1e-6) _sR.set(1, 0, 0); _sR.normalize();
  _sU.copy(_sF).cross(_sR).normalize();
  const tex = (2 * S) / st.rtShadow.width;
  const a = Math.round(st.focus.dot(_sR) / tex) * tex, b = Math.round(st.focus.dot(_sU) / tex) * tex, c = st.focus.dot(_sF);
  _sP.set(0, 0, 0).addScaledVector(_sR, a).addScaledVector(_sU, b).addScaledVector(_sF, c);
  sc.position.copy(_sP).addScaledVector(L, 350);
  sc.up.copy(_sU);
  sc.lookAt(_sP);
  sc.near = 1; sc.far = 700;
  sc.updateProjectionMatrix(); sc.updateMatrixWorld(true);
  shared.uShadowM.value.multiplyMatrices(sc.projectionMatrix, sc.matrixWorldInverse);
  shared.uShadowTex.value.set(1 / st.rtShadow.width, 1 / st.rtShadow.height);
  st.terrainScanT += st.dt;
  if (st.terrainScanT > 1.5) { st.terrainScanT = 0; scanTerrain(); }
  const tm = st.terrainMeshes.concat(st.noCast); const vis = [];
  for (let i = 0; i < tm.length; i++) { vis.push(tm[i].visible); tm[i].visible = false; }
  const bg = scene.background; scene.background = null;
  scene.overrideMaterial = shadowDepthMat;
  r.setClearColor(0xffffff, 1);
  r.setRenderTarget(st.rtShadow); r.clear(); r.render(scene, sc);
  scene.overrideMaterial = null; scene.background = bg;
  for (let i = 0; i < tm.length; i++) tm[i].visible = vis[i];
  shared.uShadowOn.value = 1;
}

/* nearest lamps light the snow, props and rider for real (night) */
const _lpick = [];
function pickLights() {
  shared.uLN.value = 0; if (!st.night || !st.lights.length || st.quality === 'low') return;
  const f = st.focusSet > 0 ? st.focus : shared.uCamPos.value; _lpick.length = 0;
  for (let i = 0; i < st.lights.length; i++) { const L = st.lights[i], dx = L.x - f.x, dy = L.y - f.y, dz = L.z - f.z, d = Math.sqrt(dx * dx + dy * dy + dz * dz) - (L.r || 12); if (d < 60) _lpick.push([d, L]); }
  _lpick.sort((a, b) => a[0] - b[0]);
  for (let i = 0; i < 4; i++) {
    const p = shared.uLP.value[i], c = shared.uLC.value[i], e = _lpick[i]; if (!e) { p.set(0, -1e4, 0, 1); c.set(0, 0, 0); continue; }
    const L = e[1], k = Math.max(0, Math.min(1, (60 - e[0]) / 25)) * (_lpick[4] ? Math.max(0, Math.min(1, (_lpick[4][0] - e[0]) / 6)) : 1); // fades in and out, no popping
    _clear.set(L.color != null ? L.color : 0xFFD27A); p.set(L.x, L.y, L.z, (L.r || 12) * 1.9 + 6); c.set(_clear.r * 0.80 * k, _clear.g * 0.56 * k, _clear.b * 0.36 * k);
  }
  shared.uLN.value = 1;
}
const _vp = new T.Matrix4(), _pvp = new T.Matrix4(), _ivp = new T.Matrix4(); let _pvpOk = false;
function render(dt) {
  if (!st.inited) return;
  const r = st.renderer, scene = st.scene, cam = st.camera;
  govern(dt);
  syncSize();
  const pu = st.postMat.uniforms;
  cam.updateMatrixWorld();
  shared.uCamPos.value.setFromMatrixPosition(cam.matrixWorld);
  pickLights();
  const mask = cam.layers.mask;
  const oldTarget = r.getRenderTarget();
  r.getClearColor(_clear); const cl = _clear.getHex(), oldAlpha = r.getClearAlpha();
  const oldAuto = r.autoClear; r.autoClear = true;
  // 0) shadow map
  if (_shadowMat) _shadowMat.visible = !st.shadows;
  if (st.shadows) shadowPass(r, scene, cam); else shared.uShadowOn.value = 0;
  // 1) colour + depth (everything, including backdrop / particles on layer 1)
  cam.layers.mask = mask | 2;
  r.setClearColor(shared.uFogCol.value, 0);
  r.setRenderTarget(st.rtColor); r.clear(); r.render(scene, cam);
  st.stats.calls = r.info.render.calls; st.stats.tris = r.info.render.triangles;
  cam.layers.mask = mask;
  // sun / moon on screen
  _sunW.copy(shared.uSunDir.value); cam.getWorldDirection(_sunC);
  const facing = _sunW.dot(_sunC); let sunK = 0;
  if (facing > 0.05 && st.quality !== 'low') {
    _sunW.multiplyScalar(1000).add(shared.uCamPos.value).project(cam);
    const sx = _sunW.x * 0.5 + 0.5, sy = _sunW.y * 0.5 + 0.5; pu.uSunUV.value.set(sx, sy);
    const out = Math.max(Math.max(-sx, sx - 1), Math.max(-sy, sy - 1));
    sunK = Math.max(0, 1 - Math.max(0, out) * 2.2) * Math.min(1, (facing - 0.05) * 4);
  }
  pu.uSunK.value = st.night ? sunK * 0.35 : sunK;
  pu.uSunTint.value.set(...(st.night ? [0.42, 0.56, 0.95] : [1.0, 0.78, 0.48]));
  // 2) contact shading + light shafts (half size)
  const q = st.postQuad;
  pu.uNear.value = cam.near; pu.uFar.value = cam.far;
  if (st.hasData) {
    st.fxMat.uniforms.uShaft.value = sunK * (st.night ? 0.24 : 0.34); st.fxMat.uniforms.uFocal.value = 1 / Math.tan(cam.fov * Math.PI / 360);
    q.material = st.fxMat; r.setRenderTarget(st.rtFx); r.render(st.postScene, st.postCam);
  }
  // 2b) bloom (medium / high)
  const bloomOn = st.quality !== 'low';
  if (bloomOn) {
    q.material = st.brightMat; r.setRenderTarget(st.rtBloomA); r.render(st.postScene, st.postCam);
    const bu = st.blurMat.uniforms; q.material = st.blurMat;
    const bw = st.rtBloomA.width, bh = st.rtBloomA.height, spread = st.night ? 1.6 : 1.25;
    const pass = (src, dst, x, y) => { bu.tSrc.value = src.texture; bu.uDir.value.set(x, y); r.setRenderTarget(dst); r.render(st.postScene, st.postCam); };
    pass(st.rtBloomA, st.rtBloomB, spread / bw, 0); pass(st.rtBloomB, st.rtBloomA, 0, spread / bh);
    pass(st.rtBloomA, st.rtBloomB, spread * 2.4 / bw, 0); pass(st.rtBloomB, st.rtBloomA, 0, spread * 2.4 / bh);
    pu.tBloom.value = st.rtBloomA.texture;
  }
  q.material = st.postMat;
  pu.uBloomK.value = bloomOn ? (st.night ? 1.0 : 0.45) : 0;
  pu.uCA.value = st.speed;
  // camera motion since the last frame, for the blur (scaled to a 1/60 s shutter, so slow frames don't smear more)
  _vp.multiplyMatrices(cam.projectionMatrix, cam.matrixWorldInverse);
  _ivp.copy(_vp).invert(); pu.uReproj.value.multiplyMatrices(_pvpOk ? _pvp : _vp, _ivp);
  pu.uMB.value = st.quality === 'high' && _pvpOk ? Math.min(1, st.speed * 1.6) * 0.6 * Math.min(1, (1 / 60) / Math.max(dt || 0.016, 0.004)) : 0;
  _pvp.copy(_vp); _pvpOk = true;
  // 3) composite
  pu.uHasData.value = st.hasData ? 1 : 0;
  r.setRenderTarget(oldTarget && oldTarget !== st.rtColor ? oldTarget : null);
  r.render(st.postScene, st.postCam);
  r.setClearColor(cl, oldAlpha); r.autoClear = oldAuto;
  if (st.focusSet > 0) st.focusSet--;
  if (!st.checked && st.frame > 3) { // a phone that can't resolve depth loses only the effects that need it
    st.checked = true; const gl = r.getContext(); let e = 0; for (let i = 0; i < 6; i++) { const x = gl.getError(); if (!x) break; e = x; }
    if (e === 1282 || e === 1286) { st.canDepth = st.hasData = false; const c = makeRT(st.w, st.h, true); st.rtColor.dispose(); st.rtColor = c; pu.tColor.value = c.texture; st.brightMat.uniforms.tColor.value = c.texture; pu.tDepth.value = null; }
  }
}

/* v13 frame-rate governor: if the phone can't hold its frame rate the picture gets a little softer instead of slower.
   Steps are remembered, so the next session starts where this one settled. */
const GOV = { t: 0, n: 0, sum: 0, bad: 0, good: 0, lvl: 0, wait: 2, tried: 0, on: true, best: 0, SC: [1, 0.86, 0.72, 0.6] };
try { GOV.lvl = Math.max(0, Math.min(3, +(localStorage.getItem('pocketShred.gov') || 0))) | 0; } catch (e) { }
st.rs = GOV.SC[GOV.lvl];
let _rafT = 0;
function setGov(l) { GOV.lvl = l; st.rs = GOV.SC[l]; GOV.wait = 1.5; GOV.bad = GOV.good = 0; try { localStorage.setItem('pocketShred.gov', String(l)); } catch (e) { } }
function govern() {
  const now = performance.now(), ft = now - _rafT; _rafT = now;
  if (!GOV.on || ft > 120 || ft < 2) return;           // tab was away, or a test is stepping by hand
  if (GOV.wait > 0) { GOV.wait -= ft / 1000; GOV.n = GOV.sum = 0; return; }
  GOV.sum += ft; if (++GOV.n < 45) return;
  const avg = GOV.sum / GOV.n; GOV.n = GOV.sum = 0;
  if (avg > 19.5) { GOV.good = 0;
    if (GOV.tried && avg > GOV.before * 0.93) { setGov(GOV.from); GOV.on = false; return; } // dropping pixels didn't help (low power mode caps at 30): keep the sharp picture
    if (++GOV.bad >= 2 && GOV.lvl < 3) { if (!GOV.tried) GOV.from = GOV.lvl; GOV.before = avg; GOV.tried = 1; setGov(GOV.lvl + 1); }
  } else { GOV.bad = 0; GOV.tried = 0; if (avg < 17.4 && ++GOV.good > 40 && GOV.lvl > 0) setGov(GOV.lvl - 1); }
}

function resize(w, h, pixelRatio) {
  if (!st.inited) return;
  const pr = Math.min(pixelRatio || window.devicePixelRatio || 1, st.quality === 'low' ? 1.0 : 1.5);
  st.renderer.setPixelRatio(pr);
  st.renderer.setSize(w, h, false);
  if (st.camera && st.camera.isPerspectiveCamera) { st.camera.aspect = w / h; st.camera.updateProjectionMatrix(); }
  syncSize();
}

/* ------------------------------------------------------------------ sky: gradient, sun / moon, stars, aurora */
const VS_SKY = `varying vec3 vDir; void main(){ vec4 wp = modelMatrix * vec4(position,1.0); vDir = position; gl_Position = projectionMatrix * viewMatrix * wp; }`;
const FS_SKY = `
uniform sampler2D uNoise; uniform vec3 cTop, cMid, cHor, cLow, cSun, cGlow; uniform vec3 sunDir; uniform float uTime, uNight;
varying vec3 vDir;
float hash(vec2 p) { return fract(sin(dot(p, vec2(12.9898, 78.233))) * 43758.5453); }
void main() {
  vec3 d = normalize(vDir);
  float az = atan(d.x, d.z);
  float e = d.y;
  vec3 c = mix(cHor, cMid, smoothstep(0.0, 0.22, e));
  c = mix(c, cTop, smoothstep(0.15, 0.8, e));
  // haze band hugging the horizon
  c = mix(c, cHor * 1.04, (1.0 - smoothstep(0.0, 0.06, abs(e))) * 0.5);
  if (e < 0.0) c = mix(c, cLow, smoothstep(0.0, -0.1, e));
  float s = max(dot(d, sunDir), 0.0);
  // sun (day) or moon (night)
  c += cGlow * (pow(s, 6.0) * 0.28 + pow(s, 60.0) * 0.45) * (1.0 - 0.6 * uNight);
  float disc = smoothstep(0.99935, 0.99950, s);
  if (uNight > 0.5) {
    // moon: disc with soft craters + terminator
    vec2 mq = vec2(dot(d, normalize(cross(sunDir, vec3(0.0, 1.0, 0.0)))), d.y - sunDir.y) * 90.0;
    float cr = texture2D(uNoise, mq * 0.35 + 0.3).r;
    vec3 moon = cSun * (0.86 + 0.18 * smoothstep(0.35, 0.65, cr));
    c = mix(c, moon, disc);
    // stars
    vec2 g = vec2(az * 95.0, asin(clamp(e, -1.0, 1.0)) * 95.0);
    vec2 cell = floor(g); float h = hash(cell);
    vec2 off = vec2(hash(cell + 7.1), hash(cell + 3.3)) * 0.6 + 0.2;
    float dd = length(fract(g) - off);
    float tw = 0.6 + 0.4 * sin(uTime * (1.5 + h * 4.0) + h * 50.0);
    float star = step(0.86, h) * (1.0 - smoothstep(0.04, 0.12 + 0.1 * step(0.985, h), dd)) * tw * smoothstep(0.02, 0.2, e);
    c += vec3(0.95, 0.97, 1.0) * star * (0.6 + 0.6 * step(0.97, h));
    // aurora ribbon
    float band = texture2D(uNoise, vec2(d.x * 0.3 + d.z * 0.22 + uTime * 0.004, 0.2)).r;
    float ay = 0.22 + 0.12 * band;
    float au = smoothstep(0.12, 0.0, abs(e - ay)) * smoothstep(0.35, 0.65, texture2D(uNoise, vec2(d.x * 1.1 - d.z * 0.7 - uTime * 0.01, e * 2.0)).g);
    au *= smoothstep(0.3, 0.6, texture2D(uNoise, vec2(d.z * 0.25 - d.x * 0.1 + uTime * 0.003, 0.7)).r);
    c += vec3(0.10, 0.55, 0.45) * au * 0.28 + vec3(0.25, 0.1, 0.5) * au * 0.1 * smoothstep(ay, ay + 0.1, e);
  } else {
    float sunSide = pow(s, 3.0);
    c = mix(c, vec3(1.0, 0.80, 0.55), sunSide * (1.0 - smoothstep(-0.02, 0.4, e)) * 0.55);
    c = mix(c, cSun, disc);
    c += cGlow * (smoothstep(0.9975, 0.9990, s) * 0.35 + pow(s, 400.0) * 0.6);
  }
  // clouds: two drifting decks, lit on the side that faces the sun or moon, thin edges glowing in front of it
  if (e > 0.015) {
    vec2 q = d.xz / (e + 0.16), sq = normalize(sunDir.xz + 1e-4) * 0.10;
    vec2 u1 = q * 0.115 + uTime * vec2(0.0011, 0.0006);
    float w = texture2D(uNoise, u1 * 0.5 + 0.2).g * 0.05;
    float n1 = texture2D(uNoise, u1 + w).r * 0.58 + texture2D(uNoise, u1 * 2.7 + w * 3.0).g * 0.28 + texture2D(uNoise, u1 * 7.9).b * 0.14;
    float n2 = texture2D(uNoise, u1 + w + sq * 0.5).r * 0.58 + texture2D(uNoise, (u1 + sq * 0.22) * 2.7 + w * 3.0).g * 0.42;
    float den = smoothstep(0.50, 0.70, n1) * smoothstep(0.015, 0.11, e) * (1.0 - 0.35 * smoothstep(0.5, 0.9, e));
    float litC = clamp((n1 - n2) * 3.4 + 0.55, 0.0, 1.0) * (1.0 - 0.35 * smoothstep(0.62, 0.85, n1));
    vec3 hi = mix(vec3(1.0, 0.95, 0.88), cGlow * 0.95, uNight), lo = mix(vec3(0.50, 0.58, 0.76), vec3(0.055, 0.085, 0.19), uNight);
    vec3 cl = mix(lo, hi, litC * mix(1.0, 0.55, uNight)); cl += cGlow * pow(s, 8.0) * (1.0 - den) * 0.8;
    c = mix(c, mix(cl, cHor, 0.55 * (1.0 - smoothstep(0.03, 0.22, e))), den * 0.92);
    float ci = texture2D(uNoise, q * vec2(0.05, 0.16) + uTime * 0.0004).g * texture2D(uNoise, q * vec2(0.11, 0.42) + 0.4).r;
    c = mix(c, hi, smoothstep(0.30, 0.55, ci) * smoothstep(0.1, 0.3, e) * (1.0 - den) * mix(0.35, 0.10, uNight));
  }
  float g2 = texture2D(uNoise, vec2(az * 3.0, d.y * 3.0)).b;
  c *= 0.99 + 0.02 * g2;
  gl_FragColor = vec4(c, 0.0);
}`;

function canvasTex(w, h, draw, opts) {
  const cv = document.createElement('canvas'); cv.width = w; cv.height = h;
  const ctx = cv.getContext('2d'); draw(ctx, w, h);
  const t = new T.CanvasTexture(cv);
  t.anisotropy = 2;
  const pot = v => (v & (v - 1)) === 0;
  if (!pot(w) || !pot(h)) { t.minFilter = T.LinearFilter; t.generateMipmaps = false; }
  if (opts && opts.repeat) { t.wrapS = T.RepeatWrapping; }
  t.userData = { draw, canvas: cv };
  return t;
}

function wobblyPath(ctx, pts, close) {
  ctx.beginPath(); ctx.moveTo(pts[0][0], pts[0][1]);
  for (let i = 1; i < pts.length; i++) {
    const a = pts[i - 1], b = pts[i];
    ctx.quadraticCurveTo(a[0], a[1], (a[0] + b[0]) / 2, (a[1] + b[1]) / 2);
  }
  const l = pts[pts.length - 1]; ctx.lineTo(l[0], l[1]);
  if (close) ctx.closePath();
}

/* painted far-range strip: jagged peaks with sunlit white faces + cobalt shade faces, rock ribs, foothill forest
   band below. Tiles horizontally (wraps 360°). Top of texture = sky (transparent). */
function mountainTex(seed, L) {
  return canvasTex(1024, 256, (ctx, W, H) => {
    const r = rng(seed), base = H * L.base, nz = noiseTex.image.data, pk = [];
    const nx = (x, y, c) => nz[((((y | 0) % 256 + 256) % 256) * 256 + (((x | 0) % 256 + 256) % 256)) * 4 + c] / 255;
    for (let i = 0; i < L.peaks; i++) pk.push([(i + 0.2 + r() * 0.6) / L.peaks, 0.35 + r() * 0.65, 0.05 + r() * 0.08]);
    const top = new Float32Array(W);
    for (let x = 0; x < W; x++) { const u = x / W; let y = 0.12 + 0.06 * Math.sin(u * TAU * 4 + seed);
      for (const p of pk) { let du = Math.abs(u - p[0]); du = Math.min(du, 1 - du); const t = Math.max(0, 1 - du / p[2]); y = Math.max(y, p[1] * (t * 0.75 + t * t * 0.25)); }
      y += (nx(x * 2, seed, 1) - 0.5) * 0.12 * (0.4 + y) + (nx(x * 5, seed + 40, 2) - 0.5) * 0.035; top[x] = base - Math.max(0.03, y) * base * 0.95; }
    const im = ctx.createImageData(W, H), D = im.data, A = [new T.Color(L.lit), new T.Color(L.shade), new T.Color(L.rock), new T.Color(L.forest)];
    const hh = (x, y) => { const a = nx(x * 1.0 + y * 0.35, y * 0.7, 0), b = nx(x * 2 - y * 0.5, y * 1.6 + 60, 1); return (1 - Math.abs(a * 2 - 1)) * 0.65 + b * 0.35; };
    for (let x = 0; x < W; x++) for (let y = Math.max(0, top[x] | 0); y < H; y++) {
      const o = (y * W + x) * 4, d = (y - top[x]) / base, sl = (top[(x + 6) % W] - top[(x + W - 6) % W]) / 12;
      const g = (hh(x + 1, y) - hh(x - 1, y)) * 5.5 + sl * 0.55 * Math.max(0, 1 - d * 2.2), lit = Math.max(0, Math.min(1, 0.5 - g)), rk = Math.max(0, Math.min(1, (hh(x, y) - 0.5) * 3.2 + d * 0.9 + Math.abs(sl) * 0.25));
      const fo = Math.max(0, Math.min(1, (y - base * 0.86 + (nx(x * 3, y * 3, 1) - 0.5) * 30) / 14));
      const c = _tc.copy(A[1]).lerp(A[0], lit).lerp(A[2], rk * (0.75 - lit * 0.35)).lerp(A[3], fo);
      D[o] = c.r * 255; D[o + 1] = c.g * 255; D[o + 2] = c.b * 255; D[o + 3] = 255; }
    ctx.putImageData(im, 0, 0);
  }, { repeat: true });
}
const _tc = new T.Color();

const BACK_LAYERS = [
  // radius (unit sky), height, base (texture frac), virtual distance m, base altitude m, peaks, rough, colours
  // v8: lower, crisper, more contrasted ranges (they sat too tall and milky behind the bigger cone)
  { R: 0.975, h: 0.15, D: 16000, alt: -300, peaks: 7, rough: 0.012, base: 0.55, lit: '#EEF3FF', shade: '#94A9E2', snowShade: '#BACAF2', rock: '#7F93CF', forest: '#8EA5DE', haze: '#A9C8F2', ink: 'rgba(70,90,160,0.45)' },
  { R: 0.93, h: 0.13, D: 11000, alt: -250, peaks: 9, rough: 0.018, base: 0.58, lit: '#FAFBFF', shade: '#7189D8', snowShade: '#A5B8EE', rock: '#5569B9', forest: '#6E88D0', haze: '#A9C8F2', ink: 'rgba(50,60,130,0.55)' },
  { R: 0.88, h: 0.11, D: 7500, alt: -200, peaks: 12, rough: 0.024, base: 0.62, lit: '#FFFFFF', shade: '#5A70C8', snowShade: '#93A9EA', rock: '#3D4D9C', forest: '#4F68B4', haze: '#A9C8F2', ink: 'rgba(34,26,51,0.65)' },
];
function buildSky() {
  const g = new T.Group(); g.name = 'ART.sky';
  const skyMat = new T.ShaderMaterial({
    uniforms: {
      uNoise: { value: noiseTex }, uTime: shared.uTime, uNight: shared.uNight,
      cTop: { value: col(LOOK.day.skyTop).clone() }, cMid: { value: col(LOOK.day.skyMid).clone() }, cHor: { value: col(LOOK.day.skyHor).clone() }, cLow: { value: col(LOOK.day.skyLow).clone() },
      cSun: { value: col(LOOK.day.sunCol).clone() }, cGlow: { value: col(LOOK.day.sunGlow).clone() },
      sunDir: { value: SUN_DIR.clone() }
    }, vertexShader: VS_SKY, fragmentShader: FS_SKY, side: T.BackSide, depthWrite: false, fog: false
  });
  st.skyMat = skyMat;
  const sky = new T.Mesh(new T.SphereGeometry(1, 32, 16), skyMat);
  sky.renderOrder = -100; sky.frustumCulled = false; g.add(sky);
  BACK_LAYERS.forEach((L, i) => {
    const t = mountainTex(101 + i * 17, L);
    t.repeat.set(i === 0 ? 2 : 3, 1);
    const m = keepAlpha(new T.MeshBasicMaterial({ map: t, alphaTest: 0.5, side: T.BackSide, depthWrite: false, fog: false, color: 0xffffff, transparent: false }));
    const cyl = new T.Mesh(new T.CylinderGeometry(L.R, L.R, L.h, 64, 1, true), m);
    cyl.rotation.y = i * 1.3;
    cyl.renderOrder = -90 + i; cyl.frustumCulled = false; g.add(cyl);
    cyl.userData.L = L;
    st.backs.push(cyl);
  });
  g.traverse(o => o.layers.set(1));
  return g;
}

/* ------------------------------------------------------------------ particles */
const VS_PUFF = `
attribute vec3 aColor; attribute float aSize; attribute float aKind; attribute float aRot;
uniform float uScale;
varying vec3 vCol; varying float vKind; varying float vRot; varying float vD;
void main(){
  vCol = aColor; vKind = aKind; vRot = aRot;
  vec4 mv = modelViewMatrix * vec4(position, 1.0);
  vD = -mv.z;
  gl_PointSize = clamp(aSize * uScale / max(-mv.z, 0.1), 0.0, 160.0) * smoothstep(0.6, 2.0, -mv.z);
  gl_Position = projectionMatrix * mv;
}`;
const FS_PUFF = `
uniform vec3 uInk, uShadeCol; uniform float uNight;
varying vec3 vCol; varying float vKind; varying float vRot; varying float vD;
void main(){
  vec2 p = gl_PointCoord * 2.0 - 1.0;
  float cs = cos(vRot), sn = sin(vRot);
  vec2 q = vec2(cs * p.x - sn * p.y, sn * p.x + cs * p.y);
  vec3 c = vCol;
  float al = 1.0;
  if (vKind < 0.5 || vKind > 4.5) { // snow: soft lit powder, finer and denser for spray, big and thin for landing clouds
    float d = length(p) + (vKind > 4.5 && vKind < 5.5 ? 0.0 : 0.16 * sin(atan(p.y, p.x) * 3.0 + vRot * 2.0));
    if (d > 1.0) discard;
    float t = clamp(0.6 - (p.x * 0.25 + p.y) * 0.55, 0.0, 1.0);
    c = mix(c * uShadeCol, c, t);
    al = pow(1.0 - d, vKind > 4.5 && vKind < 5.5 ? 0.8 : 1.4) * (vKind > 4.5 && vKind < 5.5 ? 0.95 : vKind > 5.5 ? 0.42 : 0.6);
  } else if (vKind < 1.5) { // spark: four point star with hot core
    float d = pow(abs(q.x), 0.55) + pow(abs(q.y), 0.55);
    if (d > 1.0) discard;
    c = mix(vec3(1.0, 1.0, 0.92), c, smoothstep(0.15, 0.6, d));
  } else if (vKind < 2.5) { // confetti
    if (abs(q.x) > 0.9 || abs(q.y) > 0.45) discard;
    c *= 1.0 - step(0.3, abs(q.y)) * 0.25;
  } else if (vKind < 3.5) { // dirt clod
    float d = length(p) + 0.18 * sin(atan(q.y, q.x) * 3.0);
    if (d > 1.0) discard;
    c *= clamp(0.62 - (q.x * 0.3 + p.y) * 0.5, 0.25, 1.0) * mix(vec3(0.8), vec3(0.35, 0.36, 0.5), uNight); al = 1.0 - smoothstep(0.8, 1.0, d);
  } else if (vKind < 4.5) { // boost ring
    float d = length(p);
    if (d > 1.0 || d < 0.55) discard;
    c = mix(c, vec3(1.0), 1.0 - smoothstep(0.55, 0.7, d));
  }
  gl_FragColor = vec4(c, al);
}`;

const PN = 2400;
const pp = { pos: new Float32Array(PN * 3), vel: new Float32Array(PN * 3), life: new Float32Array(PN), max: new Float32Array(PN),
  size0: new Float32Array(PN), kind: new Float32Array(PN), rot: new Float32Array(PN), spin: new Float32Array(PN), head: 0, active: 0 };
function buildParticles() {
  const g = new T.BufferGeometry();
  g.setAttribute('position', new T.BufferAttribute(pp.pos, 3).setUsage(T.DynamicDrawUsage));
  g.setAttribute('aColor', new T.BufferAttribute(new Float32Array(PN * 3), 3).setUsage(T.DynamicDrawUsage));
  g.setAttribute('aSize', new T.BufferAttribute(new Float32Array(PN), 1).setUsage(T.DynamicDrawUsage));
  g.setAttribute('aKind', new T.BufferAttribute(pp.kind, 1).setUsage(T.DynamicDrawUsage));
  g.setAttribute('aRot', new T.BufferAttribute(pp.rot, 1).setUsage(T.DynamicDrawUsage));
  const m = new T.ShaderMaterial({ uniforms: { uScale: { value: 400 }, uInk: { value: col(PAL.ink) }, uShadeCol: { value: new T.Color('#A6BBF4') }, uNight: shared.uNight }, vertexShader: VS_PUFF, fragmentShader: FS_PUFF, transparent: true, depthWrite: false }); keepAlpha(m);
  const pts = new T.Points(g, m); pts.frustumCulled = false; pts.layers.set(1); pts.name = 'ART.particles'; pts.renderOrder = 5;
  return pts;
}
const KIND = { snow: 0, spark: 1, confetti: 2, dirt: 3, boost: 4, spray: 5, powder: 6, land: 6 };
const CONF = ['#E0322A', '#FFD12A', '#2F78EA', '#1B7A50', '#F7866A', '#FFFFFF', '#F6B623', '#FF3FA4'];
const _pr = rng(4242);
const _pc = new T.Color();
function emit(k, x, y, z, vx, vy, vz, life, size, c) {
  const i = pp.head; pp.head = (pp.head + 1) % PN;
  pp.pos[i * 3] = x; pp.pos[i * 3 + 1] = y; pp.pos[i * 3 + 2] = z;
  pp.vel[i * 3] = vx; pp.vel[i * 3 + 1] = vy; pp.vel[i * 3 + 2] = vz;
  pp.max[i] = pp.life[i] = life; pp.size0[i] = size; pp.kind[i] = k; pp.rot[i] = _pr() * 6.28; pp.spin[i] = (_pr() - 0.5) * (k === 2 ? 14 : 3);
  const a = st.particles.geometry.attributes.aColor.array; a[i * 3] = c.r; a[i * 3 + 1] = c.g; a[i * 3 + 2] = c.b;
  pp.active = PN;
}
function snowCol() { return st.night ? _pc.setRGB(0.62, 0.72, 1.0) : _pc.setRGB(1, 1, 1); }
function puff(position, kind, velocity, scale) {
  if (!st.particles || !position) return;
  const k = KIND[kind] != null ? KIND[kind] : 0, r = _pr, s = scale || 1;
  const vx = velocity ? velocity.x : 0, vy = velocity ? velocity.y : 0, vz = velocity ? velocity.z : 0;
  if (k === 6) { // landing powder burst: ring of big puffs + spray
    const n = Math.round(14 * Math.min(2.5, s));
    for (let j = 0; j < n; j++) {
      const a = j / n * 6.283 + r() * 0.4, sp = (3 + r() * 4) * Math.sqrt(s);
      emit(6, position.x + Math.cos(a) * 1.0, position.y + 0.1 + r() * 0.2, position.z + Math.sin(a) * 1.0,
        vx * 0.2 + Math.cos(a) * sp * 1.2, 0.8 + r() * 1.4 * s, vz * 0.2 + Math.sin(a) * sp * 1.2, 0.6 + r() * 0.5, (0.3 + r() * 0.34) * Math.sqrt(s), snowCol());
    }
    for (let j = 0; j < n * 2; j++) {
      const a = r() * 6.283, sp = (4 + r() * 7) * Math.sqrt(s);
      emit(5, position.x, position.y + 0.2, position.z, vx * 0.3 + Math.cos(a) * sp, 3 + r() * 5, vz * 0.3 + Math.sin(a) * sp, 0.5 + r() * 0.5, 0.07 + r() * 0.09, snowCol());
    }
    return;
  }
  const n = [7, 9, 16, 7, 5, 10][k];
  for (let j = 0; j < n; j++) {
    const spd = [2.5, 7, 6, 3.5, 2, 5][k];
    const c = k === 0 || k === 5 ? snowCol() : k === 1 ? col(r() < 0.5 ? PAL.yellow : '#FFF6C8') : k === 2 ? col(CONF[(r() * CONF.length) | 0]) : k === 3 ? col(r() < 0.5 ? PAL.dirt : PAL.slush) : col(r() < 0.5 ? PAL.yellow : PAL.neon);
    emit(k, position.x + (r() - 0.5) * 0.6, position.y + r() * 0.4, position.z + (r() - 0.5) * 0.6,
      vx * 0.35 + (r() - 0.5) * spd, vy * 0.35 + r() * spd * (k === 2 ? 1.2 : 0.7) + (k === 4 ? 0 : 1), vz * 0.35 + (r() - 0.5) * spd,
      [0.9, 0.45, 2.4, 0.8, 0.5, 0.6][k] * (0.7 + r() * 0.6) , [0.3, 0.32, 0.22, 0.12, 0.45, 0.1][k] * (0.6 + r() * 0.8) * s, c);
  }
}
/* continuous board spray: call every frame while carving / braking. amount 0..1, side = +1/-1 spray direction
   (optional: default sprays opposite to the turn). Emission is rate-based (per second) so frame rate independent. */
let _sprayAcc = 0;
const _sv = new T.Vector3();
function spray(position, velocity, amount, kind) {
  if (!st.particles || !position) return;
  amount = Math.max(0, Math.min(1, amount == null ? 1 : amount));
  _sprayAcc += amount * (st.quality === 'low' ? 45 : 110) * Math.max(st.dt, 1 / 120);
  const k = kind === 'dirt' ? 3 : 5, r = _pr;
  const vx = velocity ? velocity.x : 0, vy = velocity ? velocity.y : 0, vz = velocity ? velocity.z : 0;
  const sp = Math.hypot(vx, vz) || 1;
  // perpendicular to travel (both sides, biased by the carve)
  const px = -vz / sp, pz = vx / sp;
  while (_sprayAcc >= 1) {
    _sprayAcc -= 1;
    const side = r() < 0.5 ? -1 : 1, out = (1.5 + r() * 4) * (0.4 + amount);
    const c = k === 3 ? col(r() < 0.5 ? PAL.dirt : PAL.slush) : snowCol();
    emit(k, position.x + (r() - 0.5) * 0.5, position.y + 0.05 + r() * 0.2, position.z + (r() - 0.5) * 0.5,
      vx * 0.45 + px * side * out + (r() - 0.5), vy * 0.3 + 1.6 + r() * 3.2 * amount, vz * 0.45 + pz * side * out + (r() - 0.5),
      0.35 + r() * 0.45, (k === 3 ? 0.035 : 0.05) + r() * 0.07 * (0.5 + amount), c);
    if (r() < 0.04 * amount) emit(6, position.x, position.y + 0.3, position.z, vx * 0.5 + px * side * out * 0.5, 1.2 + r(), vz * 0.5 + pz * side * out * 0.5, 0.5 + r() * 0.4, 0.3 + r() * 0.35 * amount, snowCol());
  }
}
function updateParticles(dt) {
  if (!st.particles || !pp.active) return;
  const g = st.particles.geometry, sz = g.attributes.aSize.array;
  let any = 0;
  for (let i = 0; i < PN; i++) {
    if (pp.life[i] <= 0) { sz[i] = 0; continue; }
    any = 1;
    pp.life[i] -= dt;
    const k = pp.kind[i], f = Math.max(0, pp.life[i] / pp.max[i]);
    const grav = k === 0 ? 2 : k === 2 ? 1.6 : k === 4 ? 0 : k === 5 ? 11 : k === 6 ? 1.2 : 14;
    const drag = k === 2 ? 2.2 : k === 0 ? 2.4 : k === 6 ? 2.8 : k === 5 ? 1.2 : 0.6;
    pp.vel[i * 3 + 1] -= grav * dt;
    const dd = Math.exp(-drag * dt);
    pp.vel[i * 3] *= dd; pp.vel[i * 3 + 1] *= k === 2 ? Math.exp(-3 * dt) : k === 6 ? dd : 1; pp.vel[i * 3 + 2] *= dd;
    pp.pos[i * 3] += pp.vel[i * 3] * dt; pp.pos[i * 3 + 1] += pp.vel[i * 3 + 1] * dt; pp.pos[i * 3 + 2] += pp.vel[i * 3 + 2] * dt;
    pp.rot[i] += pp.spin[i] * dt;
    const grow = k === 0 ? (1.0 + (1 - f)) * Math.min(1, f * 4) : k === 6 ? (1.0 + (1 - f) * 1.6) * Math.min(1, f * 3) : k === 4 ? (1 + (1 - f) * 1.2) * Math.min(1, f * 3) : Math.min(1, f * 3);
    sz[i] = pp.size0[i] * grow;
  }
  if (!any) pp.active = 0;
  g.attributes.position.needsUpdate = true; g.attributes.aSize.needsUpdate = true; g.attributes.aColor.needsUpdate = true;
  g.attributes.aKind.needsUpdate = true; g.attributes.aRot.needsUpdate = true;
}

/* ------------------------------------------------------------------ trick / speed trails (camera-facing ribbons) */
const TR_MAX = 12, TR_N = 36;
const VS_TRAIL = `attribute vec4 aCol; varying vec4 vCol; varying float vV; attribute float aV;
void main(){ vCol = aCol; vV = aV; gl_Position = projectionMatrix * viewMatrix * vec4(position, 1.0); }`;
const FS_TRAIL = `varying vec4 vCol; varying float vV;
void main(){ float core = 1.0 - smoothstep(0.15, 0.55, abs(vV)); vec3 c = mix(vCol.rgb, vec3(1.0), core * 0.7);
  float a = vCol.a * (1.0 - smoothstep(0.75, 1.0, abs(vV))); if (a < 0.02) discard; gl_FragColor = vec4(c, a); }`;
const trails = {};
let _trailIdx = 0;
function buildTrails() {
  const n = TR_MAX * TR_N * 2;
  const g = new T.BufferGeometry();
  g.setAttribute('position', new T.BufferAttribute(new Float32Array(n * 3), 3).setUsage(T.DynamicDrawUsage));
  g.setAttribute('aCol', new T.BufferAttribute(new Float32Array(n * 4), 4).setUsage(T.DynamicDrawUsage));
  const v = new Float32Array(n); for (let i = 0; i < n; i++) v[i] = i % 2 ? 1 : -1;
  g.setAttribute('aV', new T.BufferAttribute(v, 1));
  const idx = [];
  for (let t = 0; t < TR_MAX; t++) for (let i = 0; i < TR_N - 1; i++) { const a = (t * TR_N + i) * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
  g.setIndex(idx);
  const m = new T.ShaderMaterial({ vertexShader: VS_TRAIL, fragmentShader: FS_TRAIL, transparent: true, depthWrite: false, side: T.DoubleSide });
  keepAlpha(m);
  const mesh = new T.Mesh(g, m); mesh.frustumCulled = false; mesh.layers.set(1); mesh.renderOrder = 8; mesh.name = 'ART.trails';
  return mesh;
}
/* ART.trail(id, position, on, color?, width?) - call every frame per emitter (e.g. 'p1_l','p1_r' for board tips,
   or a hand). While `on` is truthy, points are appended; the ribbon then fades out on its own (~0.5 s). */
function trail(id, position, on, color, width) {
  let t = trails[id];
  if (!t) {
    if (Object.keys(trails).length >= TR_MAX) { // recycle the oldest idle trail
      let oldest = null; for (const k in trails) if (!oldest || trails[k].last < trails[oldest].last) oldest = k;
      const slot = trails[oldest].slot; delete trails[oldest]; t = trails[id] = { slot, pts: [], last: st.time };
    } else t = trails[id] = { slot: _trailIdx++, pts: [], last: st.time };
  }
  t.color = col(color || '#FFD12A'); t.width = width || 0.35;
  if (on && position) {
    let last = t.pts[t.pts.length - 1];
    if (last && (last.p.distanceToSquared(position) > 64 || st.time - t.last > 0.25)) { t.pts.length = 0; last = null; } // teleport / restart
    if (!last || last.p.distanceToSquared(position) > 0.04 || st.time - last.t > 0.03) {
      t.pts.push({ p: position.clone(), t: st.time, f: st.frame || 0 });
      if (t.pts.length > TR_N) t.pts.shift();
    } else last.p.copy(position);
    t.last = st.time;
  }
}
const _tv = new T.Vector3(), _tt = new T.Vector3(), _ts = new T.Vector3();
function updateTrails(cam) {
  if (!st.trails) return;
  const g = st.trails.geometry, P = g.attributes.position.array, C = g.attributes.aCol.array;
  const life = 0.4;
  for (const id in trails) {
    const t = trails[id];
    const ageOf = q => Math.max(st.time - q.t, ((st.frame || 0) - q.f) / 60);
    while (t.pts.length && ageOf(t.pts[0]) > life) t.pts.shift();
    const base = t.slot * TR_N * 2, n = t.pts.length;
    for (let i = 0; i < TR_N; i++) {
      const j = Math.min(i, n - 1);
      const a = (base + i * 2) * 3, ca = (base + i * 2) * 4;
      if (n < 2) { for (let k = 0; k < 6; k++) P[a + k] = 0; C[ca + 3] = C[ca + 7] = 0; continue; }
      const p = t.pts[j].p, q = t.pts[Math.min(n - 1, j + 1)].p, o = t.pts[Math.max(0, j - 1)].p;
      _tt.subVectors(q, o).normalize();
      _tv.subVectors(cam.position, p).normalize();
      _ts.crossVectors(_tt, _tv).normalize();
      const age = Math.min(1, ageOf(t.pts[j]) / life), w = t.width * (1 - age) * Math.min(1, j / 3 + 0.2);
      P[a] = p.x + _ts.x * w; P[a + 1] = p.y + _ts.y * w; P[a + 2] = p.z + _ts.z * w;
      P[a + 3] = p.x - _ts.x * w; P[a + 4] = p.y - _ts.y * w; P[a + 5] = p.z - _ts.z * w;
      const cd = p.distanceTo(cam.position), al = (1 - age) * 0.9 * (i < n ? 1 : 0) * Math.max(0, Math.min(1, (cd - 6) / 10));
      for (const o2 of [0, 4]) { C[ca + o2] = t.color.r; C[ca + o2 + 1] = t.color.g; C[ca + o2 + 2] = t.color.b; C[ca + o2 + 3] = al; }
    }
  }
  g.attributes.position.needsUpdate = true; g.attributes.aCol.needsUpdate = true;
}

/* ------------------------------------------------------------------ v13 carved line in the snow behind the rider */
const TK_N = 260, tk = { i: 0, n: 0, last: new T.Vector3(0, -1e5, 0), on: false, mesh: null };
const VS_TRACK = `attribute vec3 aT; varying vec3 vT; varying float vZ; varying vec3 vW;
void main(){ vT = aT; vW = position; vec4 mv = viewMatrix * vec4(position, 1.0); vZ = -mv.z; gl_Position = projectionMatrix * mv; }`;
const FS_TRACK = `uniform sampler2D uNoise; uniform vec3 uSunC, uAmbS; uniform float uTwo, uExp; varying vec3 vT; varying float vZ; varying vec3 vW;
void main(){ float x = vT.x, a = abs(x); if (uTwo > 0.5) a = abs(a - 0.62) * 2.2;
  float n = texture2D(uNoise, vW.xz * 0.9).b - 0.5; a += n * 0.22;
  float groove = 1.0 - smoothstep(0.42, 0.66, a), lip = smoothstep(0.55, 0.74, a) * (1.0 - smoothstep(0.8, 1.0, a));
  float al = max(groove * 0.62, lip * 0.26) * vT.y * (1.0 - smoothstep(60.0, 110.0, vZ)); if (al < 0.01) discard;
  vec3 sh = 1.0 - exp(-uAmbS * vec3(0.78, 0.9, 1.05) * uExp), hi = 1.0 - exp(-(uSunC * 0.85 + uAmbS) * uExp);
  gl_FragColor = vec4(mix(hi, sh, groove * (0.75 + 0.5 * x * (uTwo > 0.5 ? 0.0 : 1.0))), al); }`;
function buildTrack() {
  const g = new T.BufferGeometry(), idx = [];
  g.setAttribute('position', new T.BufferAttribute(new Float32Array(TK_N * 6), 3).setUsage(T.DynamicDrawUsage)); g.setAttribute('aT', new T.BufferAttribute(new Float32Array(TK_N * 6), 3).setUsage(T.DynamicDrawUsage));
  for (let i = 0; i < TK_N; i++) { const a = i * 2, b = ((i + 1) % TK_N) * 2; idx.push(a, a + 1, b, a + 1, b + 1, b); }
  g.setIndex(idx);
  const m = keepAlpha(new T.ShaderMaterial({ uniforms: { uNoise: shared.uNoise, uSunC: shared.uSunC, uAmbS: shared.uAmbS, uExp: shared.uExp, uTwo: { value: 0 } }, vertexShader: VS_TRACK, fragmentShader: FS_TRACK, transparent: true, depthWrite: false, side: T.DoubleSide, polygonOffset: true, polygonOffsetFactor: -3, polygonOffsetUnits: -6 }));
  m.transparent = true; const mesh = new T.Mesh(g, m); mesh.frustumCulled = false; mesh.layers.set(1); mesh.renderOrder = 2; mesh.name = 'ART.track'; return mesh;
}
function track(p, v, on, width, two, k) {
  const M = window.MAP; if (!tk.mesh || !M || !M.height) return;
  const P = tk.mesh.geometry.attributes.position.array, A = tk.mesh.geometry.attributes.aT.array, put = (i, br) => {
    const l = Math.hypot(v.x, v.z) || 1, rx = -v.z / l * width, rz = v.x / l * width, o = i * 6;
    for (const s of [0, 1]) { const x = p.x + rx * (s ? 1 : -1), z = p.z + rz * (s ? 1 : -1); P[o + s * 3] = x; P[o + s * 3 + 1] = Math.max(M.height(x, z), p.y - 0.4) + 0.05; P[o + s * 3 + 2] = z; A[o + s * 3] = s ? 1 : -1; A[o + s * 3 + 1] = br; } };
  if (!on) { if (tk.on) { put(tk.i, 0); tk.i = (tk.i + 1) % TK_N; tk.on = false; A[tk.i * 6 + 1] = A[tk.i * 6 + 4] = 0; flushTrack(); } return; }
  tk.mesh.material.uniforms.uTwo.value = two ? 1 : 0;
  const d = tk.last.distanceTo(p);
  if (!tk.on || d > 12) { put(tk.i, 0); tk.i = (tk.i + 1) % TK_N; tk.on = true; tk.last.copy(p); put(tk.i, k); }
  else { put(tk.i, k); if (d > 0.7) { tk.last.copy(p); tk.i = (tk.i + 1) % TK_N; put(tk.i, k); } }
  // the ring's seam: the slot after the head is the oldest point, moved onto the head and faded out
  const n = (tk.i + 1) % TK_N; for (let e = 0; e < 6; e++) P[n * 6 + e] = P[tk.i * 6 + e]; A[n * 6 + 1] = A[n * 6 + 4] = 0;
  const n2 = (n + 1) % TK_N; A[n2 * 6 + 1] = A[n2 * 6 + 4] = 0;
  flushTrack();
}
function flushTrack() { const g = tk.mesh.geometry; g.attributes.position.needsUpdate = true; g.attributes.aT.needsUpdate = true; }

/* ------------------------------------------------------------------ v13 ground clutter: grass tufts, stones and twigs, instanced round the camera */
const CL = { sets: [], x: 1e9, z: 1e9, R: 52, S: 4.5 };
function buildClutter() {
  const blades = () => { const pb = new PB(5); pb.fine = true; pb.kind0 = 0; for (let i = 0; i < 9; i++) { const a = i * 2.4, h = 0.35 + pb.r() * 0.45, r = 0.06 + pb.r() * 0.16; pb.add(G.cone(3), i % 3 ? '#8A7440' : '#5F5A33', Math.sin(a) * r, h * 0.45, Math.cos(a) * r, 0.028, h, 0.028, Math.cos(a) * 0.5, 0, -Math.sin(a) * 0.5); } return pb.geometry('body'); };
  const stones = () => { const pb = new PB(6); pb.add(cragGeo(1, 0), 'rock', 0, 0.06, 0, 0.3, 0.22, 0.24); pb.add(cragGeo(4, 0), 'rock2', 0.38, 0.02, 0.14, 0.15, 0.12, 0.13); pb.add(cragGeo(6, 0), 'rock3', -0.26, 0.01, 0.3, 0.1, 0.09, 0.12); return pb.geometry('body'); };
  const twigs = () => { const pb = new PB(7); pb.seg([-0.5, 0.04, 0], [0.45, 0.13, 0.1], 0.028, 'bark', 4); pb.seg([0.0, 0.08, 0.05], [0.25, 0.3, 0.32], 0.017, 'bark', 3); pb.seg([-0.2, 0.06, 0.02], [-0.35, 0.22, -0.24], 0.015, 'bark', 3); pb.sph(0.2, 'snow', 0.5, -0.04, -0.2, 1.3, 0.6, 1, 6); return pb.geometry('body'); };
  const lumps = () => { const pb = new PB(8); pb.add(cragGeo(2, 1), 'snow', 0, 0.02, 0, 0.36, 0.2, 0.3); pb.add(cragGeo(3, 0), 'snow', 0.4, 0, -0.2, 0.17, 0.12, 0.15); return pb.geometry('body'); };
  for (const mk of [blades, stones, twigs, lumps]) { const m = new T.InstancedMesh(mk(), propMat, 220); m.count = 0; m.frustumCulled = false; m.userData.noCast = true; m.name = 'ART.clutter'; st.scene.add(m); CL.sets.push(m); }
}
const _cm = new T.Matrix4(), _cn = new T.Vector3(), _cq = new T.Quaternion(), _cq2 = new T.Quaternion(), _cs = new T.Vector3(), _cP = new T.Vector3();
function updateClutter(x, z) {
  const M = window.MAP; if (!CL.sets.length || !M || !M.height || !M.surface || st.quality === 'low') return;
  if ((x - CL.x) ** 2 + (z - CL.z) ** 2 < 49) return; CL.x = x; CL.z = z;
  const n = [0, 0, 0, 0], S = CL.S, R = CL.R, i0 = Math.floor((x - R) / S), i1 = Math.ceil((x + R) / S), j0 = Math.floor((z - R) / S), j1 = Math.ceil((z + R) / S);
  for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) {
    const h = hash3(i, 5, j); if (h > 0.62) continue;
    const px = (i + 0.1 + hash3(i, 6, j) * 0.8) * S, pz = (j + 0.1 + hash3(i, 7, j) * 0.8) * S, d = Math.hypot(px - x, pz - z); if (d > R) continue;
    const sf = M.surface(px, pz); if (sf === 2 || sf === 4 || sf === 5) continue;
    let k = h < 0.13 ? 0 : h < 0.24 ? 1 : h < 0.3 ? 2 : 3; if (sf === 6) { if (h < 0.56) continue; k = 3; } if (sf === 3) k = 1;
    const m = CL.sets[k]; if (n[k] >= 220) continue;
    M.normal(px, pz, _cn); if (_cn.y < 0.6) continue;
    const s = (0.6 + hash3(i, 8, j) * 0.9) * Math.min(1, (R - d) / 9) * (sf === 6 ? 0.45 : 1);
    _cq.setFromUnitVectors(_Y, _cn); _cq2.setFromAxisAngle(_Y, h * 97); _cq.multiply(_cq2);
    m.setMatrixAt(n[k]++, _cm.compose(_cP.set(px, M.height(px, pz) - 0.03, pz), _cq, _cs.setScalar(s)));
  }
  CL.sets.forEach((m, k) => { m.count = n[k]; m.instanceMatrix.needsUpdate = true; });
}

/* ------------------------------------------------------------------ snowfall around the camera (GPU wrapped) */
const VS_SNOW = `
attribute float aSeed; uniform vec3 uCam; uniform float uTime, uScale, uWind;
varying float vA;
void main(){
  vec3 box = vec3(60.0, 36.0, 60.0);
  vec3 p = position;
  p.y -= uTime * (1.2 + aSeed * 1.2);
  p.x += sin(uTime * 0.7 + aSeed * 30.0) * 1.2 + uTime * 0.6;
  p.z += cos(uTime * 0.5 + aSeed * 20.0) * 0.8;
  p = mod(p - uCam + box * 0.5, box) - box * 0.5 + uCam;
  vec4 mv = viewMatrix * vec4(p, 1.0);
  float d = -mv.z;
  vA = smoothstep(1.0, 4.0, d) * (1.0 - smoothstep(22.0, 30.0, d));
  gl_PointSize = (0.07 + aSeed * 0.08) * uScale / max(d, 0.5) * vA;
  gl_Position = projectionMatrix * mv;
}`;
const FS_SNOW = `
uniform vec3 uCol; varying float vA;
void main(){ vec2 p = gl_PointCoord * 2.0 - 1.0; if (dot(p, p) > 1.0 || vA < 0.05) discard; gl_FragColor = vec4(uCol, vA * 0.85 * (1.0 - dot(p, p))); }`;
function buildSnow() {
  const n = 500, r = rng(77), pos = new Float32Array(n * 3), seed = new Float32Array(n);
  for (let i = 0; i < n; i++) { pos[i * 3] = r() * 60; pos[i * 3 + 1] = r() * 36; pos[i * 3 + 2] = r() * 60; seed[i] = r(); }
  const g = new T.BufferGeometry();
  g.setAttribute('position', new T.BufferAttribute(pos, 3)); g.setAttribute('aSeed', new T.BufferAttribute(seed, 1));
  const m = new T.ShaderMaterial({ uniforms: { uCam: { value: new T.Vector3() }, uTime: shared.uTime, uScale: { value: 400 }, uWind: { value: 0 }, uCol: { value: new T.Color(1, 1, 1) } }, vertexShader: VS_SNOW, fragmentShader: FS_SNOW, transparent: true, depthWrite: false }); keepAlpha(m);
  const p = new T.Points(g, m); p.frustumCulled = false; p.layers.set(1); p.name = 'ART.snowfall'; p.renderOrder = 6;
  g.setDrawRange(0, 260);
  return p;
}

/* ------------------------------------------------------------------ night lights: halos + ground pools (instanced) */
const VS_HALO = `
attribute vec3 aPos; attribute vec3 aCol; attribute float aSize;
uniform float uOn, uTime;
varying vec3 vCol; varying vec2 vUv; varying float vF;
void main() {
  vCol = aCol; vUv = position.xy;
  vec4 mv = viewMatrix * vec4(aPos, 1.0);
  float d = -mv.z;
  float fl = 0.92 + 0.08 * sin(uTime * 3.0 + aPos.x * 0.7 + aPos.z * 0.3);
  float s = aSize * fl * (1.0 + smoothstep(60.0, 400.0, d) * 1.5);
  mv.xy += position.xy * s;
  mv.z += 0.6;
  vF = 1.0 - smoothstep(500.0, 1400.0, d);
  gl_Position = projectionMatrix * mv * uOn;
}`;
const FS_HALO = `
varying vec3 vCol; varying vec2 vUv; varying float vF;
void main() {
  float r = length(vUv);
  if (r > 1.0) discard;
  float core = 1.0 - smoothstep(0.0, 0.16, r);
  float glow = pow(1.0 - r, 2.2);
  vec3 c = vCol * glow * 1.1 + vec3(1.0, 0.97, 0.9) * core;
  float rays = pow(max(0.0, 1.0 - abs(vUv.y) * 12.0), 2.0) * (1.0 - r) * 0.35;
  gl_FragColor = vec4((c + vCol * rays) * vF, 1.0);
}`;
const VS_POOL = `
attribute vec3 aPos; attribute vec3 aCol; attribute float aSize; attribute vec3 aNrm;
uniform float uOn;
varying vec3 vCol; varying vec2 vUv; varying float vF;
void main() {
  vCol = aCol; vUv = position.xy;
  vec3 n = normalize(aNrm);
  vec3 t = normalize(cross(n, abs(n.x) < 0.9 ? vec3(1.0, 0.0, 0.0) : vec3(0.0, 0.0, 1.0)));
  vec3 b = cross(n, t);
  vec3 wp = aPos + (t * position.x + b * position.y) * aSize + n * 0.25;
  vec4 mv = viewMatrix * vec4(wp, 1.0);
  vF = 1.0 - smoothstep(250.0, 700.0, -mv.z);
  gl_Position = projectionMatrix * mv * uOn;
}`;
const FS_POOL = `
varying vec3 vCol; varying vec2 vUv; varying float vF;
void main() {
  float r = length(vUv);
  if (r > 1.0) discard;
  float k = pow(1.0 - r, 1.6);
  float band = mix(0.8, 1.0, step(0.45, 1.0 - r));
  gl_FragColor = vec4(vCol * vec3(1.0, 0.72, 0.42) * k * band * 0.42 * vF, 1.0); // polish: warmer pools (additive on moonlit snow went white)
}`;
function buildLightMesh(kind, lights) {
  const n = Math.max(1, lights.length);
  const g = new T.InstancedBufferGeometry();
  const q = new T.PlaneGeometry(2, 2);
  g.index = q.index; g.attributes.position = q.attributes.position;
  const aPos = new Float32Array(n * 3), aCol = new Float32Array(n * 3), aSize = new Float32Array(n), aNrm = new Float32Array(n * 3);
  const M = window.MAP, c = new T.Color(), nv = new T.Vector3();
  lights.forEach((L, i) => {
    c.set(L.color != null ? L.color : 0xFFD27A);
    aCol[i * 3] = c.r; aCol[i * 3 + 1] = c.g; aCol[i * 3 + 2] = c.b;
    const R = L.r || 12;
    if (kind === 'halo') { aPos[i * 3] = L.x; aPos[i * 3 + 1] = L.y; aPos[i * 3 + 2] = L.z; aSize[i] = Math.max(1.4, Math.min(6.0, R * 0.24)); }
    else {
      let gy = L.y - 4; nv.set(0, 1, 0);
      if (M && typeof M.height === 'function') { try { gy = M.height(L.x, L.z); if (typeof M.normal === 'function') M.normal(L.x, L.z, nv); } catch (e) { } }
      if (L.y - gy > R * 1.2) { aSize[i] = 0; } else aSize[i] = R * 1.25; // polish: wider warm pools so towns glow at night
      aPos[i * 3] = L.x; aPos[i * 3 + 1] = gy; aPos[i * 3 + 2] = L.z;
      aNrm[i * 3] = nv.x; aNrm[i * 3 + 1] = nv.y; aNrm[i * 3 + 2] = nv.z;
    }
  });
  g.setAttribute('aPos', new T.InstancedBufferAttribute(aPos, 3));
  g.setAttribute('aCol', new T.InstancedBufferAttribute(aCol, 3));
  g.setAttribute('aSize', new T.InstancedBufferAttribute(aSize, 1));
  if (kind !== 'halo') g.setAttribute('aNrm', new T.InstancedBufferAttribute(aNrm, 3));
  g.instanceCount = lights.length;
  const m = new T.ShaderMaterial({ uniforms: { uOn: { value: 1 }, uTime: shared.uTime }, vertexShader: kind === 'halo' ? VS_HALO : VS_POOL, fragmentShader: kind === 'halo' ? FS_HALO : FS_POOL,
    transparent: true, depthWrite: false, blending: T.AdditiveBlending, polygonOffset: kind !== 'halo', polygonOffsetFactor: -2, polygonOffsetUnits: -4 });
  { m.blending = T.CustomBlending; m.blendEquation = T.AddEquation; m.blendSrc = T.OneFactor; m.blendDst = T.OneFactor; m.blendEquationAlpha = T.AddEquation; m.blendSrcAlpha = T.ZeroFactor; m.blendDstAlpha = T.OneFactor; }
  const mesh = new T.Mesh(g, m); mesh.frustumCulled = false; mesh.layers.set(1); mesh.renderOrder = kind === 'halo' ? 9 : 3; mesh.name = 'ART.' + kind;
  return mesh;
}
function setLights(lights) {
  st.lights = Array.isArray(lights) ? lights : [];
  for (const k of ['halos', 'pools']) if (st[k]) { if (st[k].parent) st[k].parent.remove(st[k]); st[k].geometry.dispose(); st[k] = null; }
  if (!st.night || !st.scene || !st.lights.length) return;
  st.halos = buildLightMesh('halo', st.lights); st.pools = buildLightMesh('pool', st.lights);
  st.scene.add(st.pools); st.scene.add(st.halos);
}

/* ------------------------------------------------------------------ day / night */
function applyLook() {
  const L = st.night ? LOOK.night : LOOK.day;
  shared.uSunDir.value.copy(L.light);
  shared.uSunC.value.fromArray(L.sun); shared.uAmbS.value.fromArray(L.amb); shared.uAmbG.value.fromArray(L.gnd); shared.uExp.value = L.exp;
  shared.uEnvTop.value.set(L.skyMid).multiplyScalar(st.night ? 0.8 : 1); shared.uEnvHor.value.set(L.skyHor);
  shared.uRim.value.set(L.rim); shared.uNight.value = L.night; shared.uGlow.value = L.glow;
  shared.uFogCol.value.set(st.fogColorOverride && !st.night ? st.fogColorOverride : L.fog); shared.uFogSun.value.set(L.fogSun);
  shared.uInk.value.set(L.ink); if (st.postMat) st.postMat.uniforms.uInk.value.set(L.ink);
  shared.uFogMax.value = st.night ? 0.80 : 0.80;
  if (st.skyMat) {
    const u = st.skyMat.uniforms;
    u.cTop.value.set(L.skyTop); u.cMid.value.set(L.skyMid); u.cHor.value.set(L.skyHor); u.cLow.value.set(L.skyLow);
    u.cSun.value.set(L.sunCol); u.cGlow.value.set(L.sunGlow); u.sunDir.value.copy(L.light);
  }
  for (const b of st.backs) b.material.color.set(L.back);
  if (st.snow) { st.snow.material.uniforms.uCol.value.fromArray(L.snowfall); st.snow.geometry.setDrawRange(0, st.night ? 500 : 260); }
  if (st.particles) st.particles.material.uniforms.uShadeCol.value.set(st.night ? '#5B6CB0' : '#A6BBF4');
  if (st.scene && st.scene.fog) st.scene.fog.color.copy(shared.uFogCol.value);
  if (st.sun) { st.sun.position.copy(L.light).multiplyScalar(100); st.sun.intensity = st.night ? 0.25 : 0.8; st.sun.color.set(st.night ? '#9DB4FF' : '#FFF6E0'); }
  if (st.hemi) { st.hemi.intensity = st.night ? 0.3 : 0.8; st.hemi.color.set(st.night ? '#40548F' : '#DDEBFF'); }
}
function setNight(on, lights) {
  st.night = !!on;
  applyLook();
  if (lights !== undefined) st.lights = Array.isArray(lights) ? lights : [];
  setLights(st.lights);
}

/* ------------------------------------------------------------------ init / update */
function init(renderer, scene, camera) {
  st.renderer = renderer; st.scene = scene; st.camera = camera;
  if (!st.inited) {
    initPost();
    st.sky = buildSky(); st.particles = buildParticles(); st.snow = buildSnow(); st.trails = buildTrails(); tk.mesh = buildTrack();
    st.hemi = new T.HemisphereLight(0xDDEBFF, 0x8FA6EC, 0.8);
    st.sun = new T.DirectionalLight(0xFFF6E0, 0.8); st.sun.position.copy(SUN_DIR).multiplyScalar(100);
  }
  for (const o of [st.sky, st.particles, st.snow, st.trails, tk.mesh, st.hemi, st.sun]) scene.add(o);
  scene.fog = new T.Fog(LOOK.day.fog, 300, 3000);
  scene.background = null;
  renderer.autoClear = true;
  if (renderer.getPixelRatio() > 1.5) renderer.setPixelRatio(1.5);
  st.inited = true;
  setFog(st.fogNear, st.fogFar);
  applyLook();
  syncSize();
  if (document.fonts && document.fonts.load) {
    const redo = () => { for (const t of textTextures) { const c = t.userData.canvas; t.userData.draw(c.getContext('2d'), c.width, c.height); t.needsUpdate = true; } };
    document.fonts.load('64px "Lilita One"').then(redo).catch(() => {});
    if (document.fonts.ready) document.fonts.ready.then(redo).catch(() => {});
  }
}
function setFog(near, far, color) {
  st.fogNear = near || 450; st.fogFar = far || 9000; // polish: 3.8 km cone needs far haze (was 3000: everything past 1 km went milky)
  shared.uFogStart.value = st.fogNear * 0.15;
  shared.uFogDen.value = 3.0 / st.fogFar;
  if (color) st.fogColorOverride = color;
  if (st.scene && st.scene.fog) { st.scene.fog.near = st.fogNear; st.scene.fog.far = st.fogFar * 1.6; }
  if (st.inited) applyLook();
}

const _cp = new T.Vector3();
function update(dt, camera) {
  dt = Math.min(Math.max(dt || 0, 0), 0.1);
  st.dt = dt; st.frame = (st.frame || 0) + 1;
  st.time += dt; shared.uTime.value = st.time;
  const cam = camera || st.camera;
  if (cam && st.sky) {
    cam.getWorldPosition(_cp);
    const R = (cam.far || 3000) * 0.92;
    st.sky.position.copy(_cp);
    st.sky.scale.setScalar(R);
    // painted ranges: drop below the horizon as the camera climbs (virtual distance + altitude per layer)
    for (const b of st.backs) {
      const L = b.userData.L;
      b.position.y = L.h * 0.5 - L.h * (1 - L.base) + L.R * Math.max(-0.6, (L.alt - _cp.y) / L.D);
    }
    st.sky.updateMatrixWorld(true);
    if (st.snow) st.snow.material.uniforms.uCam.value.copy(_cp);
  }
  st.boilT += dt;
  if (st.boilT > 0.125) { st.boilT = 0; st.postMat.uniforms.uSeed.value = (st.postMat.uniforms.uSeed.value + 0.37 + Math.random() * 0.2) % 1; }
  st.speed += (st.speedTarget - st.speed) * Math.min(1, dt * 5);
  st.postMat.uniforms.uSpeed.value = st.speed; st.postMat.uniforms.uTime.value = st.time;
  updateParticles(dt);
  if (cam) updateTrails(cam);
  if (cam && window.MAP && window.MAP.root) { if (!CL.sets.length) buildClutter(); updateClutter(_cp.x, _cp.z); }
  for (let i = 0; i < st.animated.length; i++) {
    const o = st.animated[i];
    if (!o.parent) { if (o.userData._had) { st.animated.splice(i, 1); i--; } continue; }
    o.userData._had = 1;
    if (!o.visible) continue;
    if (!o.userData._wp) { o.updateMatrixWorld(true); o.userData._wp = o.getWorldPosition(new T.Vector3()); }
    if (cam && o.userData._wp.distanceToSquared(_cp) > 520 * 520) continue;
    o.userData.animate(st.time);
  }
}
function setSpeedFx(k) { st.speedTarget = Math.max(0, Math.min(1, k || 0)); }
function setShadowFocus(v) { if (!v || !st.focus) return; st.focus.set(v.x, v.y, v.z); st.focusSet = 3; }
function setQuality(q) {
  st.quality = q === 'low' ? 'low' : q === 'medium' ? 'medium' : 'high';
  st.hasData = st.canDepth !== false && st.quality !== 'low';
  st.shadows = st.quality !== 'low';
  if (st.rtShadow) st.rtShadow.setSize(st.quality === 'high' ? 1024 : 512, st.quality === 'high' ? 1024 : 512);
  if (st.postMat) st.postMat.uniforms.uPost.value = st.quality === 'low' ? 0 : 1;
  if (!st.shadows) shared.uShadowOn.value = 0;
  if (st.renderer && st.quality === 'low' && st.renderer.getPixelRatio() > 1) { const s = st.renderer.getSize(_v2); st.renderer.setPixelRatio(1); st.renderer.setSize(s.x, s.y, false); }
}

/* ------------------------------------------------------------------ terrain vertex colour */
const SURF = [
  ['#FBFCFF', '#F1F5FF'], // 0 snow (bright white, faint cool patches)
  ['#FFFFFF', '#F7F9FF'], // 1 powder
  ['#B6EBFF', '#86CDF2'], // 2 ice
  ['#8E5534', '#B98057'], // 3 dirt / slush
  ['#5E5A70', '#716C84'], // 4 road
  ['#9C5E34', '#B0703F'], // 5 wood
  ['#F6F9FF', '#EEF3FF'], // 6 groomed
].map(p => p.map(c => new T.Color(c)));
const _sc = new T.Color(), _rk = new T.Color('#3F4266'), _rk2 = new T.Color('#5E5F8C'), _warm = new T.Color('#FFF1DE');
function surfaceColor(id, slope, height, x, z, out) {
  out = out || new T.Color();
  const s = SURF[Math.max(0, Math.min(6, Math.round(id || 0)))];
  const n = vnoise2(x * 0.011, z * 0.011), n2 = vnoise2(x * 0.05 + 7, z * 0.05);
  out.copy(s[0]).lerp(s[1], Math.max(0, Math.min(1, n * 1.3 - 0.15)));
  if ((id === 0 || id === 1 || id === 6) && height < 200) out.lerp(_warm, (1 - Math.max(0, height) / 200) * 0.12);
  return out;
}
/* ------------------------------------------------------------------ geometry helpers / prop builder */
const BGU = () => T.BufferGeometryUtils;
function indexify(g) {
  if (!g.index) {
    const n = g.attributes.position.count, idx = new (n > 65535 ? Uint32Array : Uint16Array)(n);
    for (let i = 0; i < n; i++) idx[i] = i;
    g.setIndex(new T.BufferAttribute(idx, 1));
  }
  return g;
}
function prep(g) {
  indexify(g);
  const uv = g.attributes.uv ? g.attributes.uv.array.slice() : null;
  for (const k of Object.keys(g.attributes)) if (k !== 'position' && k !== 'normal') g.deleteAttribute(k);
  g.clearGroups(); g.userData = { uv };
  return g;
}
const GB = {};
function base(key, make) { if (GB[key]) return GB[key]; const g = prep(make()); g.userData.key = key; return (GB[key] = g); }

/* v13 surface kinds for the prop shader, worked out from the palette colour and the shape a part is made of */
const MAT_NAME = { rock: 1, rock2: 1, rock3: 1, concrete: 1, wood: 2, darkwood: 2, bark: 2, metal: 3, steel: 3, snow: 6, icing: 6, ice1: 8, ice2: 8, ice3: 8, glass: 8, tire: 0, ink: 0, green: 5, pine: 5 };
const _mc = {}, _hsl = {};
function matOf(c, key) {
  if (typeof c === 'function') return 5;
  let m = typeof c === 'string' && c in MAT_NAME ? MAT_NAME[c] : -1;
  if (m < 0) { const k = col(c), h = k.getHexString(); if (h in _mc) m = _mc[h]; else { k.getHSL(_hsl); const { h: H, s: S, l: L } = _hsl;
    m = L > 0.93 ? 6 : L < 0.14 ? 0 : S < 0.16 && L < 0.8 ? 3 : H > 0.02 && H < 0.11 && S > 0.15 && S < 0.62 && L < 0.55 ? 2 : 5; _mc[h] = m; } }
  if (m === 1 && (key === 'dode' || key === 'ico' || /^crag/.test(key || ''))) m = 4;
  return m;
}
/* bevelled box: 24 vertices like a plain box, edges are quads between the face corners, so shading rolls round the edge */
const BEV = (() => {
  const v = [], f = [];                       // v: [axis, sign, us, vs]
  const id = (a, s, u, w) => a * 8 + (s > 0 ? 4 : 0) + (u > 0 ? 2 : 0) + (w > 0 ? 1 : 0);
  for (let a = 0; a < 3; a++) for (const s of [-1, 1]) for (const u of [-1, 1]) for (const w of [-1, 1]) v.push([a, s, u, w]);
  const P = i => { const [a, s, u, w] = v[i], q = [0, 0, 0]; q[a] = s * 0.5; q[(a + 1) % 3] = u * 0.4; q[(a + 2) % 3] = w * 0.4; return q; };
  const tri = (i, j, k) => { const A = P(i), B = P(j), C = P(k), e = B.map((x, n) => x - A[n]), g = C.map((x, n) => x - A[n]);
    const N = [e[1] * g[2] - e[2] * g[1], e[2] * g[0] - e[0] * g[2], e[0] * g[1] - e[1] * g[0]], d = N[0] * (A[0] + B[0] + C[0]) + N[1] * (A[1] + B[1] + C[1]) + N[2] * (A[2] + B[2] + C[2]); if (d > 0) f.push(i, j, k); else f.push(i, k, j); };
  for (let a = 0; a < 3; a++) for (const s of [-1, 1]) { tri(id(a, s, -1, -1), id(a, s, 1, -1), id(a, s, 1, 1)); tri(id(a, s, -1, -1), id(a, s, 1, 1), id(a, s, -1, 1)); }
  // edges between face (a, s) and face (b = a + 1, t), running along c = a + 2
  for (let a = 0; a < 3; a++) { const b = (a + 1) % 3; for (const s of [-1, 1]) for (const t of [-1, 1]) { const A0 = id(a, s, t, -1), A1 = id(a, s, t, 1), B0 = id(b, t, -1, s), B1 = id(b, t, 1, s); tri(A0, A1, B1); tri(A0, B1, B0); } }
  for (const x of [-1, 1]) for (const y of [-1, 1]) for (const z of [-1, 1]) tri(id(0, x, y, z), id(1, y, z, x), id(2, z, x, y));
  return { v, f: new Uint16Array(f) };
})();
function bevelBox(w, h, d, b) {
  const pos = new Float32Array(72), nor = new Float32Array(72), k = [0.5 - b / w, 0.5 - b / h, 0.5 - b / d];
  BEV.v.forEach(([a, s, u, q], i) => { const B = (a + 1) % 3, C = (a + 2) % 3; pos[i * 3 + a] = s * 0.5; pos[i * 3 + B] = u * k[B]; pos[i * 3 + C] = q * k[C]; nor[i * 3 + a] = s; });
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.BufferAttribute(pos, 3)); g.setAttribute('normal', new T.BufferAttribute(nor, 3)); g.setIndex(new T.BufferAttribute(BEV.f, 1)); return g;
}
/* broken rock: a ball cut by random planes, so it has flat faces, sharp ridges and shelves */
function cragGeo(seed, detail, cuts) {
  return base('crag' + seed + '_' + detail, () => {
    let g = new T.IcosahedronGeometry(1, detail); const p = g.attributes.position.array, r = rng(900 + seed), pl = [];
    for (let i = 0; i < (cuts || 11); i++) { const z = r() * 2 - 1, a = r() * TAU, q = Math.sqrt(1 - z * z); pl.push([Math.cos(a) * q, z * 0.8, Math.sin(a) * q, 0.55 + r() * 0.3]); }
    for (let i = 0; i < p.length; i += 3) { let x = p[i], y = p[i + 1], z = p[i + 2];
      for (const c of pl) { const d = x * c[0] + y * c[1] + z * c[2] - c[3]; if (d > 0) { x -= c[0] * d; y -= c[1] * d; z -= c[2] * d; } }
      const n = 1 + (vnoise3(x * 3 + seed, y * 3, z * 3) - 0.5) * 0.16; p[i] = x * n; p[i + 1] = y * n; p[i + 2] = z * n; }
    g.deleteAttribute('uv'); g.computeVertexNormals(); return g;
  });
}
function prismGeo() {
  const A = [-0.5, 0, -0.5], B = [0.5, 0, -0.5], C = [0, 1, -0.5], D = [-0.5, 0, 0.5], E = [0.5, 0, 0.5], F = [0, 1, 0.5];
  const tris = [A, C, B, D, E, F, A, D, F, A, F, C, B, C, F, B, F, E, A, B, E, A, E, D];
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(tris.flat(), 3));
  g.computeVertexNormals(); return g;
}
function wedgeGeo() { // right-angle wedge: rises from y0 at z=-0.5 to y1 at z=+0.5, x -0.5..0.5
  const A = [-0.5, 0, -0.5], B = [0.5, 0, -0.5], D = [-0.5, 0, 0.5], E = [0.5, 0, 0.5], F = [-0.5, 1, 0.5], G = [0.5, 1, 0.5];
  const tris = [A, F, D, B, E, G, A, B, G, A, G, F, D, F, G, D, G, E, A, D, E, A, E, B];
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(tris.flat(), 3));
  g.computeVertexNormals(); return g;
}
const G = {
  box: () => base('box', () => new T.BoxGeometry(1, 1, 1)),
  boxS: () => base('boxS', () => new T.BoxGeometry(1, 1, 1, 1, 20, 1)),
  boxSX: () => base('boxSX', () => new T.BoxGeometry(1, 1, 1, 24, 1, 1)),
  boxSZ: () => base('boxSZ', () => new T.BoxGeometry(1, 1, 1, 1, 1, 24)),
  cyl: (n = 10) => base('cyl' + n, () => new T.CylinderGeometry(1, 1, 1, n)),
  cylS: (n = 12) => base('cylS' + n, () => new T.CylinderGeometry(1, 1, 1, n, 14)),
  frus: (k, n = 10) => base('frus' + k + '_' + n, () => new T.CylinderGeometry(k, 1, 1, n)),
  cone: (n = 9) => base('cone' + n, () => new T.CylinderGeometry(0, 1, 1, n)),
  sph: (n = 10) => base('sph' + n, () => new T.SphereGeometry(1, n, Math.max(4, Math.round(n * 0.7)))),
  hemi: (n = 10) => base('hemi' + n, () => new T.SphereGeometry(1, n, Math.max(3, Math.round(n * 0.35)), 0, Math.PI * 2, 0, Math.PI / 2)),
  ico: () => base('ico', () => new T.IcosahedronGeometry(1, 0)),
  dode: () => base('dode', () => new T.DodecahedronGeometry(1, 0)),
  tor: (k, arc = Math.PI * 2, n = 16, m = 6) => base('tor' + k + '_' + arc.toFixed(3) + '_' + n + '_' + m, () => new T.TorusGeometry(1, k, m, n, arc)),
  prism: () => base('prism', prismGeo),
  wedge: () => base('wedge', wedgeGeo),
  ext: (key, pts, depth) => base('ext' + key, () => { const s = new T.Shape(); s.moveTo(pts[0][0], pts[0][1]); for (let i = 1; i < pts.length; i++) s.lineTo(pts[i][0], pts[i][1]); return new T.ExtrudeGeometry(s, { depth, bevelEnabled: false, curveSegments: 6 }).translate(0, 0, -depth / 2); }),
  plane: () => base('plane', () => new T.PlaneGeometry(1, 1)),
};

const _M = new T.Matrix4(), _Q = new T.Quaternion(), _E = new T.Euler(), _P = new T.Vector3(), _S = new T.Vector3(), _Y = new T.Vector3(0, 1, 0), _D = new T.Vector3();
class PB {
  constructor(seed) { this.r = rng(seed); this.lists = {}; this.cur = 'body'; this.pivots = {}; this.colliders = []; this.rails = []; this.extra = []; this.jit = 0.045; this.glowOn = false; this.useTint = false; this.tintOn = 0; this.lights = []; }
  into(name, pivot) { this.cur = name || 'body'; if (pivot) this.pivots[this.cur] = pivot; return this; }
  lit(fn) { this.glowOn = true; fn(); this.glowOn = false; return this; }
  put(geo, c, pos, quat, scl) {
    const fn = typeof c === 'function';
    // v13: surface kind + surface coordinates in real size (metres), so textures keep one scale on every part
    const key0 = geo.userData.key || '', uv0 = geo.userData.uv, sx = Math.abs(scl.x), sy = Math.abs(scl.y), sz = Math.abs(scl.z), mt = this.kind0 != null ? this.kind0 : matOf(c, key0);
    const mx = Math.max(sx, sy, sz), mn = Math.min(sx, sy, sz), bev = key0 === 'box' && !fn && !this.glowOn && !this.fine && mn >= 0.14 && mx >= 0.55;
    let g = bev ? bevelBox(sx, sy, sz, Math.min(0.09, 0.05 + mx * 0.006, mn * 0.22)) : geo.clone();
    { const P0 = g.attributes.position.array, N0 = g.attributes.normal.array, nn = P0.length / 3, A = new Float32Array(nn * 4), roll = uv0 && /^(cyl|frus|cone|sph|hemi|tor|open)/.test(key0) && !bev, wd = mt === 2;
      const along = sx >= sy && sx >= sz ? 0 : sy >= sz ? 1 : 2, S3 = [sx, sy, sz], off = (this.r2 = ((this.r2 || 7) * 16807) % 2147483647) % 400 / 100;
      for (let i = 0; i < nn; i++) { let u, v;
        if (key0.startsWith('fir')) { u = uv0[i * 2]; v = uv0[i * 2 + 1]; }
        else if (roll) { u = uv0[i * 2] * 6.283 * (sx + sz) / 2; v = uv0[i * 2 + 1] * (/^(sph|hemi)/.test(key0) ? 3.14 : 1) * sy; if (wd) { const q = u; u = v; v = q; } u += off; }
        else { const ax = Math.abs(N0[i * 3]), ay = Math.abs(N0[i * 3 + 1]), az = Math.abs(N0[i * 3 + 2]), x = P0[i * 3] * sx, y = P0[i * 3 + 1] * sy, z = P0[i * 3 + 2] * sz, q = [x, y, z];
          const a = ax > ay && ax > az ? 0 : ay > az ? 1 : 2; let U = a === 0 ? 2 : 0, V = a === 1 ? 2 : 1; if (wd && V === along) { const t = U; U = V; V = t; }
          u = q[U] + off; v = q[V] + S3[V] / 2; }
        A[i * 4] = mt; A[i * 4 + 2] = Math.max(-32000, Math.min(32000, u * 100)); A[i * 4 + 3] = Math.max(-32000, Math.min(32000, v * 100)); }
      g.setAttribute('aMat', new T.BufferAttribute(A, 4)); }
    if (fn) g = indexify(g.toNonIndexed());
    const n = g.attributes.position.count, arr = new Float32Array(n * 3);
    const j = 1 + (this.r() - 0.5) * this.jit * 2;
    if (fn) {
      const p = g.attributes.position.array, cm = this.cmode;
      if (cm === 'vert') for (let i = 0; i < n; i++) { const cc = col(c(p[i * 3], p[i * 3 + 1], p[i * 3 + 2], i)); arr[i * 3] = cc.r * j; arr[i * 3 + 1] = cc.g * j; arr[i * 3 + 2] = cc.b * j; }
      else for (let i = 0; i < n; i += cm === 'quad' ? 6 : 3) {
        const m = cm === 'quad' && i + 6 <= n ? 6 : 3;
        let cx = 0, cy = 0, cz = 0; for (let k = 0; k < m; k++) { cx += p[(i + k) * 3]; cy += p[(i + k) * 3 + 1]; cz += p[(i + k) * 3 + 2]; }
        const cc = col(c(cx / m, cy / m, cz / m, i / 3));
        for (let k = 0; k < m; k++) { arr[(i + k) * 3] = cc.r * j; arr[(i + k) * 3 + 1] = cc.g * j; arr[(i + k) * 3 + 2] = cc.b * j; }
      }
    } else {
      const cc = col(c);
      for (let i = 0; i < n; i++) { arr[i * 3] = cc.r * j; arr[i * 3 + 1] = cc.g * j; arr[i * 3 + 2] = cc.b * j; }
    }
    g.setAttribute('color', new T.BufferAttribute(arr, 3));
    if (this.useTint) g.setAttribute('tint', new T.BufferAttribute(new Float32Array(n).fill(this.tintOn), 1));
    _M.compose(pos, quat, scl); g.applyMatrix4(_M);
    { const A = g.attributes.aMat.array, q = g.attributes.position.array; for (let i = 0; i < n; i++) A[i * 4 + 1] = Math.max(-32000, Math.min(32000, q[i * 3 + 1] * 100)); }
    const key = this.cur + (this.glowOn ? '|g' : '');
    (this.lists[key] || (this.lists[key] = [])).push(g);
    return g;
  }
  add(geo, c, x = 0, y = 0, z = 0, sx = 1, sy = 1, sz = 1, rx = 0, ry = 0, rz = 0) {
    _E.set(rx, ry, rz); _Q.setFromEuler(_E);
    return this.put(geo, c, _P.set(x, y, z), _Q, _S.set(sx, sy, sz));
  }
  box(w, h, d, c, x, y, z, rx, ry, rz) { if (this.trim && !rx && !rz && !this.glowOn && w >= 2.8 && d >= 2.8 && h >= 2.2 && h < 14 && y - h / 2 < 0.4) greeble(this, w, h, d, c, x, y - h / 2, z, ry || 0); return this.add(G.box(), c, x, y, z, w, h, d, rx, ry, rz); }
  boxB(w, h, d, c, x, y, z, rx, ry, rz) { return this.box(w, h, d, c, x, y + h / 2, z, rx, ry, rz); }
  cyl(r, h, c, x, y, z, rx, ry, rz, n) { return this.add(G.cyl(n || 10), c, x, y, z, r, h, r, rx, ry, rz); }
  cylB(r, h, c, x, y, z, n) { return this.add(G.cyl(n || 10), c, x, y + h / 2, z, r, h, r); }
  frus(r1, r2, h, c, x, y, z, n, rx, ry, rz) { return this.add(G.frus(Math.round(r1 / r2 * 100) / 100, n || 10), c, x, y, z, r2, h, r2, rx, ry, rz); }
  cone(r, h, c, x, y, z, rx, ry, rz, n) { return this.add(G.cone(n || 9), c, x, y, z, r, h, r, rx, ry, rz); }
  sph(r, c, x, y, z, sx = 1, sy = 1, sz = 1, n) { return this.add(G.sph(n || 10), c, x, y, z, r * sx, r * sy, r * sz); }
  hemi(r, c, x, y, z, sx = 1, sy = 1, sz = 1, n) { return this.add(G.hemi(n || 10), c, x, y, z, r * sx, r * sy, r * sz); }
  tor(R, r, c, x, y, z, rx, ry, rz, arc, n) { return this.add(G.tor(Math.round(r / R * 1000) / 1000, arc || Math.PI * 2, n || 16), c, x, y, z, R, R, R, rx, ry, rz); }
  prism(w, h, d, c, x, y, z, ry) { return this.add(G.prism(), c, x, y, z, w, h, d, 0, ry || 0, 0); }
  roof(w, h, d, c, x, y, z) { return this.add(G.prism(), c, x, y, z, d, h, w, 0, Math.PI / 2, 0); } // ridge along x
  seg(a, b, r, c, n) {
    _D.set(b[0] - a[0], b[1] - a[1], b[2] - a[2]); const L = _D.length() || 1e-4; _D.multiplyScalar(1 / L);
    _Q.setFromUnitVectors(_Y, _D);
    return this.put(G.cyl(n || 6), c, _P.set((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2), _Q, _S.set(r, L, r));
  }
  segBox(a, b, w, d, c) {
    _D.set(b[0] - a[0], b[1] - a[1], b[2] - a[2]); const L = _D.length() || 1e-4; _D.multiplyScalar(1 / L);
    _Q.setFromUnitVectors(_Y, _D);
    return this.put(G.box(), c, _P.set((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2), _Q, _S.set(w, L, d));
  }
  // window facing local -z of a wall rotated by ry (0 = front wall, facing -z)
  win(x, y, z, w, h, ry, frame, glow, cross) {
    ry = ry || 0; const s = Math.sin(ry), c = Math.cos(ry);
    const P = (lx, ly, lz) => [x + lx * c + lz * s, y + ly, z - lx * s + lz * c];
    let p = P(0, 0, 0); this.box(w + 0.32, h + 0.32, 0.16, frame || 'icing', p[0], p[1], p[2], 0, ry, 0);
    this.lit(() => { p = P(0, 0, -0.06); this.box(w, h, 0.12, glow || '#FFD27A', p[0], p[1], p[2], 0, ry, 0); });
    if (cross !== false) {
      p = P(0, 0, -0.1); this.box(0.1, h, 0.08, frame || 'icing', p[0], p[1], p[2], 0, ry, 0);
      this.box(w, 0.1, 0.08, frame || 'icing', p[0], p[1], p[2], 0, ry, 0);
    }
    p = P(0, -h / 2 - 0.2, -0.12); this.box(w + 0.5, 0.14, 0.3, frame || 'icing', p[0], p[1], p[2], 0, ry, 0);
  }
  text(str, w, h, x, y, z, ry, style) {
    const m = new T.Mesh(G.planeUV(), textMat(str, style));
    m.scale.set(w, h, 1); m.position.set(x, y, z); m.rotation.y = (ry || 0) + Math.PI; // plane faces -z
    this.extra.push(m); return m;
  }
  collide(x, z, r, h) { this.colliders.push({ x, z, r, h: h || 3 }); }
  // light emitter for MAP.lights (local space). Props expose them as userData.lights.
  light(x, y, z, c, r) { this.lights.push({ x, y, z, color: col(c || '#FFD27A').getHex(), r: r || 10 }); }
  rail(a, b) { this.rails.push([a[0], a[1], a[2], b[0], b[1], b[2]]); }
  geometry(key, wob) {
    const list = this.lists[key || 'body']; if (!list) return null;
    const g = list.length === 1 ? list[0] : BGU().mergeBufferGeometries(list, false);
    if (wob) wobble(g, wob.amp || 0, wob.freq || 0.4, wob.lean || 0, wob.seed || 0);
    return g;
  }
  done(opts) {
    opts = opts || {};
    const grp = new T.Group();
    for (const key of Object.keys(this.lists)) {
      const glow = key.endsWith('|g'), name = glow ? key.slice(0, -2) : key;
      const g = this.geometry(key, { amp: opts.wob == null ? 0.04 : opts.wob, freq: opts.freq || 0.45, lean: opts.lean || 0, seed: opts.seed || 0 });
      if (!glow && opts.ao !== false) bakeAO(g, opts.aoH || 1.4);
      const piv = this.pivots[name];
      if (piv) g.translate(-piv[0], -piv[1], -piv[2]);
      g.computeBoundingSphere();
      const m = new T.Mesh(g, glow ? glowMat : (opts.mat || propMat));
      if (piv) m.position.set(piv[0], piv[1], piv[2]);
      m.name = name === 'body' ? (glow ? 'glow' : 'body') : name + (glow ? '_glow' : '');
      if (glow && piv) { const host = grp.getObjectByName(name); if (host) { m.position.set(0, 0, 0); host.add(m); continue; } }
      grp.add(m);
    }
    // glow parts of pivoted lists added before their host: re-parent
    for (const key of Object.keys(this.pivots)) {
      const gm = grp.getObjectByName(key + '_glow'), host = grp.getObjectByName(key);
      if (gm && host && gm.parent === grp) { grp.remove(gm); gm.position.set(0, 0, 0); host.add(gm); }
    }
    for (const e of this.extra) grp.add(e);
    if (!this.lights.length && opts.autoLight !== false) {
      for (const key of Object.keys(this.lists)) {
        if (!key.endsWith('|g') || this.pivots[key.slice(0, -2)]) continue;
        const gl = BGU().mergeBufferGeometries(this.lists[key].map(g => g), false); if (!gl) continue;
        gl.computeBoundingBox(); const b = gl.boundingBox, cc = gl.attributes.color.array; let r = 0, g2 = 0, bl = 0; const n = cc.length / 3;
        for (let i = 0; i < cc.length; i += 3) { r += cc[i]; g2 += cc[i + 1]; bl += cc[i + 2]; }
        const sz = b.getSize(_P);
        this.lights.push({ x: (b.min.x + b.max.x) / 2, y: (b.min.y + b.max.y) / 2, z: (b.min.z + b.max.z) / 2, color: new T.Color(r / n, g2 / n, bl / n).getHex(), r: Math.max(6, Math.min(22, Math.max(sz.x, sz.z) * 0.9)) });
        gl.dispose();
      }
    }
    grp.userData.colliders = this.colliders; grp.userData.rails = this.rails; grp.userData.lights = this.lights;
    return grp;
  }
}
G.planeUV = () => GB.planeUV || (GB.planeUV = new T.PlaneGeometry(1, 1));

/* small hard-surface parts on big walls. Looks only: colliders are listed separately and don't change */
function greeble(pb, w, h, d, c, x, y0, z, ry) {
  const m = matOf(c, 'box'); if (m === 6 || m === 8 || typeof c === 'function') return;
  const s = Math.sin(ry), k = Math.cos(ry), r = pb.r, t = pb.trim; pb.trim = false;
  const at = (lx, ly, lz) => [x + lx * k + lz * s, y0 + ly, z - lx * s + lz * k];
  const bx = (bw, bh, bd, cc, lx, ly, lz) => { const p = at(lx, ly, lz); pb.add(G.box(), cc, p[0], p[1], p[2], bw, bh, bd, 0, ry, 0); };
  const post = m === 2 ? 'darkwood' : m === 1 ? 'rock2' : m === 3 ? 'metal' : 'darkwood';
  bx(w + 0.26, 1.0, d + 0.26, 'rock2', 0, 0.12, 0);                                     // stone footing, mossy at the bottom
  bx(w + 0.2, 0.2, d + 0.2, post, 0, h - 0.14, 0);                                     // cornice
  for (const sx of [-1, 1]) for (const sz of [-1, 1]) bx(0.26, h - 0.7, 0.26, post, sx * (w / 2 - 0.02), h / 2 + 0.2, sz * (d / 2 - 0.02));
  const sd = r() < 0.5 ? -1 : 1, X = sd * (w / 2 + 0.1);
  if (h > 2.8) {
    const zz = -d / 2 + 0.55;                                                          // downpipe with brackets
    for (const q of [[0, h - 0.5, 0], [0, h * 0.5, 0]]) bx(0.12, 0.08, 0.3, 'metal', X, q[1], zz);
    const a = at(X + sd * 0.06, 0.5, zz), b = at(X + sd * 0.06, h - 0.2, zz); pb.seg(a, b, 0.07, 'metal', 6);
    const vz = d / 2 - 0.9; bx(0.1, 0.46, 0.66, 'metal', X, h - 0.75, vz); for (let i = 0; i < 3; i++) bx(0.16, 0.045, 0.56, 'steel', X + sd * 0.02, h - 0.88 + i * 0.13, vz); // vent
    bx(0.22, 0.5, 0.36, 'steel', X, 1.35, vz - 0.1); const c1 = at(X + sd * 0.05, 1.6, vz - 0.1), c2 = at(X + sd * 0.05, h - 1.0, vz - 0.1); pb.seg(c1, c2, 0.035, 'ink', 4); // meter box + conduit
  }
  pb.trim = t;
}
// cheap baked contact shadow: darken + cool the bottom of every prop so it sits in the snow
function bakeAO(g, h) {
  const p = g.attributes.position.array, c = g.attributes.color.array;
  for (let i = 0; i < p.length; i += 3) {
    const y = p[i + 1]; if (y > h) continue;
    let k = Math.max(0, Math.min(1, y / h)); k = k * k * (3 - 2 * k);
    c[i] *= 0.74 + 0.26 * k; c[i + 1] *= 0.78 + 0.22 * k; c[i + 2] *= 0.9 + 0.1 * k;
  }
  g.attributes.color.needsUpdate = true;
}
function wobble(g, amp, freq, lean, seed) {
  if (!amp && !lean) return g;
  const p = g.attributes.position.array, s = (seed % 97) * 3.1;
  for (let i = 0; i < p.length; i += 3) {
    const x = p[i], y = p[i + 1], z = p[i + 2];
    if (amp) {
      p[i] += (vnoise3(x * freq + s, y * freq, z * freq) - 0.5) * 2 * amp;
      p[i + 1] += (vnoise3(x * freq, y * freq + s + 19.1, z * freq) - 0.5) * 2 * amp * 0.6;
      p[i + 2] += (vnoise3(x * freq + 41.3, y * freq, z * freq + s) - 0.5) * 2 * amp;
    }
    if (lean) { p[i] += y * lean; p[i + 2] += y * y * lean * 0.02; }
  }
  g.attributes.position.needsUpdate = true;
  return g;
}

/* ------------------------------------------------------------------ hand-lettered text textures (Lilita One when loaded) */
const textTextures = [];
const _txCache = {}, _tmCache = {};
const FONT = '"Lilita One", "Arial Rounded MT Bold", "Arial Black", Impact, sans-serif';
function roundRect(ctx, x, y, w, h, r) { ctx.beginPath(); ctx.moveTo(x + r, y); ctx.arcTo(x + w, y, x + w, y + h, r); ctx.arcTo(x + w, y + h, x, y + h, r); ctx.arcTo(x, y + h, x, y, r); ctx.arcTo(x, y, x + w, y, r); ctx.closePath(); }
function letter(ctx, str, cx, cy, maxW, size, fg, seed, outline) {
  const r = rng(seed);
  ctx.font = size + 'px ' + FONT;
  let w = ctx.measureText(str).width;
  if (w > maxW) { size = Math.floor(size * maxW / w); ctx.font = size + 'px ' + FONT; w = ctx.measureText(str).width; }
  ctx.textBaseline = 'middle'; ctx.textAlign = 'left'; ctx.lineJoin = 'round';
  let x = cx - w / 2;
  const glyphs = [];
  for (const ch of str) { const cw = ctx.measureText(ch).width; glyphs.push([ch, x, (r() - 0.5) * size * 0.08, (r() - 0.5) * 0.12]); x += cw; }
  for (const pass of [0, 1, 2]) {
    for (const [ch, gx, dy, rot] of glyphs) {
      ctx.save(); ctx.translate(gx + ctx.measureText(ch).width / 2, cy + dy); ctx.rotate(rot);
      if (pass === 0) { ctx.fillStyle = 'rgba(43,27,23,0.9)'; ctx.fillText(ch, -ctx.measureText(ch).width / 2 + size * 0.05, size * 0.07); }
      if (pass === 1 && outline !== false) { ctx.strokeStyle = PAL.ink; ctx.lineWidth = Math.max(3, size * 0.14); ctx.strokeText(ch, -ctx.measureText(ch).width / 2, 0); }
      if (pass === 2) { ctx.fillStyle = fg; ctx.fillText(ch, -ctx.measureText(ch).width / 2, 0); }
      ctx.restore();
    }
  }
}
function textTex(str, style) {
  style = style || {};
  const key = str + '|' + JSON.stringify(style);
  if (_txCache[key]) return _txCache[key];
  const W = style.w || 512, H = style.h || 160;
  const t = canvasTex(W, H, (ctx) => {
    ctx.clearRect(0, 0, W, H);
    const r = rng(hashStr(key));
    const kind = style.kind || 'board';
    if (kind === 'board' || kind === 'wood') {
      ctx.fillStyle = PAL.ink; roundRect(ctx, 4, 4, W - 8, H - 8, H * 0.18); ctx.fill();
      ctx.fillStyle = style.bg || PAL.cream; roundRect(ctx, 14, 14, W - 28, H - 28, H * 0.13); ctx.fill();
      if (kind === 'wood') {
        ctx.strokeStyle = 'rgba(43,27,23,0.35)'; ctx.lineWidth = 3;
        for (let y = 14 + H / 4; y < H - 14; y += H / 4) { ctx.beginPath(); ctx.moveTo(16, y + (r() - 0.5) * 6); ctx.lineTo(W - 16, y + (r() - 0.5) * 6); ctx.stroke(); }
        for (let i = 0; i < 14; i++) { ctx.beginPath(); const x = 20 + r() * (W - 40), y = 20 + r() * (H - 40); ctx.ellipse(x, y, 8 + r() * 14, 2 + r() * 3, 0, 0, 6.28); ctx.stroke(); }
      } else if (style.stripe) {
        ctx.fillStyle = style.stripe; roundRect(ctx, 22, H - 38, W - 44, 14, 6); ctx.fill(); roundRect(ctx, 22, 24, W - 44, 14, 6); ctx.fill();
      }
      if (style.dots) { ctx.fillStyle = style.dots; for (let i = 0; i < 10; i++) { ctx.beginPath(); ctx.arc(30 + r() * (W - 60), 30 + r() * (H - 60), 6 + r() * 6, 0, 6.28); ctx.fill(); } }
    } else if (kind === 'check') {
      const s = H / 4;
      for (let y = 0; y < 4; y++) for (let x = 0; x < W / s; x++) { ctx.fillStyle = (x + y) % 2 ? PAL.ink : PAL.white; ctx.fillRect(x * s, y * s, s, s); }
      ctx.fillStyle = style.bg || PAL.red; roundRect(ctx, W * 0.16, H * 0.12, W * 0.68, H * 0.76, H * 0.2); ctx.fill();
      ctx.strokeStyle = PAL.ink; ctx.lineWidth = 8; ctx.stroke();
    } else if (kind === 'cloth') {
      ctx.fillStyle = style.bg || PAL.red; ctx.fillRect(0, 0, W, H);
      ctx.fillStyle = style.stripe || PAL.yellow; ctx.fillRect(0, 0, W, H * 0.12); ctx.fillRect(0, H * 0.88, W, H * 0.12);
      ctx.fillStyle = PAL.ink; ctx.fillRect(0, H * 0.12, W, 5); ctx.fillRect(0, H * 0.88 - 5, W, 5);
      if (style.dots) { ctx.fillStyle = style.dots; for (let x = 30; x < W; x += 70) { ctx.beginPath(); ctx.arc(x, H * 0.06, 9, 0, 6.28); ctx.arc(x + 35, H * 0.94, 9, 0, 6.28); ctx.fill(); } }
    }
    if (kind === 'brand') {   // v8: crisp made-up sponsor-style wordmark: solid field, slanted accent slab, heavy italic type
      ctx.fillStyle = style.bg || PAL.navy; ctx.fillRect(0, 0, W, H);
      const ac = style.stripe || PAL.yellow;
      ctx.fillStyle = ac; ctx.beginPath(); ctx.moveTo(0, 0); ctx.lineTo(H * 0.55, 0); ctx.lineTo(H * 0.25, H); ctx.lineTo(0, H); ctx.closePath(); ctx.fill();
      ctx.beginPath(); ctx.moveTo(W, H); ctx.lineTo(W - H * 0.55, H); ctx.lineTo(W - H * 0.25, 0); ctx.lineTo(W, 0); ctx.closePath(); ctx.fill();
      ctx.fillRect(0, H * 0.86, W, H * 0.06);
      let px = Math.floor(H * (style.size || 0.62)); ctx.font = RFONT(px); let tw = ctx.measureText(str).width; const maxW = W - H * 1.3;
      if (tw > maxW) { px = Math.floor(px * maxW / tw); ctx.font = RFONT(px); }
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.lineJoin = 'round';
      if (style.outline !== false) { ctx.lineWidth = Math.max(4, px * 0.14); ctx.strokeStyle = style.ink || '#141218'; ctx.strokeText(str, W / 2, H * 0.46); }
      ctx.fillStyle = style.fg || PAL.white; ctx.fillText(str, W / 2, H * 0.46);
      return;
    }
    if (style.emblem) drawEmblem(ctx, H * 0.55, H / 2, H * 0.36, style.emblem);
    const left = style.emblem ? H * 1.0 : 0;
    letter(ctx, str, (W + left) / 2, H / 2 + 2, W - 60 - left, Math.floor(H * (style.size || 0.56)), style.fg || PAL.red, hashStr(str), style.outline);
  });
  textTextures.push(t);
  return (_txCache[key] = t);
}
function textMat(str, style) {
  const key = str + '|' + JSON.stringify(style || {});
  return _tmCache[key] || (_tmCache[key] = makeToon({ map: textTex(str, style), vertexColors: false, grain: 0.5 }));
}
// tiny painted emblem used on signs / billboards: 'peak' (mountain + sun badge) or 'cocoa' (steaming mug)
function drawEmblem(ctx, x, y, R, kind) {
  ctx.save(); ctx.translate(x, y);
  ctx.fillStyle = PAL.ink; ctx.beginPath(); ctx.arc(0, 0, R + 5, 0, 6.28); ctx.fill();
  ctx.fillStyle = kind === 'cocoa' ? PAL.cocoa : '#2F78EA'; ctx.beginPath(); ctx.arc(0, 0, R, 0, 6.28); ctx.fill();
  ctx.save(); ctx.beginPath(); ctx.arc(0, 0, R, 0, 6.28); ctx.clip();
  if (kind === 'cocoa') {
    ctx.fillStyle = PAL.white; roundRect(ctx, -R * 0.45, -R * 0.2, R * 0.8, R * 0.75, R * 0.12); ctx.fill();
    ctx.strokeStyle = PAL.white; ctx.lineWidth = R * 0.12; ctx.beginPath(); ctx.arc(R * 0.38, R * 0.15, R * 0.2, -1.3, 1.3); ctx.stroke();
    ctx.lineWidth = R * 0.08; for (const sx of [-0.2, 0.1]) { ctx.beginPath(); ctx.moveTo(R * sx, -R * 0.3); ctx.quadraticCurveTo(R * (sx + 0.15), -R * 0.5, R * sx, -R * 0.7); ctx.stroke(); }
  } else {
    ctx.fillStyle = '#FFB43A'; ctx.beginPath(); ctx.arc(R * 0.3, -R * 0.3, R * 0.28, 0, 6.28); ctx.fill();
    ctx.fillStyle = PAL.white; ctx.beginPath(); ctx.moveTo(-R * 1.1, R * 0.7); ctx.lineTo(-R * 0.2, -R * 0.45); ctx.lineTo(R * 0.25, R * 0.1); ctx.lineTo(R * 0.5, -R * 0.12); ctx.lineTo(R * 1.1, R * 0.7); ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#1F3F8A'; ctx.fillRect(-R, R * 0.48, R * 2, R * 0.6);
    ctx.strokeStyle = PAL.ink; ctx.lineWidth = Math.max(2, R * 0.07); ctx.beginPath(); ctx.moveTo(-R * 1.1, R * 0.7); ctx.lineTo(-R * 0.2, -R * 0.45); ctx.lineTo(R * 0.25, R * 0.1); ctx.lineTo(R * 0.5, -R * 0.12); ctx.lineTo(R * 1.1, R * 0.7); ctx.stroke();
  }
  ctx.restore();
  ctx.restore();
}

/* ------------------------------------------------------------------ props */
const PI = Math.PI, TAU = PI * 2;
const stripeY = (a, b, k) => (x, y) => (Math.floor((y + 0.5) * k) % 2 ? a : b);
const stripeA = (a, b, k) => (x, y, z) => (Math.floor(((Math.atan2(x, z) / TAU) + 0.5) * k + 1e-4) % 2 ? a : b);
const candy = (a, b, k) => (x, y, z) => (Math.floor(((Math.atan2(x, z) / TAU) + 0.5) * 2 + (y + 0.5) * k) % 2 ? a : b);
const GLOWS = ['#FF6A4D', '#FFD24A', '#7FD0FF', '#9CEB7A', '#FFFFFF', '#FF9CC0'];
const DEFS = {};
function def(type, variants, fn) { DEFS[type] = { variants, fn }; }

function bulbs(pb, a, b, n, sag, colors) {
  for (let i = 0; i <= n; i++) {
    const t = i / n, s = Math.sin(t * PI) * sag;
    const x = a[0] + (b[0] - a[0]) * t, y = a[1] + (b[1] - a[1]) * t - s, z = a[2] + (b[2] - a[2]) * t;
    if (i < n) { const t2 = (i + 1) / n; pb.seg([x, y, z], [a[0] + (b[0] - a[0]) * t2, a[1] + (b[1] - a[1]) * t2 - Math.sin(t2 * PI) * sag, a[2] + (b[2] - a[2]) * t2], 0.025, 'ink', 4); }
    pb.lit(() => pb.add(G.sph(6), (colors || GLOWS)[i % (colors || GLOWS).length], x, y - 0.14, z, 0.13, 0.2, 0.13));
  }
  if (!pb.noBulbLights) { const L = Math.hypot(b[0] - a[0], b[2] - a[2]), k = Math.max(1, Math.round(L / 9));
    for (let j = 0; j < k; j++) { const t = (j + 0.5) / k; pb.light(a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t - sag * 0.7, a[2] + (b[2] - a[2]) * t, (colors || GLOWS)[j % 3], 7); } }
}
function icicles(pb, x0, x1, y, z, n, len, axis) {
  for (let i = 0; i < n; i++) {
    const t = (i + 0.5) / n, L = len * (0.5 + pb.r() * 0.8);
    const x = x0 + (x1 - x0) * t;
    if (axis === 'z') pb.cone(0.1, L, 'ice1', z, y - L / 2, x, PI, 0, 0, 5); else pb.cone(0.1, L, 'ice1', x, y - L / 2, z, PI, 0, 0, 5);
  }
}
function snowPillow(pb, w, d, x, y, z, t) { t = t || 0.35; pb.sph(1, 'snow', x, y - t * 0.4, z, w / 2 * 0.94, t * 1.4, d / 2 * 0.94, 12); }
// v8 fir tier: cone with a jagged, drooping skirt (2N points: long drooping tips + short notches), closed underneath
function firTierGeo(N, tipR, notchR, tipY, notchY) {
  const key = 'fir' + [N, tipR, notchR, tipY, notchY].join('_');
  return base(key, () => {
    const pos = [], ring = [];
    for (let i = 0; i < N * 2; i++) { const a = i / (N * 2) * TAU, tip = i % 2 === 0; const r = tip ? tipR : notchR; ring.push([Math.sin(a) * r, tip ? tipY : notchY, Math.cos(a) * r]); }
    const apex = [0, 1, 0], under = [0, 0.18, 0];
    for (let i = 0; i < ring.length; i++) { const p = ring[i], q = ring[(i + 1) % ring.length]; pos.push(...apex, ...p, ...q, ...under, ...q, ...p); }
    const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.computeVertexNormals(); return g;
  });
}
/* v13 fir skirt: a drooping bell of boughs, three rings deep. uv = (angle, 0 at the trunk .. 1 at the needle tips) */
function firSkirtGeo(N, seed) {
  return base('fir_sk' + N + '_' + seed, () => {
    const pos = [], uv = [], idx = [], r = rng(seed + 60), R = [0.05, 0.5, 1], Y = [1, 0.42, -0.02], M = N * 2;
    const tl = Array.from({ length: N }, () => 0.82 + r() * 0.3), dr = Array.from({ length: N }, () => (r() - 0.5) * 0.14);
    for (let k = 0; k < 3; k++) for (let i = 0; i <= M; i++) { const q = i % M, tip = q % 2 === 0, b = (q >> 1), a = q / M * TAU, f = k / 2;
      const rr = R[k] * (tip ? 1 + (tl[b] - 1) * f : 1 - 0.30 * f), y = Y[k] + (tip ? -0.10 * f * f + dr[b] * f : 0.08 * f);
      pos.push(Math.sin(a) * rr, y, Math.cos(a) * rr); uv.push(i / M * 9, k / 2); }
    for (let k = 0; k < 2; k++) for (let i = 0; i < M; i++) { const a = k * (M + 1) + i, b = a + 1, c = a + M + 1, d = c + 1; idx.push(a, c, b, b, c, d); }
    const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(uv, 2)); g.setIndex(idx); g.computeVertexNormals();
    { const n = g.attributes.normal.array, w = (M + 1) * 3; for (let k = 0; k < 3; k++) for (let e = 0; e < 3; e++) { const a = k * w + e, b = k * w + M * 3 + e, m = (n[a] + n[b]) / 2; n[a] = n[b] = m; } }
    return g;
  });
}
function tree(pb, v, snowy) {
  const H = [9, 11.5, 7.5, 13][v], R = [3.0, 3.3, 3.5, 2.7][v], tiers = [5, 6, 4, 6][v];
  pb.cylB(0.34, 2.0, 'bark', 0, -0.4, 0, 7);
  const greens = ['#2C5B3C', '#35694A', '#274F3B'], K = tiers + 2;
  for (let i = 0; i < K; i++) {
    const f = i / K, y0 = 1.0 + f * (H - 2.0), r = R * Math.pow(1 - f, 0.82) * 1.12 + 0.18, h = Math.min(H + 0.5 - y0, 1.5 + (1 - f) * 1.7);
    const tl = (pb.r() - 0.5) * 0.13, rot = pb.r() * TAU, g = firSkirtGeo(8, (i + v) % 3);
    pb.kind0 = 7; pb.add(g, greens[i % 3], 0, y0, 0, r, h, r, tl, rot, tl);
    // snow lies on the boughs: the same skirt, a little higher and smaller, so green tips stick out from under it
    const sf = snowy ? 0.93 : 0.74 - 0.12 * (i % 2);
    pb.kind0 = 6; pb.add(g, 'snow', 0, y0 + h * (1 - sf) * 0.45 + 0.07, 0, r * sf, h * (0.60 + 0.44 * sf), r * sf, tl, rot, tl);
  }
  pb.kind0 = null;
  pb.collide(0, 0, 1.0, H);
}
/* ---- nature ---- */
def('pine', 4, (pb, o, v) => { tree(pb, v, false); return { mat: foliageMat }; });
def('pine_snowy', 4, (pb, o, v) => {
  tree(pb, v, true); return { mat: foliageMat };
});
def('dead_tree', 3, (pb, o, v) => {
  const c = '#7A665C', pts = [[0, 0, 0], [0.4 * (v - 1), 2.6, 0.2], [-0.3, 5.2, 0.1 * v], [0.2, 7.4, -0.2]];
  for (let i = 0; i < 3; i++) pb.seg(pts[i], pts[i + 1], 0.42 - i * 0.11, c, 6);
  for (let i = 0; i < 6; i++) {
    const k = 1 + (i % 3), a = i * 2.1 + v, p = pts[k], L = 1.6 + pb.r() * 1.5;
    const e = [p[0] + Math.cos(a) * L, p[1] + 0.8 + pb.r(), p[2] + Math.sin(a) * L];
    pb.seg(p, e, 0.12, c, 5);
    pb.seg(e, [e[0] + Math.cos(a + 0.8) * 0.7, e[1] + 0.6, e[2] + Math.sin(a + 0.8) * 0.7], 0.06, c, 4);
    pb.sph(0.22, 'snow', e[0], e[1] + 0.1, e[2], 1.4, 0.5, 1.4, 6);
  }
  pb.sph(0.9, 'snow', 0, 0, 0, 1.4, 0.4, 1.4, 8);
  pb.collide(0, 0, 0.6, 7);
});
def('bush', 3, (pb, o, v) => {
  for (let i = 0; i < 4 + v; i++) {
    const a = i * 2.3, r = i ? 0.8 : 0, s = 0.7 + pb.r() * 0.45;
    pb.sph(s, i % 2 ? 'pine' : 'green', Math.sin(a) * r, s * 0.7, Math.cos(a) * r, 1, 0.85, 1, 7);
    pb.sph(s * 0.75, 'snow', Math.sin(a) * r, s * 1.25, Math.cos(a) * r, 1, 0.42, 1, 6);
    if (v !== 1) for (let k = 0; k < 3; k++) pb.sph(0.1, 'red', Math.sin(a) * r + (pb.r() - 0.5) * s, s * 0.8, Math.cos(a) * r - s * 0.85, 1, 1, 1, 5);
  }
  pb.collide(0, 0, 1.4, 1.6);
});
function rockLump(pb, s, x, y, z, ry, colA) {
  const k = Math.round(ry * 7) % 5;
  pb.add(cragGeo(k, 2), colA || 'rock', x, y + s * 0.42, z, s * 1.35, s * 1.05, s * 1.15, 0.12, ry, 0.1);
  pb.add(cragGeo(k + 5, 1), 'rock2', x + s * 0.75, y + s * 0.12, z - s * 0.55, s * 0.55, s * 0.5, s * 0.5, 0.3, ry + 0.5, 0);
  pb.add(cragGeo(k + 3, 1), 'rock3', x - s * 0.8, y + s * 0.08, z + s * 0.35, s * 0.42, s * 0.36, s * 0.45, 0.1, ry + 2, 0.3);
}
def('rock', 4, (pb, o, v) => { rockLump(pb, 0.9 + v * 0.25, 0, 0, 0, v * 1.3); pb.collide(0, 0, 1.3 + v * 0.3, 1.5); });
def('boulder', 3, (pb, o, v) => {
  rockLump(pb, 2.2, 0, 0, 0, v); rockLump(pb, 1.4, 2.2, 0, 0.8, v + 2); rockLump(pb, 1.1, -1.8, 0, 1.2, v + 4, 'rock3');
  pb.collide(0, 0, 3.2, 3.5);
});
def('cliff_rock', 3, (pb, o, v) => {
  let y = 0; const cols = ['rock3', 'rock', 'rock2', 'rock', 'rock3'];
  for (let i = 0; i < 5; i++) {
    const w = 11 - i * 1.6 + pb.r(), h = 2.6 + pb.r() * 1.6;
    pb.add(cragGeo((i * 2 + v) % 9, 2, 14), cols[(i + v) % 5], (pb.r() - 0.5) * 1.5, y + h * 0.45, (pb.r() - 0.5), w * 0.62, h * 0.85, w * 0.5, 0, pb.r() * TAU, 0.05);
    y += h * 0.92;
  }
  pb.collide(0, 0, 6, y);
});
def('ice_crystal', 3, (pb, o, v) => {
  for (let i = 0; i < 6 + v; i++) {
    const a = i * 2.4 + v, tilt = i ? 0.35 + pb.r() * 0.3 : 0.05, h = (i ? 1.6 : 3.4) + pb.r() * 1.4, r = i ? 0.32 : 0.55;
    const cx = Math.sin(a) * (i ? 0.6 : 0), cz = Math.cos(a) * (i ? 0.6 : 0);
    const dx = Math.sin(a) * Math.sin(tilt), dz = Math.cos(a) * Math.sin(tilt), dy = Math.cos(tilt);
    const c = [PAL.ice1, PAL.ice2, PAL.ice3][i % 3];
    pb.seg([cx, -0.3, cz], [cx + dx * h, dy * h, cz + dz * h], r, c, 6);
    _D.set(dx, dy, dz); _Q.setFromUnitVectors(_Y, _D);
    pb.put(G.cone(6), i % 3 === 2 ? PAL.ice1 : PAL.ice3, _P.set(cx + dx * (h + r * 0.8), dy * (h + r * 0.8), cz + dz * (h + r * 0.8)), _Q, _S.set(r, r * 1.6, r));
  }
  pb.collide(0, 0, 1.4, 3);
});
def('ice_sculpture', 3, (pb, o, v) => {
  pb.boxB(2.6, 1.1, 2.6, 'ice2', 0, 0, 0); pb.boxB(2.2, 0.25, 2.2, 'ice1', 0, 1.1, 0);
  if (v === 0) { // ice snowboarder frozen mid-grab: board tilted, knees tucked, one hand grabbing, one up
    pb.cylB(0.32, 1.5, 'ice2', 0, 1.1, 0, 8);
    pb.add(G.box(), 'ice3', 0, 2.75, 0, 0.75, 0.18, 2.9, 0, 0, 0.35);
    for (const sz of [-0.45, 0.45]) { pb.seg([0.12, 2.95, sz], [0.4, 3.55, sz * 0.6 + 0.25], 0.24, 'ice1', 7); pb.seg([0.4, 3.55, sz * 0.6 + 0.25], [0.15, 3.75, sz * 0.3], 0.26, 'ice1', 7); }
    pb.sph(0.62, 'ice2', 0.1, 4.25, 0.05, 0.85, 1.05, 0.8, 11);
    pb.sph(0.42, 'ice1', 0.15, 5.15, 0.1, 1, 1, 1, 11); pb.box(0.5, 0.14, 0.12, 'ice3', 0.15, 5.22, -0.3);
    pb.seg([0.25, 4.5, -0.35], [0.55, 3.4, -0.55], 0.14, 'ice1', 6); pb.sph(0.16, 'ice3', 0.55, 3.35, -0.55, 1, 1, 1, 6);
    pb.seg([0.0, 4.55, 0.45], [-0.35, 5.6, 1.05], 0.14, 'ice1', 6); pb.sph(0.16, 'ice3', -0.38, 5.68, 1.1, 1, 1, 1, 6);
  } else if (v === 1) { // giant ice snowflake
    pb.seg([0, 1.1, 0], [0, 2.0, 0], 0.3, 'ice2', 6);
    for (let i = 0; i < 6; i++) { const a = i * TAU / 6, ex = Math.sin(a) * 1.9, ey = 3.9 + Math.cos(a) * 1.9;
      pb.seg([0, 3.9, 0], [ex, ey, 0], 0.16, 'ice1', 6);
      for (const s2 of [-1, 1]) { const mx = Math.sin(a) * 1.15, my = 3.9 + Math.cos(a) * 1.15, b2 = a + s2 * 0.7; pb.seg([mx, my, 0], [mx + Math.sin(b2) * 0.6, my + Math.cos(b2) * 0.6, 0], 0.09, 'ice3', 5); }
      pb.sph(0.2, 'ice3', ex, ey, 0, 1, 1, 1, 6); }
    pb.sph(0.45, 'ice3', 0, 3.9, 0, 1, 1, 0.6, 8);
  } else { // leaping fish
    pb.seg([0, 1.3, 0], [0, 2.4, 0.2], 0.4, 'ice2', 7);
    pb.sph(1.0, 'ice1', 0, 3.2, 0, 0.7, 1.5, 0.55, 12);
    pb.add(G.ext('fishtail', [[0, 0], [0.9, 0.9], [-0.9, 0.9]], 0.25), 'ice3', 0, 4.4, 0.2, 1, 1, 1, 0.3, 0, 0);
    pb.add(G.ext('fishfin', [[0, 0], [0.7, -0.2], [0, 0.6]], 0.15), 'ice3', 0.45, 3.0, 0, 1, 1, 1, 0, PI / 2, 0);
    pb.sph(0.12, 'night', -0.35, 2.3, -0.3, 1, 1, 1, 5); pb.sph(0.12, 'night', 0.35, 2.3, -0.3, 1, 1, 1, 5);
  }
  pb.collide(0, 0, 1.6, 4);
});
def('snowman', 3, (pb, o, v) => {
  pb.sph(0.95, 'snow', 0, 0.8, 0, 1, 0.92, 1, 12); pb.sph(0.7, 'snow', 0, 2.05, 0, 1, 1, 1, 12); pb.sph(0.5, 'snow', 0, 3.0, 0, 1, 1, 1, 12);
  pb.sph(0.07, 'ink', -0.18, 3.1, -0.45, 1, 1.3, 1, 5); pb.sph(0.07, 'ink', 0.18, 3.1, -0.45, 1, 1.3, 1, 5);
  for (let i = 0; i < 3; i++) pb.sph(0.08, 'ink', 0, 2.3 - i * 0.28, -0.66 + i * 0.03, 1, 1, 0.6, 5);
  pb.seg([0.55, 2.2, 0], [1.4, 2.8, -0.1], 0.05, 'bark', 4); pb.seg([-0.55, 2.2, 0], [-1.3, 2.5, 0.2], 0.05, 'bark', 4);
  pb.tor(0.42, 0.11, v === 2 ? 'teal' : 'red', 0, 2.62, 0, PI / 2, 0, 0, TAU, 12);
  pb.seg([0.25, 2.6, -0.35], [0.35, 1.9, -0.55], 0.1, v === 2 ? 'teal' : 'red', 5);
  if (v === 1) { // shredder snowman: goggles on, backwards cap, carrot nose, a little board under one arm
    pb.cone(0.08, 0.6, 'warm1', 0, 2.95, -0.72, -PI / 2, 0, 0, 6);
    pb.tor(0.5, 0.05, 'ink', 0, 3.18, 0, PI / 2, 0, 0, TAU, 14);
    pb.box(0.66, 0.2, 0.12, 'ice2', 0, 3.2, -0.44, -0.12, 0, 0);
    pb.hemi(0.5, 'blue', 0, 3.28, 0, 1.02, 0.7, 1.02, 12); pb.box(0.5, 0.06, 0.4, 'blue', 0, 3.3, 0.5, 0.15, 0, 0);
    pb.box(0.28, 0.06, 1.8, 'red', 0.95, 1.4, 0.1, 0.25, 0, 0.35);
  } else {
    pb.cone(0.08, 0.6, 'warm1', 0, 2.95, -0.72, -PI / 2, 0, 0, 6);
    pb.cylB(0.4, 0.1, 'ink', 0, 3.4, 0, 12); pb.cylB(0.28, 0.6, 'ink', 0, 3.45, 0, 12); pb.cylB(0.29, 0.12, v ? 'gold' : 'red', 0, 3.5, 0, 12);
  }
  pb.collide(0, 0, 1.0, 3.5);
});

/* ---- buildings ---- */
// gable roof with the ridge along z (front gable faces -z). Returns eave height.
function gable(pb, w, hr, d, roofC, x, y, z, o) {
  o = o || {};
  const over = o.over == null ? 0.6 : o.over, th = o.thick || 0.32, tanA = hr / (w / 2);
  const ey = y - over * tanA, D = d + 2 * (o.overZ == null ? over : o.overZ);
  if (o.wall) pb.prism(w, hr, d, o.wall, x, y, z);
  for (const sx of [-1, 1]) {
    const Rx = 0, Ry = y + hr, Ex = sx * (w / 2 + over), Ey = ey;
    const dx = Ex - Rx, dy = Ey - Ry, len = Math.hypot(dx, dy), rz = Math.atan2(dy, dx);
    const nx = -Math.sin(rz) * sx, ny = Math.cos(rz) * sx; // outward normal (up-ish)
    const k = sx > 0 ? 1 : -1;
    const nX = (k > 0 ? -Math.sin(rz) : Math.sin(rz)), nY = Math.abs(Math.cos(rz));
    pb.box(len + th * 0.5, th, D, roofC, x + (Rx + Ex) / 2 + nX * th / 2, (Ry + Ey) / 2 + nY * th / 2, z, 0, 0, sx > 0 ? rz : rz + PI);
    if (o.snow !== false) {
      const L2 = len * (o.snowCover || 0.8), mx = Rx + dx / len * L2 / 2, my = Ry + dy / len * L2 / 2;
      pb.box(L2, th * 1.3, D * 0.97, 'snow', x + mx + nX * th * 1.3, my + nY * th * 1.3, z, 0, 0, sx > 0 ? rz : rz + PI);
    }
  }
  if (o.snow !== false) pb.cyl(th * 1.2, D * 0.97, 'snow', x, y + hr + th * 1.6, z, PI / 2, 0, 0, 8);
  pb.rail([x, y + hr + th * 2.2, z - D / 2], [x, y + hr + th * 2.2, z + D / 2]);
  return { ey, ex: w / 2 + over, D };
}
def('house_gingerbread', 3, (pb, o, v) => {
  const w = 6.6, d = 7, h = 4.0, hr = 3.6, roofC = ['icing', 'cocoa', 'mint'][v], trim = 'icing';
  pb.boxB(w, h, d, 'ginger', 0, 0, 0);
  const r = gable(pb, w, hr, d, roofC, 0, h, 0, { wall: 'ginger', snow: v !== 0, snowCover: 0.55, over: 0.7 });
  // icing along the rakes of the front + back gable, drips, gumdrops on the ridge
  for (const zz of [-r.D / 2 - 0.05, r.D / 2 + 0.05]) for (const sx of [-1, 1]) {
    pb.seg([0, h + hr + 0.35, zz], [sx * r.ex, r.ey + 0.2, zz], 0.17, trim, 6);
    for (let i = 1; i < 6; i++) { const t = i / 6, L = 0.25 + pb.r() * 0.4; pb.cone(0.12, L, trim, sx * r.ex * t, h + hr + 0.3 - (h + hr + 0.1 - r.ey) * t - L / 2, zz, PI, 0, 0, 5); }
  }
  for (const sx of [-1, 1]) { pb.seg([sx * r.ex, r.ey + 0.2, -r.D / 2], [sx * r.ex, r.ey + 0.2, r.D / 2], 0.17, trim, 6);
    for (let i = 0; i < 9; i++) { const L = 0.3 + pb.r() * 0.45; pb.cone(0.13, L, trim, sx * r.ex, r.ey + 0.05 - L / 2, -r.D / 2 + (i + 0.5) * r.D / 9, PI, 0, 0, 5); } }
  for (let i = 0; i < 6; i++) pb.sph(0.3, [PAL.red, PAL.mint, PAL.yellow, PAL.blue, PAL.salmon, PAL.green][i], 0, h + hr + 0.75, -r.D / 2 + 0.6 + i * (r.D - 1.2) / 5, 1, 0.85, 1, 7);
  for (const sx of [-1, 1]) for (const sz of [-1, 1]) pb.seg([sx * w / 2, 0, sz * d / 2], [sx * w / 2, h, sz * d / 2], 0.13, trim, 5);
  for (let i = 0; i < 14; i++) pb.sph(0.16, trim, -w / 2 + (i + 0.5) * w / 14, 0.35 + (i % 2) * 0.12, -d / 2 - 0.05, 1, 1, 0.6, 5);
  // gumdrop buttons on the front wall, round gable window, windows, door, candy canes
  for (let i = 0; i < 5; i++) pb.sph(0.2, [PAL.red, PAL.mint, PAL.yellow][i % 3], -w / 2 + 0.5 + i * (w - 1) / 4, h - 0.35, -d / 2 - 0.08, 1, 1, 0.5, 6);
  pb.tor(0.55, 0.13, trim, 0, h + 1.3, -d / 2 - 0.08, 0, 0, 0, TAU, 14); pb.lit(() => pb.cyl(0.52, 0.12, '#FFD27A', 0, h + 1.3, -d / 2 - 0.02, PI / 2, 0, 0, 12));
  pb.box(1.0, 0.08, 0.1, trim, 0, h + 1.3, -d / 2 - 0.12); pb.box(0.08, 1.0, 0.1, trim, 0, h + 1.3, -d / 2 - 0.12);
  pb.win(-1.9, 2.3, -d / 2 - 0.05, 1.0, 1.2, 0, trim); pb.win(1.9, 2.3, -d / 2 - 0.05, 1.0, 1.2, 0, trim);
  pb.win(-w / 2 - 0.05, 2.3, -1.2, 1.1, 1.2, -PI / 2, trim); pb.win(w / 2 + 0.05, 2.3, 1.2, 1.1, 1.2, PI / 2, trim);
  pb.boxB(1.2, 2.3, 0.2, v === 1 ? 'green' : 'red', 0, 0, -d / 2 - 0.08);
  pb.tor(0.6, 0.12, trim, 0, 2.3, -d / 2 - 0.15, 0, 0, 0, PI, 12);
  pb.sph(0.1, 'gold', 0.4, 1.15, -d / 2 - 0.22, 1, 1, 1, 5);
  for (const sx of [-1, 1]) {
    pb.add(G.cylS(10), candy(PAL.red, PAL.white, 6), sx * 1.15, 1.0, -d / 2 - 0.6, 0.12, 2.0, 0.12);
    pb.tor(0.25, 0.12, candy(PAL.red, PAL.white, 3), sx * 1.15 - sx * 0.25, 2.0, -d / 2 - 0.6, 0, 0, 0, PI, 10);
    pb.sph(0.5, 'snow', sx * 2.6, 0.15, -d / 2 - 0.5, 1.4, 0.45, 1, 8);
  }
  pb.boxB(0.9, 2.4, 0.9, 'cocoa', 1.7, h + 1.4, 1.6); snowPillow(pb, 1.1, 1.1, 1.7, h + 3.8, 1.6, 0.25);
  pb.collide(0, 0, 4.4, h + hr);
  return { lean: [0.05, -0.06, 0.035][v], wob: 0.09 };
});
def('house_wood', 3, (pb, o, v) => {
  const w = 7.5, d = 8, h = 4.4, hr = 4.6, roofC = ['red', 'green', 'teal'][v], shut = ['green', 'red', 'mustard'][v];
  pb.add(G.boxS(), stripeY('wood', '#7C5034', 10), 0, h / 2, 0, w, h, d);
  pb.boxB(w + 0.3, 0.8, d + 0.3, 'rock2', 0, 0, 0);
  const r = gable(pb, w, hr, d, roofC, 0, h, 0, { wall: 'cream', over: 1.0, snowCover: 0.78 });
  for (const sx of [-1, 1]) icicles(pb, -r.D / 2, r.D / 2, r.ey + 0.05, sx * r.ex, 12, 0.9, 'z');
  // decorated gable: timber cross, carved trim, balcony + door
  pb.seg([-w / 2 + 0.3, h + 0.2, -d / 2 - 0.12], [0, h + hr - 0.2, -d / 2 - 0.12], 0.13, 'darkwood', 4); pb.seg([w / 2 - 0.3, h + 0.2, -d / 2 - 0.12], [0, h + hr - 0.2, -d / 2 - 0.12], 0.13, 'darkwood', 4);
  pb.win(0, h + 1.4, -d / 2 - 0.1, 1.2, 1.1, 0, 'darkwood');
  pb.add(G.ext('heart', [[0, -0.35], [0.4, 0.05], [0.25, 0.3], [0, 0.15], [-0.25, 0.3], [-0.4, 0.05]], 0.1), 'red', 0, h + 2.9, -d / 2 - 0.15);
  pb.boxB(w + 0.4, 0.2, 1.4, 'darkwood', 0, h - 0.1, -d / 2 - 0.7);
  for (let i = 0; i <= 8; i++) pb.boxB(0.12, 0.9, 0.12, 'wood', -w / 2 - 0.1 + i * (w + 0.2) / 8, h + 0.1, -d / 2 - 1.35);
  pb.box(w + 0.4, 0.14, 0.18, 'darkwood', 0, h + 1.0, -d / 2 - 1.35);
  for (const sx of [-1, 1]) {
    pb.win(sx * 2.1, 2.3, -d / 2 - 0.05, 1.1, 1.3, 0, 'darkwood');
    pb.box(0.45, 1.5, 0.12, shut, sx * 2.1 - 0.9, 2.3, -d / 2 - 0.12); pb.box(0.45, 1.5, 0.12, shut, sx * 2.1 + 0.9, 2.3, -d / 2 - 0.12);
    pb.box(1.3, 0.35, 0.4, 'darkwood', sx * 2.1, 1.35, -d / 2 - 0.3); for (let k = 0; k < 3; k++) pb.cone(0.15, 0.4, 'pine', sx * 2.1 - 0.4 + k * 0.4, 1.7, -d / 2 - 0.3, 0, 0, 0, 5);
    pb.win(sx * (w / 2 + 0.05), 2.4, -1.5, 1.2, 1.3, sx * PI / 2, 'darkwood'); pb.win(sx * (w / 2 + 0.05), 2.4, 1.8, 1.2, 1.3, sx * PI / 2, 'darkwood');
  }
  pb.boxB(1.3, 2.5, 0.2, 'red', 0, 0.3, -d / 2 - 0.08);
  pb.tor(0.4, 0.15, 'green', 0, 2.05, -d / 2 - 0.25, 0, 0, 0, TAU, 12); pb.sph(0.14, 'red', 0, 1.65, -d / 2 - 0.3, 1.4, 1, 1, 6);
  pb.boxB(2.0, 0.3, 1.2, 'darkwood', 0, 0, -d / 2 - 0.6);
  pb.boxB(1.0, 2.4, 1.0, 'rock2', -1.8, h + 2.0, 2.0); snowPillow(pb, 1.2, 1.2, -1.8, h + 4.4, 2.0, 0.25);
  for (const sx of [-1, 1]) bulbs(pb, [0, h + hr + 0.2, -r.D / 2 - 0.05], [sx * r.ex, r.ey, -r.D / 2 - 0.05], 7, 0.15);
  pb.collide(0, 0, 5, h + hr);
  return { lean: [-0.03, 0.04, 0.0][v], wob: 0.07 };
});
def('lodge', 1, (pb, o) => {
  const W = 18, D = 16, H = 2.6, hr = 12;
  for (let i = 0; i < 5; i++) { const y = 0.3 + i * 0.55, c = i % 2 ? 'wood' : '#7C5034';
    pb.cyl(0.3, D, c, -W / 2, y, 0, PI / 2, 0, 0, 8); pb.cyl(0.3, D, c, W / 2, y, 0, PI / 2, 0, 0, 8); }
  pb.boxB(W, H, D, 'darkwood', 0, 0, 0);
  const r = gable(pb, W, hr, D, 'red', 0, H, 0, { wall: 'wood', over: 1.6, thick: 0.5, snowCover: 0.82 });
  for (const sx of [-1, 1]) icicles(pb, -r.D / 2, r.D / 2, r.ey + 0.1, sx * r.ex, 18, 1.2, 'z');
  // A-frame glass front with mullions
  pb.lit(() => pb.add(G.ext('aframe2', [[-6.4, 0], [6.4, 0], [0, 8.5]], 0.2), '#FFD27A', 0, H + 0.3, -D / 2 - 0.12));
  pb.seg([0, H + 0.3, -D / 2 - 0.3], [0, H + 8.8, -D / 2 - 0.3], 0.16, 'darkwood', 4);
  for (const y of [2.6, 5.4]) { const half = 6.4 * (1 - y / 8.5); pb.seg([-half, H + 0.3 + y, -D / 2 - 0.3], [half, H + 0.3 + y, -D / 2 - 0.3], 0.14, 'darkwood', 4); }
  for (const sx of [-1, 1]) pb.seg([sx * 3.2, H + 0.3, -D / 2 - 0.3], [sx * 3.2, H + 0.3 + 8.5 * 0.5, -D / 2 - 0.3], 0.14, 'darkwood', 4);
  for (const sx of [-6.5, 6.5]) pb.win(sx, 1.4, -D / 2 - 0.1, 2.0, 1.6, 0, 'darkwood');
  pb.boxB(3, 2.4, 0.3, 'cherry', 0, 0, -D / 2 - 0.2);
  // deck + railing
  pb.boxB(W + 3, 0.4, 4, 'wood', 0, 0, -D / 2 - 2);
  for (let i = 0; i <= 12; i++) pb.cylB(0.09, 1.1, 'darkwood', -W / 2 - 1.5 + i * (W + 3) / 12, 0.4, -D / 2 - 4, 5);
  pb.box(W + 3, 0.15, 0.2, 'darkwood', 0, 1.5, -D / 2 - 4);
  pb.rail([-W / 2 - 1.5, 1.55, -D / 2 - 4], [W / 2 + 1.5, 1.55, -D / 2 - 4]);
  pb.boxB(2.2, 16, 2.2, 'rock2', W / 2 - 4, 0, 4); snowPillow(pb, 2.6, 2.6, W / 2 - 4, 16, 4, 0.3);
  pb.text(o.text || 'BOTTOM LODGE', 9, 1.8, 0, H + 10.2, -D / 2 - 0.9, 0, { kind: 'wood', bg: '#C99A6A', fg: PAL.cream, w: 768, h: 160 });
  pb.box(9.4, 2.1, 0.25, 'darkwood', 0, H + 10.2, -D / 2 - 0.75);
  for (const sx of [-1, 1]) bulbs(pb, [0, H + hr + 0.3, -r.D / 2 - 0.1], [sx * r.ex, r.ey + 0.1, -r.D / 2 - 0.1], 14, 0.3);
  for (const sx of [-1, 1]) { pb.cone(1.6, 5, 'green', sx * (W / 2 + 4), 2.6, -D / 2 - 1, 0, 0, 0, 9); pb.cone(0.9, 2.2, 'snow', sx * (W / 2 + 4), 4.3, -D / 2 - 1, 0, 0, 0, 9); }
  pb.collide(-5, 0, 7, H + hr); pb.collide(5, 0, 7, H + hr);
  return { wob: 0.08 };
});
def('cabin_log', 2, (pb, o, v) => {
  const W = 6, D = 6.5;
  for (let i = 0; i < 6; i++) {
    const y = 0.25 + i * 0.5, c = i % 2 ? 'wood' : '#7C5034';
    pb.cyl(0.26, W + 0.8, c, 0, y, -D / 2, 0, 0, PI / 2, 7); pb.cyl(0.26, W + 0.8, c, 0, y, D / 2, 0, 0, PI / 2, 7);
    pb.cyl(0.26, D + 0.8, c, -W / 2, y + 0.25, 0, PI / 2, 0, 0, 7); pb.cyl(0.26, D + 0.8, c, W / 2, y + 0.25, 0, PI / 2, 0, 0, 7);
  }
  pb.boxB(W - 0.3, 3, D - 0.3, 'darkwood', 0, 0, 0);
  gable(pb, W, 2.8, D, v ? 'green' : 'wood', 0, 3.1, 0, { wall: 'wood', over: 0.7 });
  pb.win(1.4, 1.7, -D / 2 - 0.3, 1.0, 0.9, 0, 'darkwood');
  pb.boxB(1.0, 2.0, 0.15, v ? 'red' : 'green', -1.2, 0, -D / 2 - 0.3);
  pb.boxB(0.8, 2.0, 0.8, 'rock2', 2.0, 3.6, 1.6); snowPillow(pb, 1.0, 1.0, 2.0, 5.6, 1.6, 0.2);
  for (let i = 0; i < 3; i++) pb.cyl(0.22, 1.0, 'wood', W / 2 + 0.7, 0.25 + i * 0.4, -1 + (i % 2) * 0.2, PI / 2, 0, 0, 7);
  pb.collide(0, 0, 3.8, 5.5);
  return { wob: 0.09, lean: v ? -0.03 : 0.03 };
});

def('house_suburb', 4, (pb, o, v) => {
  const sid = o.color || ['beige', 'mustard', 'teal', 'salmon'][v], trim = PAL.white, roofC = '#6E5D58';
  const W = 8, D = 7, H = 6;
  pb.add(G.boxS(), stripeY(sid, col(sid).clone().multiplyScalar(0.92), 20), 0, H / 2, 0, W, H, D);
  pb.roof(W + 1.2, 2.2, D + 1.2, roofC, 0, H, 0); pb.roof(W + 1.1, 2.05, D + 1.0, 'snow', 0, H + 0.3, 0);
  // garage wing
  pb.add(G.boxS(), stripeY(sid, col(sid).clone().multiplyScalar(0.92), 10), W / 2 + 2.6, 1.7, 0.5, 5.2, 3.4, 6);
  pb.roof(5.8, 1.4, 6.8, roofC, W / 2 + 2.6, 3.4, 0.5); pb.roof(5.7, 1.3, 6.6, 'snow', W / 2 + 2.6, 3.65, 0.5);
  pb.add(G.boxS(), stripeY('#EDE3CF', '#D9CDB5', 5), W / 2 + 2.6, 1.35, -2.55, 4.2, 2.7, 0.15);
  pb.box(4.4, 0.18, 0.25, trim, W / 2 + 2.6, 2.78, -2.6);
  // windows w/ shutters, upper + lower
  const shut = [PAL.teal, PAL.cherry, PAL.mustard, PAL.green][v];
  for (const sx of [-1, 1]) for (const yy of [1.8, 4.4]) {
    if (sx > 0 && yy < 2) continue;
    pb.win(sx * 2.2, yy, -D / 2 - 0.05, 1.2, 1.3, 0, trim, '#FFE19A');
    pb.box(0.45, 1.5, 0.1, shut, sx * 2.2 - 0.95, yy, -D / 2 - 0.12); pb.box(0.45, 1.5, 0.1, shut, sx * 2.2 + 0.95, yy, -D / 2 - 0.12);
  }
  pb.win(-W / 2 - 0.05, 4.2, 0, 1.2, 1.2, -PI / 2, trim);
  // porch + red door
  pb.boxB(2.6, 0.35, 1.8, 'rock2', 1.6, 0, -D / 2 - 0.9); pb.boxB(1.1, 2.3, 0.15, 'cherry', 1.6, 0.35, -D / 2 - 0.08);
  pb.sph(0.09, 'gold', 1.95, 1.4, -D / 2 - 0.2, 1, 1, 1, 5);
  pb.boxB(3.0, 0.2, 2.0, trim, 1.6, 2.9, -D / 2 - 1.0, 0.0); for (const sx of [0.3, 2.9]) pb.cylB(0.09, 2.6, trim, sx, 0.3, -D / 2 - 1.8, 6);
  snowPillow(pb, 2.9, 1.9, 1.6, 3.1, -D / 2 - 1.0, 0.18);
  pb.tor(0.35, 0.12, 'green', 1.6, 1.85, -D / 2 - 0.2, 0, 0, 0, TAU, 12);
  // round attic window in the gable + striped awning over the garage
  pb.tor(0.62, 0.12, trim, 0, H + 1.0, -D / 2 - 0.12, 0, 0, 0, TAU, 14); pb.lit(() => pb.cyl(0.56, 0.1, '#FFD27A', 0, H + 1.0, -D / 2 - 0.08, PI / 2, 0, 0, 12));
  pb.add(G.boxSX(), (x, y, z) => ((Math.floor((x + 0.5) * 8) % 2) ? PAL.white : shut), W / 2 + 2.6, 3.15, -3.0, 4.6, 0.12, 1.1, -0.35, 0, 0);
  // satellite dish + chimney + string lights
  pb.cyl(0.05, 0.8, 'metal', -2.5, H + 1.3, 1.5, 0, 0, 0, 5); pb.add(G.hemi(10), 'white', -2.5, H + 1.8, 1.3, 0.55, 0.2, 0.55, -1.1, 0.4, 0);
  pb.boxB(0.8, 2.0, 0.8, 'cherry', 2.6, H + 0.4, 1.8); snowPillow(pb, 1.0, 1.0, 2.6, H + 2.4, 1.8, 0.2);
  bulbs(pb, [-(W + 1.2) / 2, H, -(D + 1.2) / 2 - 0.05], [(W + 1.2) / 2, H, -(D + 1.2) / 2 - 0.05], 14, 0.25, ['#FF6A4D', '#7FD0FF', '#FFD24A', '#9CEB7A']);
  pb.rail([-(W + 1.1) / 2, H + 2.25, 0], [(W + 1.1) / 2, H + 2.25, 0]);
  pb.rail([W / 2 + 0.2, 4.95, 0.5], [W / 2 + 5.0, 4.95, 0.5]);
  pb.collide(0, 0, 5.2, H + 2); pb.collide(W / 2 + 2.6, 0.5, 3.4, 4.6);
  return { wob: 0.05, lean: [0.012, -0.012, 0, 0.015][v] };
});
def('garage', 2, (pb, o, v) => {
  const sid = o.color || ['beige', 'avocado'][v];
  pb.add(G.boxS(), stripeY(sid, col(sid).clone().multiplyScalar(0.92), 10), 0, 1.8, 0, 6, 3.6, 7);
  pb.roof(6.8, 1.6, 7.8, '#6E5D58', 0, 3.6, 0); pb.roof(6.7, 1.45, 7.6, 'snow', 0, 3.85, 0);
  pb.add(G.boxS(), stripeY('#EDE3CF', '#D9CDB5', 5), 0, 1.4, -3.55, 4.6, 2.8, 0.15);
  pb.box(0.15, 1.2, 1.0, 'white', 0, 4.7, -3.5); pb.tor(0.3, 0.04, 'orange', 0, 4.2, -3.9, PI / 2, 0, 0, TAU, 10);
  pb.box(1.5, 1.0, 0.1, 'white', 0, 4.65, -3.58);
  pb.rail([-3.4, 5.3, 0], [3.4, 5.3, 0]);
  pb.collide(0, 0, 4.2, 5);
});
def('shop_stall', 4, (pb, o, v) => {
  const a = [PAL.red, PAL.teal, PAL.green, PAL.mustard][v], b = PAL.cream;
  pb.boxB(3.8, 1.1, 1.4, 'wood', 0, 0, 0); pb.boxB(4.0, 0.12, 1.6, 'darkwood', 0, 1.1, 0);
  for (const sx of [-1.8, 1.8]) for (const sz of [-0.6, 0.6]) pb.cylB(0.08, sz < 0 ? 2.8 : 2.4, 'darkwood', sx, 0, sz, 6);
  pb.add(G.boxSX(), (x) => (Math.floor((x + 0.5) * 8) % 2 ? a : b), 0, 2.7, -0.15, 4.4, 0.12, 2.2, -0.28, 0, 0);
  for (let i = 0; i < 9; i++) pb.cone(0.25, 0.4, i % 2 ? a : b, -2.2 + (i + 0.5) * 4.4 / 9, 2.2, -1.25, PI, 0, 0, 3);
  snowPillow(pb, 4.2, 1.8, 0, 3.0, 0.0, 0.18);
  for (let i = 0; i < 5; i++) {
    const x = -1.4 + i * 0.7;
    if (v === 1) { pb.tor(0.22, 0.1, i % 2 ? 'salmon' : 'cocoa', x, 1.32, -0.3, -1.2, 0, 0, TAU, 10); }
    else { pb.cylB(0.14, 0.3, [PAL.red, PAL.white, PAL.blue][i % 3], x, 1.16, -0.3, 8); pb.sph(0.12, 'icing', x, 1.5, -0.3, 1, 0.6, 1, 6); }
  }
  pb.text(['HOT COCOA', 'DONUTS', 'RENTALS', 'WAX + TUNE'][v], 3.0, 0.75, 0, 3.15, -1.3, 0, { kind: 'board', bg: PAL.cream, fg: a });
  pb.box(3.1, 0.85, 0.1, 'darkwood', 0, 3.15, -1.24);
  bulbs(pb, [-2.1, 2.3, -1.3], [2.1, 2.3, -1.3], 8, 0.2);
  pb.collide(0, 0, 2.2, 3);
});
// v6: 'church_bigtop' is an alpine chapel / mountain hall (stone base, white walls, steep shingle roof,
// tall bell tower with an onion dome). Footprint kept (~19 x 25 m, tower at front -z).
def('church_bigtop', 2, (pb, o, v) => {
  const roofC = v ? '#2F5E8C' : '#7A3524', W = 14, D = 18, h = 6.5;
  pb.boxB(W + 0.6, 1.2, D + 0.6, 'rock2', 0, 0, 0);
  pb.boxB(W, h, D, 'white', 0, 1.2, 0);
  for (const sx of [-1, 1]) pb.box(0.35, h, D + 0.05, 'wood', sx * (W / 2 + 0.05), 1.2 + h / 2, 0);
  const r = gable(pb, W, 6.5, D, roofC, 0, h + 1.2, 0, { wall: 'white', over: 0.9, snowCover: 0.8 });
  for (const sx of [-1, 1]) for (let i = 0; i < 4; i++) pb.win(sx * (W / 2 + 0.06), 4.4, -6 + i * 4, 1.3, 2.4, sx * PI / 2, 'wood', '#FFC867');
  pb.tor(1.3, 0.22, 'wood', 0, h + 3.6, -D / 2 - 0.1, 0, 0, 0, TAU, 16); pb.lit(() => pb.cyl(1.2, 0.1, '#FFC867', 0, h + 3.6, -D / 2 - 0.05, PI / 2, 0, 0, 14));
  // bell tower in front
  pb.boxB(4.2, 1.2, 4.2, 'rock2', 0, 0, -11); pb.boxB(3.6, 12, 3.6, 'white', 0, 1.2, -11);
  for (let i = 0; i < 4; i++) { const a = i * PI / 2; pb.box(1.0, 1.8, 0.2, 'night', Math.sin(a) * 1.82, 11, -11 + Math.cos(a) * 1.82, 0, a, 0); }
  pb.boxB(4.0, 0.4, 4.0, 'wood', 0, 13.2, -11);
  pb.sph(1.9, roofC, 0, 15.2, -11, 1, 0.95, 1, 12); pb.cone(0.9, 2.2, roofC, 0, 17.4, -11, 0, 0, 0, 10);
  pb.sph(0.4, 'gold', 0, 18.8, -11, 1, 1, 1, 8); pb.cylB(0.07, 2.0, 'gold', 0, 18.8, -11, 5);
  pb.into('vane', [0, 20.2, -11]); pb.box(1.3, 0.08, 0.08, 'gold', 0, 20.2, -11); pb.cone(0.22, 0.45, 'gold', 0.75, 20.2, -11, 0, 0, -PI / 2, 4); pb.box(0.06, 0.4, 0.35, 'gold', -0.62, 20.2, -11); pb.into();
  pb.add(G.dode(), 'snow', 0, 16.7, -11, 1.5, 0.5, 1.5);
  pb.boxB(1.8, 3.0, 0.3, 'darkwood', 0, 1.2, -12.85); pb.tor(0.9, 0.15, 'wood', 0, 4.2, -12.95, 0, 0, 0, PI, 12);
  pb.win(0, 7.6, -12.85, 1.0, 1.6, 0, 'wood', '#FFC867');
  pb.box(2.8, 0.7, 0.12, 'wood', 0, 9.3, -12.86);
  pb.boxB(5, 0.4, 2.4, 'rock2', 0, 0, -14.0);
  for (const sx of [-1, 1]) pb.light(sx * (W / 2 + 0.6), 4.4, 0, '#FFC867', 10);
  pb.light(0, 7.6, -13.4, '#FFC867', 10);
  bulbs(pb, [-W / 2 - 0.4, h + 1.0, -D / 2 - 0.9], [0, 12.8, -12.9], 7, 0.4, ['#FFD24A', '#FFFFFF']);
  bulbs(pb, [W / 2 + 0.4, h + 1.0, -D / 2 - 0.9], [0, 12.8, -12.9], 7, 0.4, ['#FFD24A', '#FFFFFF']);
  pb.collide(0, 0, 9.5, 13); pb.collide(0, -11, 2.6, 19);
  return { wob: 0.04, anim: (g) => { const f = g.getObjectByName('vane'); return t => { if (f) f.rotation.y = Math.sin(t * 0.4) * 0.8; }; } };
});
// v6: 'circus_tent' is a race-village event marquee (peaked white pop-up tent with a striped valance)
def('circus_tent', 3, (pb, o, v) => {
  const a = [PAL.red, PAL.blue, PAL.orange][v], S = 9, Hc = 3.4;
  for (const sx of [-1, 1]) for (const sz of [-1, 1]) pb.cylB(0.12, Hc, 'steel', sx * S / 2, 0, sz * S / 2, 6);
  pb.add(G.cone(4), 'white', 0, Hc + 1.6, 0, S * 0.72, 3.2, S * 0.72, 0, PI / 4, 0);
  pb.cone(0.25, 1.4, a, 0, Hc + 3.6, 0, 0, 0, 0, 6);
  for (let i = 0; i < 4; i++) { const ang = i * PI / 2; for (let k = 0; k < 8; k++) { const t = (k + 0.5) / 8 - 0.5;
    pb.box(S / 8 - 0.03, 0.7, 0.06, k % 2 ? a : 'white', Math.sin(ang) * S / 2 + Math.cos(ang) * t * S, Hc - 0.35, Math.cos(ang) * S / 2 - Math.sin(ang) * t * S, 0, ang, 0); } }
  // back + side walls (front open toward -z)
  pb.box(S, Hc - 0.7, 0.08, 'white', 0, (Hc - 0.7) / 2, S / 2);
  for (const sx of [-1, 1]) pb.box(0.08, Hc - 0.7, S, 'white', sx * S / 2, (Hc - 0.7) / 2, 0);
  pb.box(S - 1, 0.9, 0.9, 'darkwood', 0, 0.45, 2.2); pb.box(S - 0.8, 0.1, 1.1, 'wood', 0, 0.95, 2.2);
  for (let i = 0; i < 5; i++) pb.boxB(0.6, 0.4, 0.4, [PAL.red, PAL.teal, PAL.yellow, PAL.blue, PAL.green][i], -3 + i * 1.5, 0.95, 2.2);
  if (v === 1) for (let i = 0; i < 4; i++) { pb.box(0.32, 0.05, 1.7, [PAL.lime, PAL.orange, PAL.purple, PAL.red][i], -2.6 + i * 1.6, 1.05, 2.0, 0, 0.1, 0); }
  pb.text(['RACE HQ', 'WAX + TUNE', 'CAFE'][v], 5.4, 0.62, 0, Hc - 0.35, -S / 2 - 0.08, 0, { kind: 'board', bg: PAL.white, fg: a, w: 512, h: 110, size: 0.66 });
  pb.lit(() => { pb.box(S - 1, 0.12, 0.12, '#FFE6A8', 0, Hc - 0.85, -S / 2 + 0.3); });
  pb.light(0, Hc - 1, -S / 2, '#FFE6A8', 9);
  pb.into('flag', [S / 2, Hc + 2, -S / 2]); pb.cylB(0.06, 3.0, 'metal', S / 2 + 0.3, 0, -S / 2 - 0.3, 5);
  pb.add(G.boxS(), a, S / 2 + 0.3, 2.3, -S / 2 - 0.3 - 0.7, 0.05, 1.6, 1.3); pb.into();
  pb.collide(0, 0, 6.4, 6);
  return { anim: (g) => { const f = g.getObjectByName('flag'); const ph = v * 1.3; return t => { if (f) f.rotation.y = Math.sin(t * 2.1 + ph) * 0.3; }; }, wob: 0.04 };
});
def('gondola_station', 1, (pb, o) => {
  pb.boxB(14, 3, 10, 'rock2', 0, 0, 0);
  pb.boxB(13, 4, 9, 'wood', 0, 3, 0);
  pb.add(G.wedge(), 'red', 0, 7, 0, 15, 2.2, 11, 0, PI, 0); pb.add(G.wedge(), 'snow', 0, 7.35, 0, 14.8, 2.0, 10.6, 0, PI, 0);
  pb.boxB(5, 3.2, 0.3, 'night', 0, 3.4, 4.5); // cable portal downhill
  pb.tor(2.3, 0.22, 'yellow', 0, 5.0, 2.0, PI / 2, 0, 0, TAU, 20); pb.cylB(0.3, 2, 'metal', 0, 3, 2.0, 6);
  for (const sx of [-1, 1]) pb.win(sx * 4, 4.8, -4.55, 2.6, 1.6, 0, 'darkwood');
  pb.boxB(2.2, 2.6, 0.3, 'red', 0, 3, -4.6);
  pb.boxB(5, 0.5, 3, 'rock2', 0, 0, -6.2); pb.boxB(5, 0.5, 1.5, 'rock2', 0, 0.5, -5.5);
  pb.text(o.text || 'GONDOLA', 7, 1.5, 0, 7.6, -5.8, 0, { kind: 'board', bg: PAL.yellow, fg: PAL.red, emblem: 'peak', w: 640, h: 140 });
  pb.box(7.2, 1.6, 0.2, 'darkwood', 0, 7.6, -5.65);
  bulbs(pb, [-7.5, 7.0, -5.6], [7.5, 7.0, -5.6], 14, 0.3);
  pb.collide(0, 0, 7.5, 9);
  return { wob: 0.06 };
});
def('gondola_tower', 1, (pb, o) => {
  for (const sx of [-1, 1]) pb.segBox([sx * 1.4, 0, 0], [sx * 0.45, 17, 0], 0.4, 0.5, 'red');
  for (let i = 0; i < 6; i++) { const y = 1.5 + i * 2.6, k = 1.4 - (y / 17) * 0.95; pb.box(k * 2, 0.22, 0.3, 'yellow', 0, y, 0); pb.segBox([-k, y, 0], [k * 0.85, y + 2.6, 0], 0.14, 0.2, 'yellow'); }
  pb.boxB(7, 0.5, 0.7, 'red', 0, 17, 0);
  for (const sx of [-2.8, -2.2, 2.2, 2.8]) pb.cyl(0.32, 0.2, 'ink', sx, 17.6, 0, PI / 2, 0, 0, 10);
  pb.boxB(3, 0.6, 3, 'rock2', 0, -0.3, 0);
  for (let i = 0; i < 12; i++) pb.box(0.6, 0.06, 0.06, 'metal', 0, 1 + i * 1.3, -0.4);
  pb.collide(0, 0, 1.8, 18);
  const g = { wob: 0.05 }; return g;
});
def('gondola_cabin', 3, (pb, o, v) => {
  const c = [PAL.red, PAL.mustard, PAL.teal][v];
  pb.into('cab', [0, 0, 0]);
  pb.seg([0, 0, 0], [0, -1.8, 0], 0.08, 'metal', 5); pb.box(0.8, 0.25, 0.5, 'metal', 0, 0.1, 0);
  pb.boxB(2.2, 2.0, 2.2, c, 0, -4.0, 0); pb.sph(1.15, c, 0, -2.0, 0, 1, 0.3, 1, 10);
  pb.box(2.3, 0.25, 2.3, 'cream', 0, -3.9, 0);
  for (let i = 0; i < 4; i++) { const a = i * PI / 2; pb.box(1.7, 0.9, 0.08, 'glass', Math.sin(a) * 1.12, -2.6, Math.cos(a) * 1.12, 0, a, 0); }
  for (let i = 0; i < 8; i++) { const a = i * PI / 4 + 0.4; pb.sph(0.16, i % 2 ? 'yellow' : 'white', Math.sin(a) * 1.12, -3.4 + (i % 3) * 0.12, Math.cos(a) * 1.12, 1, 1, 0.3, 6); }
  pb.into();
  return { ao: false, anim: (g) => { const m = g.getObjectByName('cab'); return t => { m.rotation.x = Math.sin(t * 1.3 + v) * 0.06; m.rotation.z = Math.sin(t * 0.9 + v * 2) * 0.04; }; } };
});
def('weather_station', 1, (pb, o) => {
  pb.boxB(5, 3, 4, 'white', 0, 0, 0); pb.add(G.boxS(), stripeY('teal', '#447E7B', 4), 0, 3.3, 0, 5.4, 0.6, 4.4);
  pb.roof(5.8, 1.2, 4.6, 'teal', 0, 3.6, 0); snowPillow(pb, 5.6, 4.4, 0, 4.3, 0, 0.3);
  pb.win(-1.2, 1.7, -2.05, 1.1, 1.0, 0, 'teal'); pb.boxB(1.0, 2.1, 0.15, 'red', 1.3, 0, -2.08);
  pb.sph(1.1, 'white', -1.5, 5.2, 0.8, 1, 1, 1, 12); pb.cylB(0.5, 0.6, 'metal', -1.5, 4.2, 0.8, 8);
  pb.cylB(0.1, 7, 'metal', 1.6, 3, 0.8, 6);
  pb.boxB(0.5, 3.4, 0.25, 'white', -3.0, 0, -1.0); pb.cylB(0.11, 2.4, 'red', -3.0, 0.4, -1.15, 6); pb.sph(0.25, 'red', -3.0, 0.45, -1.18, 1, 1, 1, 7);
  pb.text(o.text || 'SUMMIT WX', 4.4, 0.9, 0, 2.6, -2.25, 0, { kind: 'board', bg: PAL.cream, fg: PAL.teal });
  pb.box(4.5, 1.0, 0.1, 'teal', 0, 2.6, -2.15);
  pb.add(G.wedge(), 'metal', 2.0, 0.2, -2.6, 1.8, 0.1, 1.2, -0.6, 0, 0);
  pb.into('anemo', [1.6, 10.2, 0.8]);
  for (let i = 0; i < 3; i++) { const a = i * TAU / 3; pb.seg([1.6, 10.2, 0.8], [1.6 + Math.sin(a) * 0.9, 10.2, 0.8 + Math.cos(a) * 0.9], 0.04, 'metal', 4); pb.hemi(0.22, 'orange', 1.6 + Math.sin(a) * 0.9, 10.2, 0.8 + Math.cos(a) * 0.9, 1, 1, 1, 7); }
  pb.into('sock', [1.6, 9.0, 0.8]);
  pb.add(G.frus(0.5, 6), (x, y) => (Math.floor((y + 0.5) * 4) % 2 ? PAL.warm1 : PAL.white), 1.6, 9.0, 0.8 - 0.9, 0.35, 1.8, 0.35, -PI / 2 + 0.25, 0, 0);
  pb.into();
  pb.collide(0, 0, 3.4, 5);
  return { anim: (g) => { const a = g.getObjectByName('anemo'), s = g.getObjectByName('sock'); return t => { a.rotation.y = t * 5; s.rotation.y = Math.sin(t * 0.8) * 0.7; s.rotation.x = Math.sin(t * 3.1) * 0.06; }; }, wob: 0.06 };
});
let _faceTexBig = null;
def('water_tower', 1, (pb, o) => {
  for (let i = 0; i < 4; i++) { const a = i * PI / 2 + PI / 4; pb.seg([Math.sin(a) * 3.4, 0, Math.cos(a) * 3.4], [Math.sin(a) * 2.6, 12, Math.cos(a) * 2.6], 0.22, 'wood', 6); }
  for (const y of [4, 8]) pb.tor(3.0 - y * 0.06, 0.1, 'darkwood', 0, y, 0, PI / 2, 0, 0, TAU, 12);
  pb.cylB(4, 6, 'blue', 0, 12, 0, 18); pb.add(G.cone(18), 'red', 0, 19.5, 0, 4.4, 3, 4.4); pb.sph(0.5, 'yellow', 0, 21.2, 0, 1, 1, 1, 8);
  pb.sph(3.5, 'snow', 0, 19.0, 0, 1.15, 0.35, 1.15, 14);
  pb.tor(4.0, 0.14, 'cream', 0, 12.2, 0, PI / 2, 0, 0, TAU, 24); pb.tor(4.0, 0.14, 'cream', 0, 17.8, 0, PI / 2, 0, 0, TAU, 24);
  // painted resort logo on the tank (decal on a cylinder sector)
  const fm = new T.Mesh(GB.towerFace || (GB.towerFace = new T.CylinderGeometry(4.03, 4.03, 5, 12, 1, true, PI - 0.9, 1.8)), faceDecalMat());
  fm.position.y = 15; pb.extra.push(fm);
  pb.collide(0, 0, 3.6, 22);
  return { wob: 0.05 };
});
function faceDecalMat() {
  if (_faceTexBig) return _faceTexBig;
  const t = canvasTex(512, 256, (ctx, W, H) => {
    ctx.clearRect(0, 0, W, H);
    drawEmblem(ctx, W * 0.5, H * 0.33, H * 0.26, 'peak');
    letter(ctx, 'PEAK TOUR', W * 0.5, H * 0.8, W * 0.9, 70, PAL.white, 7);
  });
  return (_faceTexBig = makeToon({ map: t, vertexColors: false, grain: 0.4, transparent: true }));
}

/* ---- street furniture ---- */
def('fence', 2, (pb, o, v) => {
  const L = o.length || 4, n = Math.max(1, Math.round(L / 2));
  for (let i = 0; i <= n; i++) { const x = -L / 2 + i * L / n; pb.boxB(0.22, 1.3, 0.22, 'darkwood', x, 0, 0, 0, (pb.r() - 0.5) * 0.2, (pb.r() - 0.5) * 0.12); pb.sph(0.18, 'snow', x, 1.32, 0, 1, 0.5, 1, 6); }
  for (const y of [0.55, 1.05]) { pb.box(L, 0.14, 0.1, 'wood', 0, y, -0.14); pb.sph(0.5, 'snow', 0, y + 0.08, -0.14, L * 1.0, 0.1, 0.14, 8); }
  pb.rail([-L / 2, 1.15, -0.14], [L / 2, 1.15, -0.14]);
  for (let x = -L / 2; x <= L / 2 + 0.01; x += 1) pb.collide(x, 0, 0.5, 1.2);
  return { wob: 0.05 };
});
def('picket_fence', 2, (pb, o, v) => {
  const L = o.length || 4, n = Math.round(L / 0.3);
  for (let i = 0; i < n; i++) {
    const x = -L / 2 + (i + 0.5) * L / n, h = 1.0 + Math.sin(i * 0.9) * 0.06;
    const c = v === 1 ? [PAL.white, PAL.red, PAL.white, PAL.white][i % 4] : PAL.white;
    pb.boxB(0.16, h, 0.06, c, x, 0, 0, 0, 0, (pb.r() - 0.5) * 0.1); pb.add(G.cone(4), c, x, h + 0.09, 0, 0.11, 0.18, 0.05, 0, PI / 4, 0);
  }
  pb.box(L, 0.1, 0.06, 'white', 0, 0.35, 0.06); pb.box(L, 0.1, 0.06, 'white', 0, 0.8, 0.06);
  pb.sph(0.5, 'snow', 0, 0, 0, L * 1.05, 0.5, 0.7, 10);
  pb.rail([-L / 2, 1.05, 0], [L / 2, 1.05, 0]);
  for (let x = -L / 2; x <= L / 2 + 0.01; x += 1) pb.collide(x, 0, 0.45, 1);
  return { wob: 0.03 };
});
def('lamp_post', 2, (pb, o, v) => {
  if (v) pb.add(G.cylS(10), candy(PAL.red, PAL.white, 8), 0, 2.1, 0, 0.12, 4.2, 0.12);
  else pb.cylB(0.11, 4.2, 'green', 0, 0, 0, 8);
  pb.cylB(0.3, 0.4, 'green', 0, 0, 0, 8); pb.sph(0.16, 'gold', 0, 4.2, 0, 1, 1, 1, 6);
  pb.tor(0.5, 0.07, v ? 'white' : 'green', 0.5, 4.2, 0, 0, 0, 0, PI, 10);
  pb.cylB(0.32, 0.12, 'ink', 1.0, 3.55, 0, 6); pb.lit(() => pb.add(G.frus(0.7, 6), '#FFE3A3', 1.0, 3.25, 0, 0.26, 0.55, 0.26));
  pb.add(G.cone(6), 'green', 1.0, 3.86, 0, 0.36, 0.4, 0.36);
  pb.tor(0.35, 0.12, 'pine', 0, 2.6, -0.14, 0, 0, 0, TAU, 12); pb.sph(0.12, 'red', 0, 2.25, -0.25, 1.5, 1, 1, 6);
  pb.light(1.0, 3.2, 0, '#FFD98A', 11);
  pb.collide(0, 0, 0.35, 4.2);
});
def('string_lights', 1, (pb, o) => {
  const L = o.length || 16;
  for (const sx of [-1, 1]) { pb.cylB(0.12, 5.2, 'darkwood', sx * L / 2, 0, 0, 6); pb.sph(0.18, 'snow', sx * L / 2, 5.25, 0, 1, 0.5, 1, 6); }
  bulbs(pb, [-L / 2, 5.0, 0], [L / 2, 5.0, 0], Math.max(4, Math.round(L / 0.8)), Math.min(1.6, L * 0.08));
  pb.collide(-L / 2, 0, 0.3, 5); pb.collide(L / 2, 0, 0.3, 5);
});
def('sign', 3, (pb, o, v) => {
  const text = o.text || ['THIS WAY', 'ALPENGLOW', 'SLOW ZONE'][v];
  pb.cylB(0.13, 2.9, 'darkwood', -1.0, 0, 0, 6); pb.cylB(0.13, 2.9, 'darkwood', 1.0, 0, 0, 6);
  if (v === 0) pb.add(G.ext('arrowsign', [[-1.4, -0.45], [1.0, -0.45], [1.6, 0], [1.0, 0.45], [-1.4, 0.45]], 0.16), 'wood', 0, 2.2, 0.02);
  else pb.box(3.0, 1.0, 0.16, 'wood', 0, 2.2, 0.02);
  pb.text(text, 2.6, 0.82, -0.05, 2.2, -0.08, 0, { kind: 'wood', bg: v === 2 ? PAL.yellow : '#C99A6A', fg: v === 2 ? PAL.red : PAL.cream });
  snowPillow(pb, 3.0, 0.3, 0, 2.72, 0.02, 0.14);
  pb.collide(0, 0, 1.2, 3);
  return { wob: 0.04 };
});
def('banner_arch', 2, (pb, o, v) => {
  const L = o.length || 14, H = 7, a = v ? PAL.teal : PAL.red, b = PAL.yellow;
  for (const sx of [-1, 1]) { pb.add(G.cylS(10), candy(a, PAL.white, 10), sx * L / 2, H / 2, 0, 0.3, H, 0.3); pb.sph(0.5, b, sx * L / 2, H + 0.3, 0, 1, 1, 1, 10); pb.cylB(0.6, 0.5, 'darkwood', sx * L / 2, 0, 0, 8); }
  pb.box(L - 0.8, 1.8, 0.2, a, 0, H - 1.2, 0.05);
  pb.text(o.text || 'PEAK TOUR', L - 1.6, 1.6, 0, H - 1.2, -0.08, 0, { kind: 'cloth', bg: a, stripe: b, fg: PAL.cream, w: 1024, h: 180 });
  for (let i = 0; i < 12; i++) { const x = -L / 2 + 0.6 + (i + 0.5) * (L - 1.2) / 12; pb.add(G.ext('pen2', [[-0.3, 0], [0.3, 0], [0, -0.7]], 0.04), [PAL.red, PAL.yellow, PAL.blue, PAL.green][i % 4], x, H - 2.1 - Math.sin((i + 0.5) / 12 * PI) * 0.4, 0); }
  bulbs(pb, [-L / 2, H, -0.15], [L / 2, H, -0.15], Math.round(L / 0.9), 0.3);
  pb.collide(-L / 2, 0, 0.5, H); pb.collide(L / 2, 0, 0.5, H);
});
def('billboard', 3, (pb, o, v) => {
  const text = o.text || ['HOT COCOA 2 MI', 'SHRED THE PEAK', 'NIGHT SKI FRI'][v];
  for (const sx of [-3, 3]) pb.boxB(0.35, 8, 0.35, 'darkwood', sx, 0, 0.5);
  pb.segBox([-3, 1, 0.5], [3, 6, 0.5], 0.15, 0.15, 'darkwood'); pb.segBox([3, 1, 0.5], [-3, 6, 0.5], 0.15, 0.15, 'darkwood');
  pb.box(11, 4.6, 0.3, 'cream', 0, 8.6, 0.2);
  pb.text(text, 10.4, 4.0, 0, 8.6, 0.0, 0, { kind: 'board', bg: [PAL.yellow, PAL.teal, PAL.salmon][v], fg: [PAL.red, PAL.cream, PAL.cream][v], emblem: v === 0 ? 'cocoa' : 'peak', stripe: PAL.white, w: 1024, h: 420, size: 0.34 });
  pb.box(11, 0.15, 1.0, 'metal', 0, 6.2, -0.3);
  for (const sx of [-4, 0, 4]) { pb.seg([sx, 11.1, 0.1], [sx, 11.6, -0.8], 0.05, 'metal', 4); pb.lit(() => pb.add(G.cone(6), '#FFE3A3', sx, 11.5, -0.9, 0.25, 0.4, 0.25, 0.9, 0, 0)); }
  snowPillow(pb, 11, 0.6, 0, 10.95, 0.2, 0.2);
  pb.collide(-3, 0.5, 0.6, 8); pb.collide(3, 0.5, 0.6, 8);
});
def('flag', 3, (pb, o, v) => {
  pb.cylB(0.08, 6.5, 'metal', 0, 0, 0, 6); pb.sph(0.15, 'gold', 0, 6.55, 0, 1, 1, 1, 6);
  pb.into('cloth', [0, 6.1, 0]);
  const c = [PAL.red, PAL.teal, PAL.yellow][v], c2 = [PAL.yellow, PAL.cream, PAL.blue][v];
  pb.add(G.boxS(), (x, y) => (Math.floor((y + 0.5) * 3) % 2 ? c : c2), 1.25, 5.6, 0, 2.5, 1.4, 0.06);
  pb.into();
  return { anim: (g) => { const f = g.getObjectByName('cloth'); const ph = v * 2.1; return t => { f.rotation.y = Math.sin(t * 2.3 + ph) * 0.45 - 0.2; }; } };
});
def('lawn_inflatable', 4, (pb, o, v) => {
  pb.into('blob', [0, 0, 0]);
  if (v === 0) { // inflatable penguin in a scarf
    pb.sph(1.4, 'night', 0, 1.6, 0, 1, 1.2, 0.95, 14);
    pb.sph(1.05, 'white', 0, 1.5, -0.42, 1, 1.1, 0.75, 12);
    pb.sph(0.95, 'night', 0, 3.6, 0, 1, 1, 1, 14);
    pb.sph(0.72, 'white', 0, 3.5, -0.5, 1.1, 0.95, 0.65, 11);
    for (const sx of [-1, 1]) { pb.sph(0.14, 'ink', sx * 0.3, 3.72, -0.93, 1, 1.35, 0.7, 7); pb.sph(0.05, 'white', sx * 0.3 - 0.04, 3.8, -1.01, 1, 1, 0.5, 4); }
    pb.cone(0.25, 0.6, 'orange', 0, 3.35, -1.1, -PI / 2, 0, 0, 7);
    for (const sx of [-1, 1]) { pb.sph(0.7, 'night', sx * 1.35, 1.9, 0, 0.35, 1.0, 0.6, 8); pb.sph(0.45, 'orange', sx * 0.55, 0.12, -0.5, 1, 0.35, 1.4, 7); }
    pb.tor(0.85, 0.24, 'red', 0, 2.75, 0, PI / 2, 0, 0, TAU, 14); pb.box(0.4, 1.1, 0.16, 'red', 0.45, 2.2, -0.85, 0, 0, 0.15);
    pb.hemi(0.9, 'red', 0, 4.1, 0, 1, 0.9, 1, 12); pb.tor(0.88, 0.14, 'white', 0, 4.12, 0, PI / 2, 0, 0, TAU, 14); pb.sph(0.28, 'white', 0, 5.0, 0, 1, 1, 1, 8);
  } else if (v === 1) { // inflatable snowman
    pb.sph(1.4, 'white', 0, 1.4, 0, 1, 1, 1, 14); pb.sph(1.0, 'white', 0, 3.4, 0, 1, 1, 1, 14);
    pb.cone(0.2, 0.9, 'warm1', 0, 3.4, -1.3, -PI / 2, 0, 0, 7);
    pb.sph(0.12, 'ink', -0.35, 3.7, -0.88, 1, 1, 1, 5); pb.sph(0.12, 'ink', 0.35, 3.7, -0.88, 1, 1, 1, 5);
    pb.cylB(0.75, 1.1, 'ink', 0, 4.2, 0, 12); pb.cylB(1.1, 0.12, 'ink', 0, 4.2, 0, 12); pb.cylB(0.77, 0.25, 'red', 0, 4.35, 0, 12);
    pb.tor(0.85, 0.22, 'green', 0, 2.55, 0, PI / 2, 0, 0, TAU, 12);
  } else if (v === 2) { // inflatable reindeer
    pb.sph(1.3, 'ginger', 0, 2.0, 0.5, 0.85, 0.85, 1.45, 12);
    for (const sx of [-1, 1]) for (const sz of [-0.5, 1.4]) pb.seg([sx * 0.55, 1.6, sz], [sx * 0.6, 0, sz], 0.28, 'ginger', 7);
    pb.seg([0, 2.4, -0.6], [0, 3.6, -1.2], 0.45, 'ginger', 8);
    pb.sph(0.62, 'ginger', 0, 3.85, -1.45, 1, 0.9, 1.3, 10); pb.sph(0.24, 'red', 0, 3.7, -2.25, 1, 1, 1, 8);
    pb.sph(0.1, 'ink', -0.3, 4.05, -1.85, 1, 1.3, 1, 5); pb.sph(0.1, 'ink', 0.3, 4.05, -1.85, 1, 1.3, 1, 5);
    for (const sx of [-1, 1]) { pb.seg([sx * 0.3, 4.3, -1.3], [sx * 0.8, 5.3, -1.1], 0.09, 'cocoa', 5); pb.seg([sx * 0.8, 5.3, -1.1], [sx * 1.2, 5.6, -0.6], 0.07, 'cocoa', 4); pb.seg([sx * 0.62, 5.0, -1.15], [sx * 0.75, 5.6, -1.6], 0.07, 'cocoa', 4); }
    pb.tor(0.5, 0.12, 'green', 0, 2.6, -0.9, PI / 2 - 0.5, 0, 0, TAU, 12);
  } else { // giant inflatable snow globe with a tiny house
    pb.cylB(1.6, 0.8, 'red', 0, 0, 0, 14); pb.tor(1.6, 0.15, 'gold', 0, 0.8, 0, PI / 2, 0, 0, TAU, 16);
    pb.sph(1.9, 'ice1', 0, 2.5, 0, 1, 1, 1, 14);
    pb.boxB(0.9, 0.8, 0.9, 'ginger', 0, 0.8, 0); pb.roof(1.2, 0.6, 1.1, 'icing', 0, 1.6, 0);
  }
  pb.into();
  for (const sx of [-1, 1]) pb.seg([sx * 1.6, 0, -0.6], [sx * 0.8, 2.2, 0], 0.02, 'ink', 3);
  pb.collide(0, 0, 1.6, 4.5);
  return { anim: (g) => { const b = g.getObjectByName('blob'); const ph = v * 1.7; return t => { const s = Math.sin(t * 2.2 + ph); b.scale.set(1 + s * 0.03, 1 - s * 0.04, 1 + s * 0.03); b.rotation.z = Math.sin(t * 1.1 + ph) * 0.07; }; }, wob: 0.04 };
});
def('mailbox', 2, (pb, o, v) => {
  pb.boxB(0.14, 1.1, 0.14, 'darkwood', 0, 0, 0);
  const c = v ? PAL.red : PAL.blue;
  pb.box(0.5, 0.36, 0.8, c, 0, 1.28, 0); pb.cyl(0.25, 0.8, c, 0, 1.46, 0, PI / 2, 0, 0, 10);
  if (v) for (let i = 0; i < 4; i++) pb.sph(0.07, 'yellow', 0.26, 1.2 + (i % 2) * 0.2, -0.25 + i * 0.17, 0.3, 1, 1, 5);
  pb.box(0.04, 0.4, 0.1, 'yellow', 0.28, 1.65, 0.2); pb.box(0.04, 0.12, 0.25, 'yellow', 0.28, 1.8, 0.3);
  pb.sph(0.3, 'snow', 0, 1.7, 0, 1, 0.35, 1.5, 7);
  pb.collide(0, 0, 0.4, 1.6);
});
function wheel(pb, x, y, z, r, w) { pb.cyl(r, w, 'tire', x, y, z, 0, 0, PI / 2, 10); pb.cyl(r * 0.5, w + 0.04, 'metal', x, y, z, 0, 0, PI / 2, 8); }
def('car', 4, (pb, o, v) => {
  const c = o.color || ['mustard', 'avocado', 'salmon', 'teal'][v];
  pb.boxB(2.0, 0.85, 4.8, c, 0, 0.35, 0); pb.boxB(1.85, 0.75, 3.0, c, 0, 1.2, 0.5);
  pb.box(1.9, 0.6, 2.7, 'glass', 0, 1.55, 0.5);
  for (const sx of [-1, 1]) { pb.box(0.06, 0.4, 3.8, 'wood', sx * 1.01, 0.8, 0.2); pb.box(0.08, 0.08, 3.9, 'cream', sx * 1.02, 1.02, 0.2); }
  pb.box(1.86, 0.62, 0.08, c, 0, 1.55, 0.5);
  for (const sx of [-1, 1]) for (const sz of [-1.55, 1.55]) wheel(pb, sx * 0.95, 0.42, sz, 0.42, 0.3);
  pb.box(2.1, 0.22, 0.25, 'metal', 0, 0.45, -2.45); pb.box(2.1, 0.22, 0.25, 'metal', 0, 0.45, 2.45);
  pb.lit(() => { pb.box(0.4, 0.22, 0.1, '#FFF1B0', -0.65, 0.85, -2.42); pb.box(0.4, 0.22, 0.1, '#FFF1B0', 0.65, 0.85, -2.42); pb.box(0.4, 0.18, 0.1, '#FF5A4A', -0.65, 0.85, 2.42); pb.box(0.4, 0.18, 0.1, '#FF5A4A', 0.65, 0.85, 2.42); });
  snowPillow(pb, 1.9, 3.0, 0, 1.95, 0.5, 0.3); snowPillow(pb, 1.8, 1.2, 0, 1.2, -1.85, 0.15);
  if (v === 2) { pb.boxB(1.4, 0.3, 2.0, 'darkwood', 0, 2.1, 0.5); pb.add(G.boxS(), stripeY(PAL.red, PAL.white, 6), 0, 2.6, 0.5, 0.3, 0.5, 1.6, 0, 0, PI / 2); }
  pb.collide(0, -1.2, 1.3, 2); pb.collide(0, 1.2, 1.3, 2);
  return { wob: 0.05 };
});
def('bus', 2, (pb, o, v) => {
  const c = v ? PAL.teal : PAL.mustard;
  pb.boxB(2.6, 2.7, 10, c, 0, 0.45, 0); pb.box(2.62, 0.3, 10.02, 'ink', 0, 1.3, 0); pb.box(2.62, 0.12, 10.02, 'cream', 0, 2.1, 0);
  for (let i = 0; i < 6; i++) for (const sx of [-1, 1]) pb.box(0.06, 0.8, 1.2, 'glass', sx * 1.31, 2.55, -3.6 + i * 1.45);
  pb.box(2.3, 1.0, 0.08, 'glass', 0, 2.45, -5.02);
  for (const sx of [-1, 1]) for (const sz of [-3.2, 3.2]) wheel(pb, sx * 1.2, 0.55, sz, 0.55, 0.35);
  pb.lit(() => { pb.box(0.45, 0.3, 0.1, '#FFF1B0', -0.85, 1.0, -5.02); pb.box(0.45, 0.3, 0.1, '#FFF1B0', 0.85, 1.0, -5.02); });
  pb.text(o.text || 'PEAK SHUTTLE', 2.3, 0.45, 0, 3.25, -5.06, 0, { kind: 'board', bg: PAL.ink, fg: PAL.yellow, w: 512, h: 100, outline: false });
  for (const sx of [-1, 1]) pb.text('PEAK SHUTTLE', 6, 0.7, sx * 1.33, 1.7, 0, sx * PI / 2, { kind: 'board', bg: c, fg: PAL.red, w: 768, h: 100, outline: true });
  snowPillow(pb, 2.6, 10, 0, 3.15, 0, 0.3);
  pb.collide(0, -3, 1.8, 3.2); pb.collide(0, 0, 1.8, 3.2); pb.collide(0, 3, 1.8, 3.2);
  pb.rail([0, 3.3, -4.6], [0, 3.3, 4.6]);
  return { wob: 0.05 };
});
def('pool_frozen', 2, (pb, o, v) => {
  const W = 8, D = 4.6;
  pb.box(W, 0.12, D, 'ice1', 0, 0.06, 0);
  for (let i = 0; i < 6; i++) pb.box(1.5 + pb.r() * 2.5, 0.02, 0.08, 'white', (pb.r() - 0.5) * W * 0.7, 0.13, (pb.r() - 0.5) * D * 0.7, 0, pb.r() * PI, 0);
  const cc = v ? 'teal' : 'beige';
  pb.box(W + 0.8, 0.3, 0.4, cc, 0, 0.15, -D / 2 - 0.2); pb.box(W + 0.8, 0.3, 0.4, cc, 0, 0.15, D / 2 + 0.2);
  pb.box(0.4, 0.3, D, cc, -W / 2 - 0.2, 0.15, 0); pb.box(0.4, 0.3, D, cc, W / 2 + 0.2, 0.15, 0);
  pb.tor(0.6, 0.22, 'salmon', 1.8, 0.14, 0.6, PI / 2, 0, 0, TAU, 12);
  pb.tor(0.4, 0.05, 'metal', W / 2 - 0.6, 0.6, -D / 2 - 0.1, 0, PI / 2, 0, PI, 8);
  pb.boxB(0.6, 0.5, 2.2, 'white', -W / 2 + 0.5, 0.3, D / 2 + 0.4); pb.box(0.55, 0.08, 2.6, 'blue', -W / 2 + 0.5, 0.85, D / 2 - 0.3);
  pb.sph(0.6, 'snow', -2, 0.15, -0.8, 1.6, 0.3, 1, 8);
  pb.rail([-W / 2, 0.32, -D / 2 - 0.2], [W / 2, 0.32, -D / 2 - 0.2]); pb.rail([-W / 2, 0.32, D / 2 + 0.2], [W / 2, 0.32, D / 2 + 0.2]);
  return { wob: 0.03 };
});
def('train_track', 1, (pb, o) => {
  const L = o.length || 12, n = Math.round(L / 0.8);
  for (let i = 0; i < n; i++) pb.box(2.2, 0.16, 0.36, 'darkwood', 0, 0.08, -L / 2 + (i + 0.5) * L / n, 0, (pb.r() - 0.5) * 0.08, 0);
  for (const sx of [-0.7, 0.7]) { pb.box(0.12, 0.16, L, 'metal', sx, 0.24, 0); }
  pb.rail([-0.7, 0.32, -L / 2], [-0.7, 0.32, L / 2]); pb.rail([0.7, 0.32, -L / 2], [0.7, 0.32, L / 2]);
  return { wob: 0.02 };
});
def('train', 2, (pb, o, v) => {
  const body = v ? PAL.green : PAL.red, trim = PAL.gold;
  // engine (faces -z)
  pb.cyl(1.0, 3.6, body, 0, 1.9, -3.2, PI / 2, 0, 0, 14); pb.tor(1.02, 0.08, trim, 0, 1.9, -4.2, 0, 0, 0, TAU, 14); pb.tor(1.02, 0.08, trim, 0, 1.9, -2.4, 0, 0, 0, TAU, 14);
  pb.cyl(0.85, 0.2, 'ink', 0, 1.9, -5.05, PI / 2, 0, 0, 12); pb.lit(() => pb.cyl(0.3, 0.2, '#FFF1B0', 0, 2.3, -5.15, PI / 2, 0, 0, 10));
  pb.frus(0.55, 0.3, 1.3, 'ink', 0, 3.4, -4.1, 10); pb.tor(0.55, 0.08, trim, 0, 4.05, -4.1, PI / 2, 0, 0, TAU, 10);
  pb.sph(0.4, trim, 0, 3.0, -2.8, 1, 1, 1, 10);
  pb.boxB(2.2, 2.6, 2.2, body, 0, 0.8, -0.6); pb.boxB(2.5, 0.3, 2.5, 'ink', 0, 3.4, -0.6); snowPillow(pb, 2.4, 2.4, 0, 3.75, -0.6, 0.25);
  pb.win(0, 2.6, -1.75, 1.2, 0.8, 0, trim);
  pb.add(G.wedge(), 'cherry', 0, 0.3, -5.4, 2.0, 0.9, 0.9, 0, PI, 0);
  pb.boxB(2.2, 0.5, 6.4, 'ink', 0, 0.4, -2.6);
  for (const sx of [-1, 1]) for (const z of [-4.3, -3.0, -0.6]) { pb.cyl(0.55, 0.22, body, sx * 1.1, 0.6, z, 0, 0, PI / 2, 12); pb.cyl(0.2, 0.26, trim, sx * 1.1, 0.6, z, 0, 0, PI / 2, 8); }
  // two cars: presents wagon + caboose
  pb.boxB(2.2, 1.2, 4, 'blue', 0, 0.5, 3.6); pb.box(2.3, 0.2, 4.1, trim, 0, 1.7, 3.6);
  for (let i = 0; i < 4; i++) { const c = [PAL.red, PAL.yellow, PAL.green, PAL.salmon][i], s = 0.7 + (i % 2) * 0.3; pb.boxB(s, s, s, c, (i % 2 - 0.5) * 0.9, 1.7, 2.3 + i * 0.85, 0, i * 0.4, 0); pb.box(s + 0.02, 0.12, s + 0.02, 'icing', (i % 2 - 0.5) * 0.9, 1.7 + s / 2, 2.3 + i * 0.85, 0, i * 0.4, 0); }
  pb.boxB(2.2, 2.3, 3.2, 'cherry', 0, 0.5, 7.8); pb.roof(2.6, 0.8, 3.6, 'ink', 0, 2.8, 7.8); pb.boxB(1.0, 0.8, 1.4, 'yellow', 0, 3.3, 7.8);
  pb.win(-1.12, 1.8, 7.8, 0.8, 0.7, -PI / 2, trim); pb.win(1.12, 1.8, 7.8, 0.8, 0.7, PI / 2, trim);
  for (const z of [2.4, 4.8, 6.8, 8.8]) for (const sx of [-1, 1]) pb.cyl(0.4, 0.2, 'ink', sx * 1.1, 0.45, z, 0, 0, PI / 2, 10);
  pb.collide(0, -3, 1.6, 4); pb.collide(0, 3.6, 1.6, 3); pb.collide(0, 7.8, 1.6, 3.5);
  return { wob: 0.05 };
});
def('bridge_wood', 1, (pb, o) => {
  const L = o.length || 20, W = 5, dep = o.depth || 8, n = Math.round(L / 0.5);
  for (let i = 0; i < n; i++) pb.box(W, 0.25, 0.46, i % 3 ? 'wood' : '#7C5034', 0, -0.13, -L / 2 + (i + 0.5) * L / n, 0, 0, (pb.r() - 0.5) * 0.02);
  for (const sx of [-1, 1]) {
    pb.box(0.3, 0.4, L, 'darkwood', sx * W / 2, -0.35, 0);
    for (let z = -L / 2; z <= L / 2 + 0.01; z += 2.5) { pb.boxB(0.2, 1.2, 0.2, 'darkwood', sx * (W / 2 - 0.1), 0, z); }
    pb.box(0.18, 0.18, L, 'wood', sx * (W / 2 - 0.1), 1.2, 0); pb.box(0.12, 0.12, L, 'wood', sx * (W / 2 - 0.1), 0.6, 0);
    pb.rail([sx * (W / 2 - 0.1), 1.3, -L / 2], [sx * (W / 2 - 0.1), 1.3, L / 2]);
  }
  for (let z = -L / 2 + 1; z <= L / 2 - 0.9; z += Math.max(4, L / 4)) {
    for (const sx of [-1, 1]) pb.box(0.35, dep, 0.35, 'darkwood', sx * (W / 2 - 0.4), -dep / 2, z);
    pb.segBox([-W / 2 + 0.4, -dep + 0.5, z], [W / 2 - 0.4, -0.6, z], 0.2, 0.2, 'wood'); pb.segBox([W / 2 - 0.4, -dep + 0.5, z], [-W / 2 + 0.4, -0.6, z], 0.2, 0.2, 'wood');
  }
  pb.sph(1, 'snow', 0, 0.0, 0, W / 2 * 0.7, 0.06, L / 2 * 0.9, 10);
  return { wob: 0.04 };
});
def('mine_cart', 2, (pb, o, v) => {
  for (let i = 0; i < 5; i++) pb.box(1.8, 0.12, 0.3, 'darkwood', 0, 0.06, -1.6 + i * 0.8);
  pb.box(0.1, 0.12, 3.6, 'metal', -0.55, 0.18, 0); pb.box(0.1, 0.12, 3.6, 'metal', 0.55, 0.18, 0);
  pb.add(G.frus(0.8, 4), v ? 'warm2' : 'warm1', 0, 1.0, 0, 1.0, 1.0, 1.4, 0, PI / 4, 0);
  pb.box(1.5, 0.12, 2.1, 'cocoa', 0, 1.5, 0);
  for (const sx of [-0.55, 0.55]) for (const z of [-0.6, 0.6]) pb.cyl(0.25, 0.12, 'ink', sx, 0.38, z, 0, 0, PI / 2, 8);
  for (let i = 0; i < 6; i++) pb.add(G.ico(), i % 3 ? 'rock' : 'gold', (pb.r() - 0.5) * 0.9, 1.6 + pb.r() * 0.2, (pb.r() - 0.5) * 1.4, 0.3, 0.25, 0.3, pb.r(), pb.r(), 0);
  pb.collide(0, 0, 1.0, 1.6);
  return { wob: 0.04 };
});

/* ---- terrain park / racing ---- */
def('rail_candy', 1, (pb, o) => {
  const L = o.length || 8;
  pb.add(G.cylS(10), candy(PAL.red, PAL.white, Math.round(L * 2.5)), 0, 0.9, 0, 0.09, L, 0.09, PI / 2, 0, 0);
  for (let z = -L / 2 + 0.5; z <= L / 2 - 0.4; z += Math.max(2, (L - 1) / Math.ceil((L - 1) / 3))) { pb.cylB(0.06, 0.85, 'white', 0, 0, z, 6); pb.cylB(0.3, 0.12, 'red', 0, 0, z, 8); }
  pb.tor(0.35, 0.09, candy(PAL.red, PAL.white, 3), 0, 0.9 + 0.35, L / 2, 0, PI / 2, -PI / 2, PI, 10);
  pb.rail([0, 0.99, -L / 2], [0, 0.99, L / 2]);
});
def('rail_flat', 2, (pb, o, v) => {
  const L = o.length || 8;
  pb.add(G.boxSZ(), (x, y, z) => (((Math.floor((z + 0.5) * 12)) % 2) ? (v ? PAL.teal : PAL.yellow) : PAL.white), 0, 0.6, 0, 0.32, 0.12, L);
  pb.box(0.06, 0.4, L - 0.6, v ? 'teal' : 'blue', 0, 0.35, 0);
  for (const z of [-L / 2 + 0.4, L / 2 - 0.4]) { pb.boxB(0.12, 0.55, 0.12, 'metal', 0, 0, z); pb.boxB(0.9, 0.08, 0.5, 'metal', 0, 0, z); }
  for (let i = 0; i < Math.floor(L); i++) pb.sph(0.07, v ? 'yellow' : 'red', 0.17, 0.6, -L / 2 + 0.5 + i, 0.4, 1, 1, 5);
  pb.rail([0, 0.67, -L / 2], [0, 0.67, L / 2]);
});
def('kicker_deco', 2, (pb, o, v) => {
  const L = o.length || 7, W = o.width || 6, H = o.height || 2.5, a = v ? PAL.teal : PAL.red, b = PAL.yellow;
  for (const sx of [-1, 1]) {
    pb.add(G.wedge(), (x, y, z) => ((Math.floor((z + 0.5) * 5 + (y) * 2) % 2) ? a : b), sx * (W / 2 + 0.2), 0, 0, 0.35, H, L);
    pb.box(0.45, 0.15, Math.hypot(L, H), 'white', sx * (W / 2 + 0.2), H / 2 + 0.05, 0, -Math.atan2(H, L), 0, 0);
    pb.cylB(0.06, 1.6, 'metal', sx * (W / 2 + 0.2), H, L / 2, 5); pb.add(G.ext('kpen', [[0, 0], [0.9, -0.25], [0, -0.5]], 0.04), sx > 0 ? a : b, sx * (W / 2 + 0.2), H + 1.6, L / 2, 1, 1, 1, 0, sx > 0 ? PI : 0, 0);
  }
  // lip: steel coping + painted stripe
  pb.cyl(0.14, W + 0.4, 'steel', 0, H - 0.05, L / 2 + 0.1, 0, 0, PI / 2, 8);
  pb.text(v ? 'BIG AIR' : 'SEND IT', 2.8, 1.0, -W / 2 - 0.4, H * 0.45, L * 0.15, PI / 2, { kind: 'board', bg: b, fg: a, w: 384, h: 140 });
  pb.text(v ? 'BIG AIR' : 'SEND IT', 2.8, 1.0, W / 2 + 0.4, H * 0.45, L * 0.15, -PI / 2, { kind: 'board', bg: b, fg: a, w: 384, h: 140 });
  pb.collide(-W / 2 - 0.2, 0, 0.5, H); pb.collide(W / 2 + 0.2, 0, 0.5, H);
});
// v6: 'quarterpipe_face' = giant sticker-bombed, graffiti-painted wallride backboard for a terrain quarterpipe
def('quarterpipe_face', 1, (pb, o) => {
  const R = 7;
  pb.cyl(R, 0.6, 'white', 0, R + 1.5, 0.4, PI / 2, 0, 0, 24);
  pb.tor(R, 0.35, 'steel', 0, R + 1.5, 0.05, 0, 0, 0, TAU, 32);
  const fm = new T.Mesh(GB.qpFace || (GB.qpFace = new T.CircleGeometry(R * 0.98, 32)), qpFaceMat());
  fm.position.set(0, R + 1.5, 0.08); fm.rotation.y = PI; pb.extra.push(fm);
  for (const sx of [-1, 1]) { pb.segBox([sx * R * 0.6, 0, 1.6], [sx * R * 0.6, R + 1.5, 0.9], 0.5, 0.5, 'steel'); pb.segBox([sx * R * 0.6, 0, 3.6], [sx * R * 0.55, R * 1.5, 0.9], 0.4, 0.4, 'steel'); }
  pb.boxB(2 * R, 0.6, 1.6, 'concrete', 0, 0, 1.4);
  pb.lit(() => { for (let i = 0; i < 20; i++) { const a = i / 20 * TAU; pb.sph(0.22, i % 2 ? '#7FE8FF' : '#FF3FA4', Math.sin(a) * R * 1.0, R + 1.5 + Math.cos(a) * R * 1.0, -0.3, 1, 1, 1, 5); } });
  pb.light(0, R + 1.5, -2, '#9FEFFF', 16);
  pb.collide(0, 0.4, R, 2 * R);
  return { wob: 0.03, autoLight: false };
});
function qpFaceMat() {
  if (GB.qpMat) return GB.qpMat;
  const t = canvasTex(512, 512, (ctx, W) => {
    const r = rng(4242);
    ctx.fillStyle = '#1B1F3A'; ctx.fillRect(0, 0, W, W);
    // spray-paint bursts
    for (let i = 0; i < 7; i++) { const g = ctx.createRadialGradient(r() * W, r() * W, 0, r() * W, r() * W, 90 + r() * 80); const c = ['#FF3FA4', '#2F78EA', '#B6E43A', '#FF8A1E', '#16A3A0'][i % 5]; g.addColorStop(0, c); g.addColorStop(1, 'rgba(0,0,0,0)'); ctx.fillStyle = g; ctx.fillRect(0, 0, W, W); }
    // stickers
    const st = ['PEAK', 'SHRED', 'TOUR', 'RAD', 'SEND', 'YARD', 'POW', 'DROP IN'];
    for (let i = 0; i < 22; i++) {
      ctx.save(); ctx.translate(40 + r() * (W - 80), 40 + r() * (W - 80)); ctx.rotate((r() - 0.5) * 0.9);
      const w = 70 + r() * 90, h = 36 + r() * 30, bg = ['#FFFFFF', '#FFD12A', '#FF3FA4', '#B6E43A', '#2F78EA', '#E0322A', '#FF8A1E'][i % 7];
      ctx.fillStyle = PAL.ink; roundRect(ctx, -w / 2 - 4, -h / 2 - 4, w + 8, h + 8, 10); ctx.fill();
      ctx.fillStyle = bg; if (i % 4 === 3) { ctx.beginPath(); ctx.arc(0, 0, h * 0.8, 0, TAU); ctx.fill(); } else { roundRect(ctx, -w / 2, -h / 2, w, h, 8); ctx.fill(); }
      ctx.fillStyle = bg === '#FFFFFF' || bg === '#FFD12A' || bg === '#B6E43A' ? PAL.ink : '#FFFFFF';
      ctx.font = Math.floor(h * 0.6) + 'px ' + FONT; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillText(st[i % st.length], 0, 2, w - 8);
      ctx.restore();
    }
    // big marker tag across the middle
    ctx.save(); ctx.translate(W / 2, W / 2); ctx.rotate(-0.18);
    ctx.font = '120px ' + FONT; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.lineJoin = 'round';
    ctx.lineWidth = 26; ctx.strokeStyle = PAL.ink; ctx.strokeText('THE YARD', 0, 0);
    ctx.lineWidth = 10; ctx.strokeStyle = '#FFFFFF'; ctx.strokeText('THE YARD', 0, 0);
    ctx.fillStyle = '#FF3FA4'; ctx.fillText('THE YARD', 0, 0);
    ctx.restore();
    // drips
    ctx.fillStyle = '#FF3FA4'; for (let i = 0; i < 9; i++) { const x = 90 + i * 40 + r() * 10; ctx.fillRect(x, W * 0.58, 5, 20 + r() * 60); }
  });
  return (GB.qpMat = makeToon({ map: t, vertexColors: false, grain: 0.3 }));
}

/* cartoon fan: instanced, shirt + hat tinted per instance */
function fanGeometry(skin) {
  const pb = new PB(hashStr('fan' + skin)); pb.jit = 0; pb.useTint = true;
  pb.tintOn = 1;
  pb.sph(0.36, 'white', 0, 0.75, 0, 1, 1.25, 0.85, 6);
  pb.seg([0.28, 1.0, 0], [0.55, 1.7, -0.05], 0.09, 'white', 4); pb.seg([-0.28, 1.0, 0], [-0.55, 1.7, -0.05], 0.09, 'white', 4);
  pb.hemi(0.33, 'white', 0, 1.56, 0, 1.06, 0.95, 1.0, 7); pb.sph(0.09, 'white', 0, 1.9, 0, 1, 1, 1, 4);
  pb.tintOn = 0;
  pb.sph(0.34, skin, 0, 1.4, 0, 1.05, 1, 1, 7);
  pb.sph(0.1, skin, 0.57, 1.76, -0.05, 1, 1, 1, 4); pb.sph(0.1, skin, -0.57, 1.76, -0.05, 1, 1, 1, 4);
  pb.sph(0.05, 'ink', -0.12, 1.5, -0.3, 1, 1.4, 0.6, 4); pb.sph(0.05, 'ink', 0.12, 1.5, -0.3, 1, 1.4, 0.6, 4);
  pb.sph(0.16, 'white', 0, 1.3, -0.27, 1.1, 0.55, 0.5, 5);
  pb.box(0.4, 0.3, 0.35, 'cocoa', 0, 0.15, 0);
  const g = pb.geometry('body', { amp: 0.02, freq: 2 }); g.computeBoundingSphere();
  return g;
}
const FAN_GEO = {};
const FAN_COLS = [PAL.red, PAL.teal, PAL.mustard, PAL.blue, PAL.green, PAL.salmon, PAL.yellow, PAL.avocado, PAL.cherry];
function crowdMesh(count, W, D, seed, seated) {
  const grp = new T.Group(); grp.name = 'crowdFans';
  const r = rng(seed);
  const skins = [PAL.skin1, PAL.skin2, PAL.skin3];
  const per = [0, 0, 0]; const which = [];
  for (let i = 0; i < count; i++) { const s = r() < 0.5 ? 0 : r() < 0.6 ? 1 : 2; which.push(s); per[s]++; }
  const meshes = skins.map((s, k) => {
    if (!per[k]) return null;
    const g = FAN_GEO[s] || (FAN_GEO[s] = fanGeometry(s));
    const m = new T.InstancedMesh(g, crowdMat, per[k]); m.name = 'fans' + k;
    grp.add(m); return m;
  });
  const idx = [0, 0, 0], m4 = new T.Matrix4(), q = new T.Quaternion(), e = new T.Euler(), p = new T.Vector3(), s3 = new T.Vector3();
  const base = [];
  const rows = seated ? seated.rows : 0;
  for (let i = 0; i < count; i++) {
    const k = which[i], mm = meshes[k];
    let x, y = 0, z;
    if (seated) { const row = i % rows, col = Math.floor(i / rows), perRow = Math.ceil(count / rows); x = -W / 2 + (col + 0.5 + (row % 2) * 0.3) * W / perRow; z = row * seated.step; y = row * seated.rise + seated.y0; }
    else { x = (r() - 0.5) * W; z = (r() - 0.5) * D; }
    const ry = (r() - 0.5) * 0.6, sc = 0.85 + r() * 0.35;
    e.set(0, ry, 0); q.setFromEuler(e); m4.compose(p.set(x, y, z), q, s3.set(sc, sc, sc));
    mm.setMatrixAt(idx[k], m4);
    const c = col(FAN_COLS[(r() * FAN_COLS.length) | 0]); mm.setColorAt(idx[k], c);
    base.push([k, idx[k], x, y, z, ry, sc, r() * 6.28]);
    idx[k]++;
  }
  meshes.forEach(m => { if (m) { m.instanceMatrix.needsUpdate = true; if (m.instanceColor) m.instanceColor.needsUpdate = true; m.computeBoundingSphere && m.computeBoundingSphere(); m.frustumCulled = false; } });
  grp.userData.fanBase = base;
  return grp;
}
function crowdAnim(g) {
  const c = g.getObjectByName('crowdFans'); if (!c) return null;
  const base = c.userData.fanBase, meshes = [0, 1, 2].map(k => c.getObjectByName('fans' + k));
  const m4 = new T.Matrix4(), q = new T.Quaternion(), e = new T.Euler(), p = new T.Vector3(), s3 = new T.Vector3();
  let last = -1;
  return t => {
    const step = Math.floor(t * 8); if (step === last) return; last = step; // cheer "on twos"
    const tt = step / 8;
    for (const b of base) {
      const ph = b[7], hop = Math.max(0, Math.sin(tt * 7 + ph)) * 0.35;
      e.set(0, b[5] + Math.sin(tt * 3 + ph) * 0.2, Math.sin(tt * 5 + ph) * 0.12); q.setFromEuler(e);
      m4.compose(p.set(b[2], b[3] + hop, b[4]), q, s3.set(b[6], b[6] * (1 - hop * 0.2), b[6]));
      meshes[b[0]].setMatrixAt(b[1], m4);
    }
    for (const m of meshes) if (m) m.instanceMatrix.needsUpdate = true;
  };
}
def('crowd', 1, (pb, o) => {
  const n = Math.max(1, Math.min(300, o.count || 24)), W = o.width || Math.max(4, Math.sqrt(n) * 2.2), D = o.depth || Math.max(2, Math.sqrt(n) * 1.1);
  pb.extra.push(crowdMesh(n, W, D, (o.seed || 1) * 7 + n, null));
  pb.collide(0, 0, Math.max(W, D) / 2, 2);
  return { anim: crowdAnim };
});
def('grandstand', 2, (pb, o, v) => {
  const W = o.length || 18, rows = 6, step = 1.0, rise = 0.6, a = v ? PAL.teal : PAL.red;
  for (let i = 0; i < rows; i++) { pb.boxB(W, 0.25, 0.9, 'wood', 0, i * rise + 0.5, i * step); pb.boxB(W, i * rise + 0.5, 0.15, i % 2 ? 'beige' : 'cream', 0, 0, i * step - 0.45); }
  for (let x = -W / 2; x <= W / 2 + 0.01; x += W / 6) { pb.boxB(0.25, rows * rise + 4.5, 0.25, 'metal', x, 0, rows * step); pb.boxB(0.2, 4.4, 0.2, 'metal', x, 0, -0.6); }
  pb.add(G.boxSX(), (x) => (Math.floor((x + 0.5) * 12) % 2 ? a : PAL.cream), 0, rows * rise + 4.6, rows * step / 2 - 0.3, W + 1, 0.2, rows * step + 1.4, -0.12, 0, 0);
  for (let i = 0; i < 12; i++) pb.cone(0.5, 0.6, i % 2 ? a : PAL.cream, -W / 2 + (i + 0.5) * W / 12, rows * rise + 4.1 - 0.7, -1.0, PI, 0, 0, 3);
  snowPillow(pb, W + 0.8, rows * step + 1.2, 0, rows * rise + 4.9, rows * step / 2 - 0.3, 0.25);
  pb.text(o.text || 'GO GO GO!', W * 0.6, 1.0, 0, 0.55, -0.6, 0, { kind: 'cloth', bg: a, stripe: PAL.yellow, fg: PAL.cream, w: 768, h: 128 });
  pb.box(W * 0.62, 1.05, 0.1, a, 0, 0.55, -0.55);
  pb.extra.push(crowdMesh(Math.round(W * rows / 1.8), W - 1, 0, 99 + v, { rows, step, rise, y0: 0.75 }));
  pb.collide(0, rows * step / 2, W / 2, rows * rise + 4);
  return { anim: crowdAnim, wob: 0.05 };
});
def('fireworks_launcher', 1, (pb, o) => {
  pb.boxB(1.6, 0.8, 1.2, 'wood', 0, 0, 0); pb.box(1.7, 0.12, 1.3, 'darkwood', 0, 0.8, 0);
  for (let i = 0; i < 4; i++) pb.add(G.cylS(8), stripeY(i % 2 ? PAL.red : PAL.blue, PAL.yellow, 4), -0.55 + i * 0.37, 1.4, 0, 0.16, 1.4, 0.16, (i - 1.5) * 0.08, 0, (i - 1.5) * 0.15);
  pb.text('BOOM', 1.3, 0.45, 0, 0.42, -0.62, 0, { kind: 'board', bg: PAL.red, fg: PAL.yellow, w: 256, h: 90 });
  pb.collide(0, 0, 1.0, 1.5);
  const seed = (o.seed || 0) * 1.7;
  return { anim: (g) => { let next = 0; const p = new T.Vector3(), vv = new T.Vector3(); return t => {
    if (t < next) return; next = t + 2.2 + ((seed + t * 0.37) % 1.3);
    g.getWorldPosition(p); p.y += 30 + (t * 7 % 12);
    for (let k = 0; k < 3; k++) { vv.set(Math.sin(k * 2.1 + t) * 10, 6, Math.cos(k * 2.1 + t) * 10); puff(p, k === 1 ? 'spark' : 'confetti', vv); }
    puff(p, 'boost');
  }; } };
});
function inflatableColumn(pb, x, H, a, b) { for (let i = 0; i < Math.ceil(H / 0.9); i++) pb.add(G.tor(0.45, TAU, 14, 7), i % 2 ? a : b, x, 0.45 + i * 0.85, 0, 0.75, 0.75, 0.75, PI / 2, 0, 0); }
def('checkpoint_gate', 2, (pb, o, v) => {
  const L = o.length || 12, H = 6, a = v ? PAL.teal : PAL.red, b = PAL.yellow;
  pb.into('arch', [0, 0, 0]);
  for (const sx of [-1, 1]) inflatableColumn(pb, sx * L / 2, H, a, b);
  pb.cyl(0.9, L + 0.6, a, 0, H + 0.4, 0, 0, 0, PI / 2, 12);
  pb.box(L * 0.7, 1.4, 0.15, PAL.cream, 0, H + 0.4, -0.85);
  pb.into();
  pb.text(o.text || 'CHECKPOINT', L * 0.68, 1.3, 0, H + 0.4, -0.95, 0, { kind: 'board', bg: PAL.cream, fg: a, stripe: b, w: 768, h: 150 });
  for (const sx of [-1, 1]) for (let i = 0; i < 3; i++) pb.cone(0.3, 0.8, i % 2 ? 'white' : 'warm1', sx * (L / 2 + 1.0 + i * 0.6), 0.4, -0.6, 0, 0, 0, 8);
  pb.collide(-L / 2, 0, 0.9, H); pb.collide(L / 2, 0, 0.9, H);
  return { anim: (g) => { const m = g.getObjectByName('arch'); return t => { const s = Math.sin(t * 2.5) * 0.015; m.scale.set(1 - s, 1 + s, 1 - s); }; } };
});
def('start_gate', 1, (pb, o) => {
  const L = o.length || 10;
  pb.boxB(L + 1, 0.1, 0.8, 'red', 0, -0.02, 0); // polish: flat start line (the old 4 m wooden deck swallowed the rider on slopes)
  for (const sx of [-1, 1]) { pb.boxB(1.2, 5, 1.2, 'red', sx * L / 2, 0, 0); pb.add(G.cone(4), 'yellow', sx * L / 2, 5.8, 0, 1.1, 1.6, 1.1, 0, PI / 4, 0); }
  pb.box(L + 1.2, 1.5, 0.8, 'red', 0, 5.3, 0);
  pb.text(o.text || 'START', L * 0.6, 1.3, 0, 5.3, -0.45, 0, { kind: 'board', bg: PAL.yellow, fg: PAL.red, w: 512, h: 128 });
  ['#FF4A3A', '#FFD24A', '#7EE36A'].forEach((c, i) => { pb.cyl(0.4, 0.2, 'ink', -1.2 + i * 1.2, 4.0, -0.45, PI / 2, 0, 0, 10); pb.lit(() => pb.cyl(0.3, 0.12, c, -1.2 + i * 1.2, 4.0, -0.58, PI / 2, 0, 0, 10)); });
  pb.box(L, 0.15, 0.15, 'yellow', 0, 0.75, -1.3);
  snowPillow(pb, L + 1.4, 1.0, 0, 6.05, 0, 0.2);
  pb.collide(-L / 2, 0, 0.9, 5); pb.collide(L / 2, 0, 0.9, 5);
});
def('finish_gate', 1, (pb, o) => {
  const L = o.length || 16, H = Math.max(8, L * 0.3); // polish: wide gates get a taller arch so the chase camera passes under the sign
  pb.into('arch', [0, 0, 0]);
  for (let i = 0; i <= 16; i++) { const a = i / 16 * PI; pb.sph(1.1, i % 2 ? PAL.red : PAL.yellow, -Math.cos(a) * L / 2, Math.sin(a) * H, 0, 1, 1, 1, 10); }
  pb.into();
  pb.box(L * 0.62, 2.0, 0.2, 'ink', 0, H * 0.72, 0);
  pb.text(o.text || 'FINISH', L * 0.6, 1.9, 0, H * 0.72, -0.12, 0, { kind: 'check', bg: PAL.red, fg: PAL.yellow, w: 768, h: 240, size: 0.62 });
  for (const sx of [-1, 1]) { for (let i = 0; i < 5; i++) { const a = i * 1.3; pb.seg([sx * L * 0.42, H * 0.9, 0], [sx * (L * 0.42 + Math.sin(a) * 1.4), H + 2.5 + i * 0.3, Math.cos(a) * 0.8], 0.02, 'ink', 3); pb.sph(0.55, [PAL.blue, PAL.red, PAL.yellow, PAL.green, PAL.salmon][i], sx * (L * 0.42 + Math.sin(a) * 1.4), H + 3.0 + i * 0.3, Math.cos(a) * 0.8, 0.9, 1.1, 0.9, 8); } }
  pb.collide(-L / 2, 0, 1.2, H); pb.collide(L / 2, 0, 1.2, H);
  return { anim: (g) => { const m = g.getObjectByName('arch'); return t => { const s = Math.sin(t * 2.0) * 0.012; m.scale.set(1 + s, 1 - s, 1); }; } };
});
def('ring', 1, (pb, o) => {
  pb.into('ring', [0, 0, 0]);
  pb.add(G.tor(0.12, TAU, 28, 8), (x, y, z) => (Math.floor((Math.atan2(y, x) / TAU + 0.5) * 16) % 2 ? PAL.gold : PAL.red), 0, 0, 0, 3, 3, 3);
  for (let i = 0; i < 4; i++) { const a = i * PI / 2 + PI / 4; pb.sph(0.3, 'white', Math.cos(a) * 3, Math.sin(a) * 3, 0, 1, 1, 1, 7); }
  pb.into();
  return { ao: false, anim: (g) => { const m = g.getObjectByName('ring'); return t => { m.rotation.z = t * 0.8; m.position.y = Math.sin(t * 2) * 0.15; }; } };
});
let _boostTex = null;
def('boost_pad', 1, (pb, o) => {
  if (!_boostTex) {
    _boostTex = canvasTex(128, 256, (ctx, W, H) => {
      ctx.fillStyle = PAL.ink; ctx.fillRect(0, 0, W, H);
      for (let i = 0; i < 2; i++) { const y = i * H / 2; ctx.fillStyle = i ? PAL.yellow : PAL.red; ctx.beginPath(); ctx.moveTo(10, y + 110); ctx.lineTo(W / 2, y + 30); ctx.lineTo(W - 10, y + 110); ctx.lineTo(W - 10, y + 80); ctx.lineTo(W / 2, y + 0 + 5); ctx.lineTo(10, y + 80); ctx.closePath(); ctx.fill(); }
    });
    _boostTex.wrapT = T.RepeatWrapping; _boostTex.repeat.set(1, 2);
  }
  pb.boxB(4.4, 0.12, 6.4, 'yellow', 0, 0, 0);
  const m = new T.Mesh(G.planeUV(), GB.boostMat || (GB.boostMat = new T.MeshBasicMaterial({ map: _boostTex, fog: true })));
  m.scale.set(3.8, 5.8, 1); m.rotation.x = -PI / 2; m.rotation.z = PI; m.position.y = 0.14; pb.extra.push(m);
  return { anim: () => t => { _boostTex.offset.y = (t * 1.5) % 1; } };
});
def('cave_entrance', 1, (pb, o) => {
  for (let i = 0; i < 9; i++) { const a = i / 8 * PI, rx = -Math.cos(a) * 7.5, ry = Math.sin(a) * 6.5; pb.add(G.dode(), i % 2 ? 'rock' : 'rock3', rx, ry + 0.5, 1.5, 2.8, 2.6, 3.2, pb.r(), pb.r(), pb.r()); }
  pb.add(G.dode(), 'rock2', 0, 6, 4, 9, 5, 6);
  pb.sph(1, 'snow', 0, 10, 3, 8, 2, 5, 12);
  pb.add(G.ext('cavehole', Array.from({ length: 13 }, (_, i) => { const a = i / 12 * PI; return [-Math.cos(a) * 5.6, Math.sin(a) * 5.0]; }), 0.3), '#3A3550', 0, 0, 1.0);
  icicles(pb, -4.6, 4.6, 5.0, 0.6, 14, 1.4);
  pb.collide(-7, 1.5, 2.6, 8); pb.collide(7, 1.5, 2.6, 8);
  return { wob: 0.2 };
});
def('frozen_waterfall', 1, (pb, o) => {
  for (let i = 0; i < 7; i++) pb.add(G.dode(), ['rock3', 'rock', 'rock2'][i % 3], (i - 3) * 3.2, 4 + (i % 3) * 7, 3.5 + (i % 2), 3.4, 6 + (i % 2) * 3, 2.6, 0, pb.r(), 0);
  pb.add(G.dode(), 'rock3', 0, 12, 5, 11, 13, 3.5);
  for (let i = 0; i < 9; i++) {
    const x = -5 + i * 1.25 + (pb.r() - 0.5) * 0.4, top = 22 - Math.abs(i - 4) * 1.5, r = 0.6 + pb.r() * 0.5;
    pb.add(G.frus(0.55, 7), i % 2 ? 'ice1' : 'ice3', x, top / 2, 1.2 - pb.r() * 0.4, r, top, r * 0.8);
    pb.cone(r * 0.8, 1.4, 'ice2', x, top + 0.4, 1.0, PI, 0, 0, 6);
  }
  pb.sph(1, 'ice1', 0, 0.1, -3, 9, 0.25, 5, 14); pb.sph(1, 'ice3', -1, 0.18, -3.5, 4, 0.12, 2, 10);
  pb.sph(1, 'snow', 0, 23, 4, 10, 1.4, 4, 12);
  icicles(pb, -8, 8, 21.5, 0.2, 16, 2.2);
  pb.collide(0, 3, 9, 20);
  return { wob: 0.2 };
});
def('rock_arch', 2, (pb, o, v) => {
  const bands = (x, y) => [PAL.warm1, PAL.warm2, PAL.warm3, '#B86A45'][Math.floor((y + 1.2) * 2.5) & 3];
  pb.add(G.tor(0.3, PI, 14, 7), bands, 0, 0, 0, 7, 9, 6);
  for (const sx of [-1, 1]) pb.add(G.dode(), 'warm2', sx * 7, 1.0, 0, 2.6, 2.4, 2.4, pb.r(), pb.r(), 0);
  pb.sph(1, 'snow', 0, 10.9, 0, 3.0, 0.5, 1.4, 9);
  pb.collide(-7, 0, 2.4, 9); pb.collide(7, 0, 2.4, 9);
  return { wob: 0.25, freq: 0.35 };
});
def('_placeholder', 1, (pb) => { pb.cone(0.6, 1.5, 'orange', 0, 0.75, 0); pb.sph(0.3, 'yellow', 0, 1.6, 0); });

/* ---- v5 landmark set pieces ---- */
// square lattice tower/truss: 4 legs tapering from w0 (base) to w1 (top), rings + X-bracing per level
function lattice(pb, x, z, y0, H, w0, w1, levels, c, r, braceC) {
  const leg = (sx, sz, y) => { const k = (y - y0) / H, w = (w0 + (w1 - w0) * k) / 2; return [x + sx * w, y, z + sz * w]; };
  const C = [[-1, -1], [1, -1], [1, 1], [-1, 1]];
  for (const [sx, sz] of C) pb.seg(leg(sx, sz, y0), leg(sx, sz, y0 + H), r * 1.4, c, 6);
  for (let i = 0; i <= levels; i++) {
    const y = y0 + H * i / levels;
    for (let k = 0; k < 4; k++) { const a = C[k], b = C[(k + 1) % 4]; pb.seg(leg(a[0], a[1], y), leg(b[0], b[1], y), r * 0.6, braceC || c, 4); }
    if (i < levels) {
      const y2 = y0 + H * (i + 1) / levels;
      for (let k = 0; k < 4; k++) { const a = C[k], b = C[(k + 1) % 4]; if ((k + i) % 2) pb.seg(leg(a[0], a[1], y), leg(b[0], b[1], y2), r * 0.6, braceC || c, 4); else pb.seg(leg(b[0], b[1], y), leg(a[0], a[1], y2), r * 0.6, braceC || c, 4); }
    }
  }
}
// parabolic dish shell (opening toward +y, rim radius R, depth d, shell thickness t) as a lathe
function dishGeo(R, d, t, n) {
  const key = 'dish' + R + '_' + d + '_' + n;
  return base(key, () => {
    const f = R * R / (4 * d), pts = [], N = 10;
    for (let i = 0; i <= N; i++) { const r = R * i / N; pts.push(new T.Vector2(Math.max(0.01, r), r * r / (4 * f))); }
    for (let i = N; i >= 0; i--) { const r = R * i / N; pts.push(new T.Vector2(Math.max(0.01, r * 0.98), r * r / (4 * f) - t)); }
    return new T.LatheGeometry(pts, n || 32);
  });
}
let _dishFaceMat = null;
function dishFaceMat() {
  if (_dishFaceMat) return _dishFaceMat;
  const t = canvasTex(512, 512, (ctx, W) => {
    ctx.fillStyle = PAL.white; ctx.fillRect(0, 0, W, W);
    const c = W / 2;
    // radial red/white rim panels
    for (let i = 0; i < 24; i++) { ctx.fillStyle = i % 2 ? PAL.red : PAL.white; ctx.beginPath(); ctx.moveTo(c, c); ctx.arc(c, c, W * 0.5, i / 24 * 6.2832, (i + 1) / 24 * 6.2832); ctx.closePath(); ctx.fill(); }
    ctx.fillStyle = PAL.white; ctx.beginPath(); ctx.arc(c, c, W * 0.42, 0, 6.2832); ctx.fill();
    // v6: big painted resort roundel (mountain badge + chevrons)
    ctx.fillStyle = '#1D2E6E'; ctx.beginPath(); ctx.arc(c, c, W * 0.36, 0, 6.2832); ctx.fill();
    ctx.fillStyle = PAL.white; ctx.beginPath(); ctx.arc(c, c, W * 0.3, 0, 6.2832); ctx.fill();
    drawEmblem(ctx, c, c, W * 0.26, 'peak');
  });
  return (_dishFaceMat = makeToon({ map: t, vertexColors: false, grain: 0.3, side: T.DoubleSide }));
}
def('radar_dish', 3, (pb, o, v) => {
  // v0 "Big Ear" (dish Ø36 m on a lattice base, ~42 m tall), v1 compact Ø22 m on a concrete pedestal,
  // v2 Ø30 m with a painted resort roundel inside. Dish looks toward local -z, tilted up.
  const R = [18, 11, 15][v], depth = R * 0.3, el = [0.75, 1.05, 0.62][v];
  const baseH = [14, 7, 11][v];
  if (v === 1) {
    pb.cylB(4.2, baseH, 'concrete', 0, 0, 0, 12); pb.cylB(4.6, 0.6, 'steel', 0, baseH, 0, 14);
    pb.boxB(2, 2.6, 0.3, 'navy', 0, 0, -4.2); pb.win(-2.5, 4.4, -3.9, 1.2, 0.9, 0.3, 'steel');
    for (let i = 0; i < 8; i++) pb.box(0.15, 0.1, 1.0, 'metal', Math.sin(i) * 0.2, 1.0 + i * 0.75, 4.25, 0, 0, 0);
  } else {
    lattice(pb, 0, 0, 0, baseH, 13, 7, 3, 'white', 0.4, 'steel');
    pb.boxB(13.8, 0.6, 13.8, 'concrete', 0, -0.4, 0);
    pb.boxB(5, 3, 4, 'beige', 7.5, 0, 6); pb.roof(5.6, 1.2, 4.6, 'red', 7.5, 3, 6); pb.win(7.5, 1.8, 3.95, 1.2, 0.9, 0, 'white'); pb.boxB(1, 2, 0.15, 'red', 6.2, 0, 3.95);
    snowPillow(pb, 5.4, 4.4, 7.5, 4.0, 6, 0.25);
  }
  pb.into('head', [0, baseH, 0]);
  pb.cylB(5.2, 1.4, 'red', 0, baseH, 0, 18); pb.tor(5.2, 0.18, 'yellow', 0, baseH + 1.4, 0, PI / 2, 0, 0, TAU, 24);
  const py = baseH + 1.4 + R * 0.42;
  for (const sx of [-1, 1]) { pb.segBox([sx * 3.6, baseH + 1.4, 0], [sx * R * 0.55, py, 0], 1.2, 1.6, 'white'); pb.cyl(1.1, 0.8, 'red', sx * R * 0.55, py, 0, 0, 0, PI / 2, 12); }
  // dish: lathe opens +y; tilt so it opens toward (0, sin el, -cos el)
  const tilt = -(PI / 2 - el);
  _E.set(tilt, 0, 0); const q = new T.Quaternion().setFromEuler(_E);
  const C = new T.Vector3(0, py - R * 0.08, 0.6);
  const rimCol = (x, y, z) => { const a = Math.atan2(x, z), r = Math.hypot(x, z); return r > R * 0.86 ? (Math.floor((a / TAU + 0.5) * 24) % 2 ? PAL.red : PAL.white) : (r > R * 0.5 ? PAL.white : PAL.steel); };
  pb.put(dishGeo(R, depth, 0.5, 36), rimCol, C, q, _S.set(1, 1, 1));
  // back ribs + hub
  for (let i = 0; i < 8; i++) { const a = i / 8 * TAU; const p1 = new T.Vector3(Math.sin(a) * R * 0.95, depth * 0.9 - 0.6, Math.cos(a) * R * 0.95).applyQuaternion(q).add(C), p0 = new T.Vector3(0, -2.6, 0).applyQuaternion(q).add(C);
    pb.seg([p0.x, p0.y, p0.z], [p1.x, p1.y, p1.z], 0.28, 'metal', 4); }
  const hub = new T.Vector3(0, -2.2, 0).applyQuaternion(q).add(C); pb.sph(2.4, 'steel', hub.x, hub.y, hub.z, 1, 1, 1, 10);
  // feed: struts from the rim to the focus, horn + red beacon
  const f = R * R / (4 * depth), F = new T.Vector3(0, f * 0.92, 0).applyQuaternion(q).add(C);
  for (let i = 0; i < 4; i++) { const a = i / 4 * TAU + PI / 4; const p1 = new T.Vector3(Math.sin(a) * R * 0.8, depth * 0.62, Math.cos(a) * R * 0.8).applyQuaternion(q).add(C);
    pb.seg([p1.x, p1.y, p1.z], [F.x, F.y, F.z], 0.22, 'steel', 4); }
  const Fb = new T.Vector3(0, f * 0.92 - 1.6, 0).applyQuaternion(q).add(C);
  pb.put(G.frus(0.4, 10), 'white', F, q, _S.set(1.1, 2.6, 1.1));
  pb.sph(1.0, 'yellow', Fb.x, Fb.y, Fb.z, 1, 1, 1, 8);
  const Ft = new T.Vector3(0, f * 0.92 + 1.6, 0).applyQuaternion(q).add(C);
  pb.lit(() => pb.sph(0.7, '#FF3B30', Ft.x, Ft.y, Ft.z, 1, 1, 1, 8));
  pb.into();
  if (v === 2) { // painted face on the inner surface
    const fg = dishGeo(R, depth, 0.5, 36).clone();
    const P = fg.attributes.position.array, uv = new Float32Array(P.length / 3 * 2);
    for (let i = 0; i < P.length / 3; i++) { uv[i * 2] = 0.5 + P[i * 3] / (2 * R); uv[i * 2 + 1] = 0.5 - P[i * 3 + 2] / (2 * R); P[i * 3 + 1] += 0.06; }
    fg.setAttribute('uv', new T.BufferAttribute(uv, 2));
    const m = new T.Mesh(fg, dishFaceMat()); m.position.copy(C).sub(_P.set(0, baseH, 0)); m.quaternion.copy(q); m.name = 'dishface';
    pb.extra.push(m);
  }
  const lt = new T.Vector3(0, f * 0.92 + 1.6, 0).applyQuaternion(q).add(C);
  pb.light(lt.x, lt.y, lt.z, '#FF3B30', 22);
  if (v !== 1) pb.light(7.5, 1.8, 3.6, '#FFD27A', 9);
  pb.collide(0, 0, v === 1 ? 4.6 : 7.5, baseH + R);
  return { wob: 0.02, ao: true, autoLight: false, anim: (g) => { const h = g.getObjectByName('head'), fm = g.getObjectByName('dishface'); if (fm && h && fm.parent !== h) h.add(fm); const ph = (o.seed || 0) * 1.3 + v; return t => { h.rotation.y = Math.sin(t * 0.06 + ph) * 0.5; }; } };
});
def('observatory', 2, (pb, o, v) => {
  // ~22 m wide, ~19 m tall. Door/annex faces -z.
  const R = 8, Hw = 7, dc = v ? PAL.steel : PAL.white;
  pb.add(G.cylS(24), (x, y) => (y > 0.36 ? PAL.teal : PAL.cream), 0, Hw / 2, 0, R, Hw, R);
  pb.tor(R, 0.25, 'gold', 0, Hw, 0, PI / 2, 0, 0, TAU, 32);
  pb.into('dome', [0, Hw, 0]);
  pb.add(G.hemi(24), dc, 0, Hw, 0, R * 1.02, R * 1.02, R * 1.02);
  for (let i = 0; i < 7; i++) { const a = 0.15 + i * 0.2; pb.box(1.8, 0.3, R * 0.22, 'night', 0, Hw + Math.sin(a) * R * 1.03, -Math.cos(a) * R * 1.03, -(PI / 2 - a), 0, 0); }
  for (let i = 1; i < 12; i++) { const a = i / 12 * PI; pb.tor(R * 1.03, 0.07, 'metal', 0, Hw, 0, 0, a, 0, PI, 24); }
  pb.sph(R * 0.62, 'snow', 0, Hw + R * 0.74, -R * 0.15, 1, 0.3, 1, 14);
  // telescope tube poking out of the slit
  pb.add(G.cyl(14), 'navy', 0, Hw + R * 0.72, -R * 0.55, 1.1, 6.5, 1.1, -0.75, 0, 0);
  pb.tor(1.15, 0.12, 'gold', 0, Hw + R * 0.72 + 2.2, -R * 0.55 - 2.1, 0.82, 0, 0, TAU, 14);
  pb.into();
  // annex with door + windows
  pb.boxB(7, 4.5, 5, 'beige', 0, 0, -R - 1.2); pb.roof(7.8, 1.6, 5.6, 'red', 0, 4.5, -R - 1.2); snowPillow(pb, 7.4, 5.2, 0, 5.8, -R - 1.2, 0.25);
  pb.boxB(1.4, 2.6, 0.2, 'red', 0, 0, -R - 3.75); pb.tor(0.7, 0.12, 'gold', 0, 2.6, -R - 3.85, 0, 0, 0, PI, 12);
  pb.win(-2.3, 2.3, -R - 3.75, 1.1, 1.1, 0, 'white'); pb.win(2.3, 2.3, -R - 3.75, 1.1, 1.1, 0, 'white');
  for (let i = 0; i < 8; i++) { const a = (i + 0.5) / 8 * TAU; if (Math.cos(a) < -0.6) continue; pb.win(Math.sin(a) * (R + 0.05), 4.6, Math.cos(a) * (R + 0.05), 0.9, 1.2, a + PI, 'gold'); }
  for (let i = 0; i < 4; i++) pb.boxB(3, 0.35, 0.8, 'concrete', 0, 0, -R - 4.2 - i * 0.8 + 0.0);
  // antenna mast + beacon, star weather vane
  pb.cylB(0.12, 9, 'metal', 5, Hw, 3.5, 6); pb.lit(() => pb.sph(0.35, '#FF3B30', 5, Hw + 9.2, 3.5, 1, 1, 1, 8)); pb.light(5, Hw + 9.2, 3.5, '#FF3B30', 12);
  pb.add(G.ext('star5', Array.from({ length: 10 }, (_, i) => { const a = i / 10 * TAU, rr = i % 2 ? 0.35 : 0.8; return [Math.sin(a) * rr, Math.cos(a) * rr]; }), 0.15), 'gold', 0, Hw + R + 1.6, 0);
  pb.cylB(0.08, 1.4, 'metal', 0, Hw + R - 0.2, 0, 5);
  pb.text(o.text || 'STARGAZER STATION', 9, 1.4, 0, Hw - 1.3, -R - 0.25, 0, { kind: 'board', bg: PAL.navy, fg: PAL.yellow, stripe: PAL.gold, w: 768, h: 120 });
  pb.light(0, 2.5, -R - 4.5, '#FFD27A', 12);
  pb.collide(0, 0, R + 0.6, Hw + R); pb.collide(0, -R - 1.2, 4, 6);
  return { wob: 0.03, autoLight: false, anim: (g) => { const d = g.getObjectByName('dome'); const ph = v * 2; return t => { d.rotation.y = Math.sin(t * 0.05 + ph) * 0.8; }; } };
});
def('radio_tower', 2, (pb, o, v) => {
  // ~62 m (v0) / ~42 m (v1) red/white lattice mast with guy wires, beacons and a hut at the base.
  const H = v ? 42 : 62, n = Math.round(H / 4);
  for (let i = 0; i < n; i++) lattice(pb, 0, 0, i * H / n, H / n, 3.2 - i * 1.6 / n, 3.2 - (i + 1) * 1.6 / n, 1, Math.floor(i / 2) % 2 ? 'red' : 'white', 0.2, Math.floor(i / 2) % 2 ? 'red' : 'white');
  pb.cylB(0.18, 6, 'metal', 0, H, 0, 6); pb.cylB(0.6, 0.4, 'steel', 0, H, 0, 8);
  for (const y of [H * 0.33, H * 0.66, H]) { pb.lit(() => { for (const sx of [-1, 1]) pb.sph(0.45, '#FF3B30', sx * (1.6 - y / H * 0.8), y, -0.9, 1, 1, 1, 7); }); }
  pb.lit(() => pb.sph(0.5, '#FFFFFF', 0, H + 6.3, 0, 1, 1, 1, 8));
  pb.light(0, H + 6.3, 0, '#FF3B30', 26); pb.light(0, H * 0.5, -1, '#FF3B30', 14);
  // panel antennas + microwave drums
  for (let i = 0; i < 3; i++) { const a = i / 3 * TAU; pb.box(0.4, 3, 0.25, 'white', Math.sin(a) * 1.4, H - 2.5, Math.cos(a) * 1.4, 0, a, 0); }
  pb.add(G.hemi(12), 'white', 1.2, H * 0.72, -1.2, 1.4, 1.4, 0.6, -PI / 2, 0, 0);
  // guy wires to three anchor blocks
  for (let i = 0; i < 3; i++) { const a = i / 3 * TAU + 0.5, Rg = H * 0.42; const ax = Math.sin(a) * Rg, az = Math.cos(a) * Rg;
    pb.boxB(1.6, 0.8, 1.6, 'concrete', ax, 0, az); for (const y of [H * 0.45, H * 0.85]) pb.seg([ax, 0.8, az], [Math.sin(a) * 1.0, y, Math.cos(a) * 1.0], 0.05, 'ink', 3); pb.collide(ax, az, 1.2, 1); }
  // hut
  pb.boxB(4, 3, 3.4, 'mustard', 5, 0, 2); pb.roof(4.6, 1.2, 4, 'teal', 5, 3, 2); snowPillow(pb, 4.4, 3.8, 5, 4.1, 2, 0.22);
  pb.boxB(1, 2, 0.15, 'red', 5, 0, 0.27); pb.win(6.4, 1.8, 0.27, 0.8, 0.7, 0, 'white');
  pb.light(5, 1.8, -0.2, '#FFD27A', 8);
  pb.collide(0, 0, 2.2, H); pb.collide(5, 2, 2.4, 4);
  return { wob: 0.01, autoLight: false, anim: (g) => { const gl = g.getObjectByName('glow'); return t => { if (gl) gl.visible = (Math.floor(t * 1.2) % 2) === 0 || !st.night; }; } };
});
def('mega_kicker_deco', 2, (pb, o, v) => {
  // dressing for a MEGA kicker built in the terrain: ramp runs from z=-L/2 (in-run end) up to the lip at z=+L/2.
  // Side walls with sponsor stripes, an in-run arch (ride through it), lip LED strip, flags and a judges tower.
  const L = o.length || 34, W = o.width || 16, H = o.height || 9, a = v ? PAL.purple : PAL.red, b = v ? PAL.lime : PAL.yellow;
  for (const sx of [-1, 1]) {
    pb.add(G.wedge(), (x, y, z) => (Math.floor((z + 0.5) * 8 + y * 2.0) % 2 ? a : b), sx * (W / 2 + 0.5), 0, 0, 0.6, H + 1.2, L);
    pb.box(0.9, 0.3, Math.hypot(L, H + 1.2), 'white', sx * (W / 2 + 0.5), (H + 1.2) / 2 + 0.1, 0, -Math.atan2(H + 1.2, L), 0, 0);
    // flags at the lip corners
    pb.cylB(0.12, 6, 'metal', sx * (W / 2 + 0.5), H + 1.2, L / 2 - 0.3, 6);
    pb.add(G.ext('pennantM', [[0, 0], [2.6, -0.6], [0, -1.2]], 0.08), sx > 0 ? a : b, sx * (W / 2 + 0.5), H + 7.0, L / 2 - 0.3, 1, 1, 1, 0, sx > 0 ? PI : 0, 0);
    pb.text('MEGA', 7, 2.4, sx * (W / 2 + 0.85), H * 0.42, L * 0.08, sx * -PI / 2, { kind: 'board', bg: b, fg: a, w: 512, h: 176, size: 0.7 });
    pb.collide(sx * (W / 2 + 0.5), L * 0.25, 1.0, H); pb.collide(sx * (W / 2 + 0.5), -L * 0.15, 1.0, H * 0.5);
  }
  // LED strip along the lip (lit at night) + chunky lip edge
  pb.cyl(0.3, W + 1.4, 'white', 0, H - 0.1, L / 2 + 0.15, 0, 0, PI / 2, 8);
  pb.lit(() => { for (let i = 0; i < 14; i++) pb.box(W / 15, 0.18, 0.18, i % 2 ? '#7FE8FF' : '#FFFFFF', -W / 2 + (i + 0.5) * W / 14, H + 0.18, L / 2 + 0.35); });
  for (let i = 0; i < 4; i++) pb.light(-W / 2 + (i + 0.5) * W / 4, H + 0.6, L / 2, '#9FEFFF', 10);
  // in-run arch (inflatable tubes)
  const ah = H * 0.2 + 8.5;
  for (const sx of [-1, 1]) inflatableColumn(pb, sx * (W / 2 + 0.8), ah, a, b);
  pb.add(G.cylS(12), (x, y) => (Math.floor((y + 0.5) * 10) % 2 ? a : b), 0, ah + 0.7, -L / 2 + 0.5, 1.0, W + 3.2, 1.0, 0, 0, PI / 2);
  pb.box(W * 0.62, 1.8, 0.2, 'white', 0, ah + 0.7, -L / 2 - 0.55);
  pb.text(o.text || 'MEGA AIR', W * 0.6, 1.7, 0, ah + 0.7, -L / 2 - 0.7, 0, { kind: 'board', bg: PAL.white, fg: a, stripe: b, w: 768, h: 150 });
  // judges tower beside the landing side
  const tx = W / 2 + 7, tz = L / 2 - 4;
  lattice(pb, tx, tz, 0, H + 4, 3.4, 3.0, 3, 'steel', 0.18, 'steel');
  pb.boxB(4.2, 2.4, 4.2, 'white', tx, H + 4, tz); pb.roof(4.8, 1.0, 4.8, a, tx, H + 6.4, tz);
  pb.lit(() => pb.box(3.4, 1.0, 0.1, '#FFE6A8', tx, H + 5.4, tz - 2.15));
  for (const sx of [-1, 1]) { pb.box(0.8, 0.6, 0.4, 'ink', tx + sx * 1.3, H + 7.6, tz - 1.6); pb.lit(() => pb.box(0.6, 0.45, 0.1, '#FFFFFF', tx + sx * 1.3, H + 7.6, tz - 1.85)); }
  pb.light(tx, H + 7.6, tz - 2.2, '#FFFFFF', 30);
  pb.collide(tx, tz, 2.6, H + 7);
  return { wob: 0.03, autoLight: false };
});
def('ferris_wheel', 1, (pb, o) => {
  // ~36 m tall wheel (R 15) on A-frames, 12 gondolas that stay level while it turns. Faces -z.
  const R = 15, cy = R + 4;
  for (const sz of [-2.2, 2.2]) for (const sx of [-1, 1]) pb.segBox([sx * 9, 0, sz * 1.6], [0, cy, sz], 0.7, 0.7, 'steel');
  pb.seg([0, cy, -2.6], [0, cy, 2.6], 0.8, 'red', 10);
  pb.into('wheel', [0, cy, 0]);
  for (const sz of [-1.3, 1.3]) {
    pb.tor(R, 0.3, 'white', 0, cy, sz, 0, 0, 0, TAU, 48); pb.tor(R * 0.55, 0.18, 'yellow', 0, cy, sz, 0, 0, 0, TAU, 32);
    for (let i = 0; i < 12; i++) { const a = i / 12 * TAU; pb.seg([0, cy, sz], [Math.sin(a) * R, cy + Math.cos(a) * R, sz], 0.16, i % 2 ? 'red' : 'white', 4); }
  }
  pb.cyl(1.6, 3.4, 'red', 0, cy, 0, PI / 2, 0, 0, 14);
  pb.lit(() => { for (let i = 0; i < 36; i++) { const a = i / 36 * TAU; pb.sph(0.28, GLOWS[i % GLOWS.length], Math.sin(a) * R, cy + Math.cos(a) * R, -1.75, 1, 1, 1, 5); }
    for (let i = 0; i < 12; i++) { const a = i / 12 * TAU; for (let k = 1; k < 4; k++) pb.sph(0.2, '#FFE38A', Math.sin(a) * R * k / 4, cy + Math.cos(a) * R * k / 4, -1.6, 1, 1, 1, 4); } });
  pb.into();
  for (let i = 0; i < 12; i++) {
    const nm = 'gon' + i, a = i / 12 * TAU, hx = Math.sin(a) * R, hy = cy + Math.cos(a) * R;
    pb.into(nm, [hx, hy, 0]);
    const c = [PAL.red, PAL.teal, PAL.yellow, PAL.purple][i % 4];
    pb.seg([hx, hy, 0], [hx, hy - 1.2, 0], 0.08, 'metal', 4);
    pb.boxB(2.0, 1.6, 2.2, c, hx, hy - 3.0, 0); pb.add(G.hemi(10), c, hx, hy - 1.4, 0, 1.3, 0.6, 1.4);
    pb.box(2.1, 0.7, 2.3, 'glass', hx, hy - 2.0, 0);
    pb.into();
  }
  // ticket booth + fence
  pb.boxB(3, 2.6, 2.4, 'yellow', 7, 0, -7); pb.add(G.cone(4), 'red', 7, 3.6, -7, 2.4, 2, 2.4, 0, PI / 4, 0);
  pb.win(7, 1.6, -8.25, 1.4, 0.9, 0, 'white');
  pb.text(o.text || 'SKY WHEEL', 9, 1.6, 0, 2.2, -3.6, 0, { kind: 'board', bg: PAL.yellow, fg: PAL.red, w: 640, h: 120 });
  pb.box(9.2, 1.8, 0.2, 'red', 0, 2.2, -3.45); pb.cylB(0.15, 2.2, 'metal', -4.4, 0, -3.45, 5); pb.cylB(0.15, 2.2, 'metal', 4.4, 0, -3.45, 5);
  pb.light(0, cy, -2, '#FFD27A', 28); pb.light(7, 2, -8.5, '#FFD27A', 8);
  pb.collide(-9, 0, 1.5, cy); pb.collide(9, 0, 1.5, cy); pb.collide(0, 0, 3, 6); pb.collide(7, -7, 2, 4);
  return { wob: 0.02, autoLight: false, anim: (g) => {
    const w = g.getObjectByName('wheel'), gs = []; for (let i = 0; i < 12; i++) gs.push(g.getObjectByName('gon' + i));
    return t => { const r = t * 0.12; w.rotation.z = r; for (let i = 0; i < 12; i++) { const a = i / 12 * TAU - r; const m = gs[i]; m.position.set(Math.sin(a) * R, cy + Math.cos(a) * R, 0); m.rotation.z = Math.sin(t * 1.3 + i) * 0.04; } };
  } };
});
let _blimpMat = null;
def('blimp_wreck', 1, (pb, o) => {
  // crashed "PEAK AIR" blimp, ~48 m long, nose ploughed into the snow (nose toward local -z).
  const Lb = 46, Rb = 6.2;
  pb.into('env', [0, 0, 0]);
  const env = (x, y, z) => (Math.floor((z + 1) * 5) % 2 ? PAL.red : PAL.cream);
  pb.add(G.sph(20), env, 0, Rb * 0.78, 0, Rb, Rb, Lb / 2);
  pb.add(G.sph(12), 'cream', 0, Rb * 0.78 + Rb * 0.98, 4, Rb * 0.55, 0.25, Lb * 0.33);
  // torn rear: exposed ribs + deflated fabric lumps
  for (let i = 0; i < 4; i++) pb.tor(Rb * (0.95 - i * 0.12), 0.18, 'metal', 0, Rb * 0.78, Lb / 2 - 2 + i * 1.8, 0, 0, 0.3 + i * 0.4, PI * 1.2, 14);
  pb.sph(1, 'cherry', 2.5, 1.2, Lb / 2 + 4, 4, 1.4, 3.5, 9); pb.sph(1, 'cream', -2.5, 0.9, Lb / 2 + 6, 3, 1.1, 3.2, 8);
  for (const [rx, rz] of [[0, 0], [PI / 2, 0], [PI, 0], [-PI / 2, 0]]) {
    const fin = new T.Quaternion().setFromEuler(new T.Euler(0, 0, rx));
    const p = new T.Vector3(0, Rb * 0.7, 0).applyQuaternion(fin);
    if (rx === PI) continue; // the bottom fin is buried
    pb.put(G.ext('fin', [[0, 0], [0, 5.5], [-4.6, 7.5], [-6.5, 0]], 0.4), rx === 0 ? 'red' : 'yellow', _P.set(p.x, Rb * 0.78 + p.y, Lb * 0.36), new T.Quaternion().setFromEuler(new T.Euler(0, PI / 2, rx, 'ZYX')), _S.set(1, 1, 1));
  }
  // gondola cabin under the front, windows glow at night
  pb.boxB(4, 2.4, 9, 'navy', 0, -0.2, -6); pb.box(4.2, 0.3, 9.2, 'gold', 0, 2.2, -6);
  for (let i = 0; i < 4; i++) for (const sx of [-1, 1]) pb.win(sx * 2.05, 1.2, -9.5 + i * 2.3, 1.2, 0.8, sx * PI / 2, 'gold');
  pb.into();
  // snow ploughed up at the nose + drifts on top
  pb.sph(1, 'snow', 0, 0.4, -Lb / 2 + 2, 9, 3.4, 6, 12);
  pb.sph(1, 'snow', 0, Rb * 1.72, -6, 3.4, 0.6, 10, 10);
  pb.sph(1, 'snow', 4.5, 0.2, 6, 4, 1.4, 12, 10); pb.sph(1, 'snow', -5, 0.2, -2, 3.5, 1.2, 9, 10);
  for (let i = 0; i < 6; i++) pb.add(G.ico(), i % 2 ? 'metal' : 'cherry', (pb.r() - 0.5) * 18, 0.3, -Lb / 2 - 5 - pb.r() * 10, 0.8 + pb.r(), 0.4, 1.0, pb.r(), pb.r(), 0);
  // side lettering (flat decal plates)
  for (const sx of [-1, 1]) pb.text('PEAK AIR', 18, 4.2, sx * (Rb + 0.15), Rb * 0.78 + 0.6, -2, sx > 0 ? -PI / 2 : PI / 2, { kind: 'board', bg: PAL.cream, fg: PAL.red, stripe: PAL.yellow, w: 1024, h: 240, size: 0.66 });
  for (let z = -Lb / 2 + 4; z <= Lb / 2; z += 7) pb.collide(0, z, Rb, Rb * 1.8);
  pb.light(0, 1.2, -11, '#FFD27A', 14);
  return { wob: 0.08, freq: 0.15, autoLight: false, anim: (g) => { const e = g.getObjectByName('env'); if (e) { e.rotation.set(0.1, 0, 0.13); e.position.y = -1.2; } return null; } };
});
def('dam_wall', 1, (pb, o) => {
  // curved concrete dam, ~96 m wide x 32 m tall, convex face toward local -z, frozen spillway in the middle,
  // a crest walkway with grindable railings and lamps. Origin at the foot of the centre of the face.
  const Rr = 70, span = 1.35, Hd = 32, n = 18;
  const Wp = (a, r) => [-Math.sin(a) * r, Rr - Math.cos(a) * r];
  const seg = span / n, w = 2 * Rr * Math.sin(seg / 2) + 0.4;
  for (let i = 0; i < n; i++) {
    const am = -span / 2 + (i + 0.5) * seg, spill = Math.abs(am) < 0.09;
    for (let k = 0; k < 3; k++) {
      if (spill && k === 2) continue;
      const th = 9 - k * 2.6, p = Wp(am, Rr - k * 1.1 - th / 2);
      pb.boxB(w, Hd / 3 + 0.05, th, k % 2 ? 'concrete' : '#ADAABB', p[0], k * Hd / 3, p[1], 0, am, 0);
    }
    if (!spill) {
      const p = Wp(am, Rr - 4.3); pb.boxB(w, 1.2, 4.4, 'steel', p[0], Hd, p[1], 0, am, 0);
      if (i % 3 === 1) { const q = Wp(am, Rr + 0.5); pb.boxB(1.4, Hd / 3 * 2, 1.6, '#C9C6D4', q[0], 0, q[1], 0, am, 0); }
    }
  }
  const rail = (r, y) => { for (let i = 0; i < n; i++) { const a0 = -span / 2 + i * seg, a1 = a0 + seg; if (Math.abs(a0 + seg / 2) < 0.09) continue;
    const p0 = Wp(a0, r), p1 = Wp(a1, r); pb.seg([p0[0], y, p0[1]], [p1[0], y, p1[1]], 0.09, 'yellow', 5); pb.rail([p0[0], y + 0.09, p0[1]], [p1[0], y + 0.09, p1[1]]); } };
  rail(Rr - 2.3, Hd + 2.3); rail(Rr - 6.3, Hd + 2.3);
  for (let i = 0; i <= 6; i++) { const a = -span / 2 + 0.06 + i * (span - 0.12) / 6; if (Math.abs(a) < 0.1) continue; const p = Wp(a, Rr - 2.3);
    pb.cylB(0.14, 5, 'navy', p[0], Hd + 1.2, p[1], 6); pb.lit(() => pb.sph(0.4, '#FFE7A8', p[0], Hd + 6.4, p[1], 1, 1.2, 1, 8)); pb.light(p[0], Hd + 6.4, p[1], '#FFE7A8', 14); }
  // frozen spillway: ice cascade down the face from the gap in the crest
  for (let i = 0; i < 9; i++) { const x = -5 + i * 1.25, hh = Hd * (0.62 + 0.06 * Math.sin(i * 2.1)); pb.add(G.frus(0.6, 7), i % 2 ? 'ice1' : 'ice3', x, hh / 2, -0.8 - (i % 3) * 0.5, 0.9, hh, 1.3); }
  pb.sph(1, 'ice1', 0, 0.2, -6, 9, 0.6, 5, 12);
  // control house on the crest
  const hp = Wp(0.4, Rr - 4.3); pb.boxB(5, 3.4, 3.6, 'mustard', hp[0], Hd + 1.2, hp[1], 0, 0.4, 0); pb.roof(5.6, 1.3, 4.2, 'teal', hp[0], Hd + 4.6, hp[1]);
  const tp = Wp(0.36, Rr - 0.3);
  pb.text(o.text || 'BIG FREEZE DAM', 20, 3, tp[0], 7, tp[1], 0.36, { kind: 'board', bg: PAL.navy, fg: PAL.white, stripe: PAL.ice2, w: 1024, h: 150 });
  for (let i = 0; i < n; i += 2) { const p = Wp(-span / 2 + (i + 0.5) * seg, Rr - 4); pb.collide(p[0], p[1], 4.8, Hd + 3); }
  return { wob: 0.02, ao: true, autoLight: false };
});
def('floodlight', 2, (pb, o, v) => {
  // 20 m stadium light mast, lamp bank faces local -z and down.
  const H = v ? 14 : 20;
  lattice(pb, 0, 0, 0, H, 1.6, 0.8, Math.round(H / 5), 'steel', 0.16, 'steel');
  pb.boxB(2.4, 0.4, 2.4, 'concrete', 0, 0, 0);
  pb.box(6, 3, 0.5, 'navy', 0, H + 1.4, -0.3, -0.35, 0, 0);
  pb.lit(() => { for (let i = 0; i < 3; i++) for (let k = 0; k < 2; k++) pb.box(1.6, 1.1, 0.2, '#FFFFFF', -2 + i * 2, H + 0.8 + k * 1.3, -0.6 + k * 0.45, -0.35, 0, 0); });
  pb.light(0, H + 1.4, -1, '#F4F8FF', 34);
  pb.collide(0, 0, 1.2, H);
  return { wob: 0.01, autoLight: false };
});
def('snowcat', 2, (pb, o, v) => {
  // groomer: ~9 m incl. blade + tiller, faces -z.
  const c = v ? PAL.orange : PAL.red;
  for (const sx of [-1, 1]) { pb.boxB(1.2, 1.3, 5.4, 'tire', sx * 1.9, 0, 0.3); for (let i = 0; i < 9; i++) pb.box(1.24, 0.12, 0.16, 'metal', sx * 1.9, 1.32, -2.2 + i * 0.62); pb.cyl(0.62, 1.3, 'ink', sx * 1.9, 0.65, -2.4, 0, 0, PI / 2, 10); pb.cyl(0.62, 1.3, 'ink', sx * 1.9, 0.65, 3.0, 0, 0, PI / 2, 10); }
  pb.boxB(3.0, 1.2, 4.6, c, 0, 0.9, 0.4);
  pb.boxB(2.6, 1.8, 2.4, c, 0, 2.1, -0.8); pb.box(2.7, 1.1, 2.5, 'glass', 0, 3.25, -0.8); pb.box(2.8, 0.2, 2.6, 'white', 0, 3.95, -0.8);
  pb.box(4.8, 1.3, 0.3, 'yellow', 0, 0.8, -3.6, 0.25, 0, 0); for (const sx of [-1, 1]) pb.seg([sx * 1.2, 1.2, -2.0], [sx * 1.6, 0.9, -3.4], 0.1, 'metal', 4);
  pb.cyl(0.55, 4.4, 'steel', 0, 0.6, 3.8, 0, 0, PI / 2, 10); pb.box(4.6, 0.12, 1.4, 'ink', 0, 0.06, 4.4);
  pb.lit(() => { for (const sx of [-1, 1]) pb.box(0.5, 0.3, 0.1, '#FFF4C8', sx * 0.9, 4.05, -2.05); pb.box(0.3, 0.3, 0.3, '#FF9A2A', 0, 4.2, -0.2); });
  snowPillow(pb, 2.6, 2.4, 0, 4.15, -0.8, 0.15);
  pb.light(0, 3, -5, '#FFF4C8', 12);
  pb.collide(0, 0.3, 2.8, 4);
  return { wob: 0.02, autoLight: false };
});
def('superpipe_deco', 1, (pb, o) => {
  // dressing for a superpipe built in the terrain: two deck lines of banners + light masts, `length` along z, `width` apart.
  const L = o.length || 120, W = o.width || 26, n = Math.max(2, Math.round(L / 24));
  for (const sx of [-1, 1]) {
    for (let i = 0; i <= n; i++) {
      const z = -L / 2 + i * L / n;
      pb.cylB(0.16, 9, 'steel', sx * (W / 2 + 1.5), 0, z, 6);
      pb.box(0.2, 1.2, 4, i % 2 ? PAL.purple : PAL.red, sx * (W / 2 + 1.5), 8, z + 2.2);
      pb.lit(() => pb.box(0.9, 0.5, 0.3, '#FFFFFF', sx * (W / 2 + 1.5) - sx * 0.4, 9.2, z));
      pb.light(sx * (W / 2 + 1.2), 9.2, z, '#E8F4FF', 18);
      pb.collide(sx * (W / 2 + 1.5), z, 0.4, 9);
    }
    pb.add(G.boxSZ(), (x, y, z) => (Math.floor((z + 0.5) * L / 3) % 2 ? PAL.yellow : PAL.white), sx * (W / 2 + 0.8), 0.45, 0, 0.3, 0.9, L);
  }
  pb.text(o.text || 'SUPERPIPE', W * 0.7, 2.8, 0, 6, -L / 2 - 1, 0, { kind: 'board', bg: PAL.purple, fg: PAL.yellow, stripe: PAL.lime, w: 768, h: 150 });
  for (const sx of [-1, 1]) pb.cylB(0.25, 7.4, 'steel', sx * W * 0.36, 0, -L / 2 - 0.9, 6);
  return { wob: 0.01, autoLight: false };
});


/* ------------------------------------------------------------------ v8 course props (SSX-style park + set dressing, made-up brands) */
const BRANDS = [
  ['KOLDFRONT', '#5A3FD6', '#B6E43A', '#FFFFFF'], ['ICEBOX', '#12B3A8', '#FFFFFF', '#0F2A4A'], ['NORTHBOUND', '#141218', '#FF7A1A', '#FFFFFF'],
  ['HIGHLINE', '#E0262A', '#FFD12A', '#FFFFFF'], ['GRIMEWAVE', '#141218', '#C6F432', '#C6F432'], ['RADLINE', '#19C6C0', '#F2368C', '#FFFFFF'],
  ['ZERO-G', '#4A4E5C', '#E8FF2A', '#FFFFFF'], ['PEAK TOUR', '#1D2E6E', '#FFD12A', '#FFFFFF'], ['HYPERPOP', '#FF2D3D', '#18161F', '#FFFFFF'], ['ALPENROSE', '#C8241F', '#F6F7FB', '#FFFFFF'],
];
const brandOf = (o, v, k) => { const b = BRANDS[((o.brand != null ? o.brand | 0 : v * 3) + (k || 0)) % BRANDS.length]; return o.text ? [o.text, b[1], b[2], b[3]] : b; };
const brandStyle = (b, w, h) => ({ kind: 'brand', bg: b[1], stripe: b[2], fg: b[3], w: w || 768, h: h || 160 });
// apply a matrix to everything a def added after `snap` (lists, rails, lights, text meshes): used for tilted / buried variants
function pbSnap(pb) { const s = { lists: {}, rails: pb.rails.length, lights: pb.lights.length, extra: pb.extra.length }; for (const k in pb.lists) s.lists[k] = pb.lists[k].length; return s; }
function pbXform(pb, snap, m) {
  for (const k in pb.lists) for (let i = snap.lists[k] || 0; i < pb.lists[k].length; i++) pb.lists[k][i].applyMatrix4(m);
  const v = new T.Vector3();
  for (let i = snap.rails; i < pb.rails.length; i++) { const r = pb.rails[i]; v.set(r[0], r[1], r[2]).applyMatrix4(m); r[0] = v.x; r[1] = v.y; r[2] = v.z; v.set(r[3], r[4], r[5]).applyMatrix4(m); r[3] = v.x; r[4] = v.y; r[5] = v.z; }
  for (let i = snap.lights; i < pb.lights.length; i++) { const l = pb.lights[i]; v.set(l.x, l.y, l.z).applyMatrix4(m); l.x = v.x; l.y = v.y; l.z = v.z; }
  for (let i = snap.extra; i < pb.extra.length; i++) { const e = pb.extra[i]; e.updateMatrix(); e.applyMatrix4(m); }
}
function drift(pb, x, y, z, w, h, d) { pb.sph(1, 'snow', x, y, z, w, h, d, 12); }
function railPosts(pb, pts, post, foot) {
  for (const p of pts) { pb.seg([p[0], p[1] - 0.05, p[2]], [p[0], p[1] - post, p[2]], 0.06, 'steel', 6); if (foot) pb.box(0.7, 0.08, 0.45, 'metal', p[0], p[1] - post, p[2]); }
}

// kinked rail: flat -> down -> flat. length L (z), drop D. Rail top 1.0 m above the origin at the start; posts sink 1.6 m so it sits on a slope
// that falls D over the middle half. Rails in userData follow the three sections.
def('rail_kinked', 2, (pb, o, v) => {
  const L = o.length || 12, D = o.height || 2.2, y0 = 1.0, a = v ? '#FF2D3D' : '#12B3A8';
  const P = [[0, y0, -L / 2], [0, y0, -L / 4], [0, y0 - D, L / 4], [0, y0 - D, L / 2]];
  for (let i = 0; i < 3; i++) { pb.seg(P[i], P[i + 1], 0.06, i === 1 ? a : PAL.steel, 10); pb.rail(P[i].map((q, k) => k === 1 ? q + 0.06 : q), P[i + 1].map((q, k) => k === 1 ? q + 0.06 : q)); }
  railPosts(pb, [P[0], [0, y0, -L / 4 - 0.4], [0, y0 - D / 2, 0], [0, y0 - D, L / 4 + 0.4], P[3]], 1.6, false);
  for (const q of [P[0], P[3]]) pb.sph(0.09, a, q[0], q[1], q[2], 1, 1, 1, 8);
  return { wob: 0.0, ao: false };
});
// rainbow rail: arched (length L, rise 1.3 m), rail starts / ends 0.8 m up.
def('rail_rainbow', 2, (pb, o, v) => {
  const L = o.length || 10, rise = o.height || 1.3, n = 10, a = v ? PAL.purple : PAL.orange;
  const P = []; for (let i = 0; i <= n; i++) { const t = i / n; P.push([0, 0.8 + rise * Math.sin(t * PI), -L / 2 + t * L]); }
  for (let i = 0; i < n; i++) { pb.seg(P[i], P[i + 1], 0.07, i % 2 ? a : PAL.white, 10); pb.rail([P[i][0], P[i][1] + 0.07, P[i][2]], [P[i + 1][0], P[i + 1][1] + 0.07, P[i + 1][2]]); }
  for (const i of [0, 3, 7, 10]) { const p = P[i]; pb.seg([0, p[1], p[2]], [0, -0.3, p[2]], 0.07, 'steel', 6); pb.box(0.9, 0.1, 0.5, 'metal', 0, 0.02, p[2]); }
  return { wob: 0.0, ao: false };
});
// wall ride: a 10 m wide (x) x 4.5 m tall plywood wall leaning back 15 deg, painted brand face toward -z, braced behind.
def('wallride', 2, (pb, o, v) => {
  const W = o.length || 10, Hh = o.height || 4.5, b = brandOf(o, v), lean = 0.26;
  const cy = Hh / 2 * Math.cos(lean), cz = Hh / 2 * Math.sin(lean), nY = Math.sin(lean), nZ = -Math.cos(lean);
  pb.add(G.box(), '#C99A6A', 0, cy, cz, W, Hh, 0.18, lean, 0, 0);
  pb.add(G.box(), b[1], 0, cy + nY * 0.1, cz + nZ * 0.1, W - 0.4, Hh - 0.4, 0.04, lean, 0, 0);
  pb.text(b[0], W - 1.2, (Hh - 0.6) * 0.42, 0, cy + nY * 0.13, cz + nZ * 0.13, 0, brandStyle(b, 1024, 220)).rotation.x = lean;
  pb.cyl(0.08, W, 'steel', 0, Hh * Math.cos(lean), Hh * Math.sin(lean) - 0.05, 0, 0, PI / 2, 8);
  for (let i = 0; i <= 3; i++) { const x = -W / 2 + 0.3 + i * (W - 0.6) / 3; pb.seg([x, Hh * Math.cos(lean) - 0.2, Hh * Math.sin(lean) + 0.15], [x, 0, Hh * Math.sin(lean) + 2.2], 0.09, 'darkwood', 5); pb.boxB(0.3, 0.2, 0.3, 'concrete', x, 0, Hh * Math.sin(lean) + 2.2); }
  drift(pb, 0, 0, 0.3, W * 0.55, 0.5, 0.9);
  for (let i = 0; i < 4; i++) pb.collide(-W / 2 + (i + 0.5) * W / 4, 0.8, W / 8, Hh);
  return { wob: 0.01 };
});
// shipping container: 12.2 x 2.6 x 2.4 m (length along z), corrugated, brand on the sides; grindable top edges (rails y 2.6).
def('shipping_container', 4, (pb, o, v) => {
  const b = brandOf(o, v), L = 12.2, W = 2.44, Hh = 2.6, c = ['#C8372D', '#1F6FB8', '#2F6B4F', '#E8A12A'][v];
  pb.add(G.boxSZ(), (x, y, z) => (Math.floor((z + 0.5) * 60) % 2 ? c : bright(c, 0.82)), 0, Hh / 2, 0, W, Hh, L);
  for (const sz of [-1, 1]) { pb.box(W + 0.06, Hh + 0.06, 0.16, bright(c, 0.7), 0, Hh / 2, sz * (L / 2 - 0.08)); for (const sx of [-1, 1]) pb.box(0.2, Hh + 0.1, 0.2, bright(c, 0.6), sx * W / 2, Hh / 2, sz * L / 2); }
  for (const sx of [-1, 1]) { pb.box(0.24, 0.2, L + 0.1, bright(c, 0.6), sx * W / 2, Hh, 0); pb.box(0.24, 0.2, L + 0.1, bright(c, 0.6), sx * W / 2, 0.1, 0); }
  for (const sx of [-0.4, 0.4]) pb.box(0.06, Hh * 0.8, 0.06, 'steel', sx, Hh / 2, L / 2 + 0.12);
  for (const sx of [-1, 1]) pb.text(b[0], L * 0.62, Hh * 0.34, sx * (W / 2 + 0.03), Hh * 0.56, 0, -sx * PI / 2, brandStyle(b, 1024, 160));
  drift(pb, 0, Hh, 0, W * 0.5, 0.22, L * 0.48);
  for (const sx of [-1, 1]) pb.rail([sx * (W / 2 - 0.1), Hh + 0.12, -L / 2], [sx * (W / 2 - 0.1), Hh + 0.12, L / 2]);
  for (const z of [-4.2, 0, 4.2]) pb.collide(0, z, 1.9, Hh);
  return { wob: 0.0 };
});
// half-buried coach: the 'bus' (10 m) nose-down in a drift, roof still grindable. Footprint ~3 x 10 m, roof ~2 m above the snow.
def('bus_buried', 2, (pb, o, v) => {
  const sn = pbSnap(pb); DEFS.bus.fn(pb, Object.assign({}, o, { text: o.text || 'PEAK SHUTTLE' }), v);
  const m = new T.Matrix4().makeRotationFromEuler(new T.Euler(-0.16, 0.0, v ? 0.12 : -0.1)); m.setPosition(0, -1.35, 0); pbXform(pb, sn, m);
  drift(pb, 0, 0, -4.8, 2.6, 1.4, 2.2); drift(pb, 0, 0, 0, 2.2, 0.9, 6.0); for (const sx of [-1, 1]) drift(pb, sx * 1.6, 0, 1.0, 1.2, 0.8, 4.5);
  return { wob: 0.04 };
});
// half-buried car (4.8 m), tilted into a drift.
def('car_buried', 4, (pb, o, v) => {
  const sn = pbSnap(pb); DEFS.car.fn(pb, o, v);
  const m = new T.Matrix4().makeRotationFromEuler(new T.Euler(-0.22, 0.3, 0.18)); m.setPosition(0, -0.55, 0); pbXform(pb, sn, m);
  drift(pb, 0, 0, -1.6, 1.6, 0.8, 1.6); drift(pb, 0.6, 0, 0.6, 1.3, 0.55, 2.4);
  return { wob: 0.04 };
});
// scaffolding tower: 4 x 4 m footprint, 12 m tall, deck at 10 m with brand banners and a light bar (camera / DJ tower).
def('scaffold_tower', 2, (pb, o, v) => {
  const Hh = o.height || 12, b = brandOf(o, v), b2 = brandOf(o, v, 4);
  const legs = [[-2, -2], [2, -2], [2, 2], [-2, 2]];
  for (const [x, z] of legs) { pb.cylB(0.07, Hh, 'steel', x, 0, z, 6); pb.boxB(0.5, 0.06, 0.5, 'metal', x, 0, z); }
  for (let y = 2; y <= Hh; y += 2) for (let k = 0; k < 4; k++) { const a = legs[k], c = legs[(k + 1) % 4]; pb.seg([a[0], y, a[1]], [c[0], y, c[1]], 0.05, 'steel', 4); if (y < Hh - 1) pb.seg([a[0], y, a[1]], [c[0], y + 2, c[1]], 0.035, 'metal', 4); }
  pb.boxB(4.4, 0.15, 4.4, 'darkwood', 0, Hh - 2, 0);
  for (const sx of [-1, 1]) pb.box(4.2, 0.08, 0.08, 'yellow', 0, Hh - 0.9, sx * 2.1);
  pb.text(b[0], 4.0, 1.6, 0, Hh - 3.4, -2.06, 0, brandStyle(b, 768, 300));
  pb.text(b2[0], 4.0, 1.6, 2.06, Hh - 5.4, 0, -PI / 2, brandStyle(b2, 768, 300));
  pb.box(3.6, 0.3, 0.4, 'ink', 0, Hh + 0.2, -1.9);
  pb.lit(() => { for (let i = 0; i < 4; i++) pb.box(0.6, 0.4, 0.15, '#FFF6DE', -1.35 + i * 0.9, Hh + 0.2, -2.12); });
  pb.light(0, Hh, -3, '#FFF1D0', 22);
  for (const [x, z] of legs) pb.collide(x, z, 0.5, Hh);
  return { wob: 0.0, autoLight: false };
});
// jumbo screen: 14 x 8 m LED screen 4..12 m up on a truss, faces -z. Screen shows a brand card; frame LEDs glow at night.
def('jumbo_screen', 2, (pb, o, v) => {
  const W = 14, Hs = 8, y0 = 4.5, b = brandOf(o, v);
  for (const sx of [-1, 1]) { lattice(pb, sx * (W / 2 - 0.6), 0.6, 0, y0 + Hs, 1.0, 1.0, 6, 'steel', 0.07, 'metal'); pb.boxB(1.8, 0.5, 1.8, 'concrete', sx * (W / 2 - 0.6), 0, 0.6); }
  pb.box(W + 0.6, Hs + 0.6, 0.8, '#18161F', 0, y0 + Hs / 2, 0.2);
  pb.text(b[0], W, Hs * 0.5, 0, y0 + Hs * 0.6, -0.25, 0, brandStyle(b, 1024, 300));
  pb.text(o.sub || 'LIVE  ·  PEAK TOUR  ·  LIVE', W, Hs * 0.18, 0, y0 + Hs * 0.17, -0.25, 0, { kind: 'brand', bg: '#18161F', stripe: b[2], fg: b[2], w: 1024, h: 110, size: 0.5, outline: false });
  pb.lit(() => { pb.box(W + 0.4, 0.14, 0.1, b[2], 0, y0 + Hs + 0.22, -0.22); pb.box(W + 0.4, 0.14, 0.1, b[2], 0, y0 - 0.22, -0.22); for (const sx of [-1, 1]) pb.box(0.14, Hs + 0.4, 0.1, b[2], sx * (W / 2 + 0.22), y0 + Hs / 2, -0.22); });
  pb.light(0, y0 + Hs / 2, -3, col(b[1]).getHex(), 26);
  for (const sx of [-1, 1]) pb.collide(sx * (W / 2 - 0.6), 0.6, 1.2, y0 + Hs);
  return { wob: 0.0, autoLight: false };
});
// start hut: 5 x 4 m cabin on a 1.2 m deck with a start gate opening toward +z (riders leave toward +z), brand fascia, lamp.
def('start_hut', 2, (pb, o, v) => {
  const b = brandOf(o, v), c = v ? '#2F6B4F' : '#C8372D';
  pb.boxB(8, 1.2, 7, 'darkwood', 0, 0, 0); for (let i = 0; i < 8; i++) pb.box(8.02, 0.05, 0.05, 'wood', 0, 1.2, -3.4 + i);
  pb.boxB(5, 3, 4, c, 0, 1.2, -1.2); pb.prism(5.4, 1.4, 4.6, 'darkwood', 0, 4.2, -1.2, PI / 2);
  pb.add(G.prism(), 'snow', 0, 4.5, -1.2, 4.8, 1.15, 5.0, 0, PI / 2, 0);
  pb.win(-1.4, 2.8, -3.22, 1.2, 0.9, 0, '#F3EAD8'); pb.win(1.4, 2.8, -3.22, 1.2, 0.9, 0, '#F3EAD8');
  pb.box(1.4, 2.2, 0.1, bright(c, 0.6), 0, 2.3, 0.82);
  pb.text(b[0], 4.8, 0.9, 0, 3.9, 0.86, PI, brandStyle(b, 768, 150));
  for (const sx of [-1, 1]) { pb.cylB(0.1, 2.0, PAL.steel, sx * 1.5, 1.2, 3.2, 8); pb.sph(0.14, b[2], sx * 1.5, 3.25, 3.2, 1, 1, 1, 8); }
  pb.cyl(0.05, 3.0, PAL.yellow, 0, 1.75, 3.2, 0, 0, PI / 2, 6);
  pb.lit(() => { pb.box(0.4, 0.3, 0.3, '#FFE3A3', 1.6, 3.5, 0.9); pb.box(0.25, 0.25, 0.25, '#3AFF6A', -1.5, 3.4, 3.2); });
  pb.light(1.6, 3.4, 1.4, '#FFE3A3', 10);
  pb.collide(0, -1.2, 3.0, 4.5);
  return { wob: 0.02, autoLight: false };
});
// tunnel: corrugated half-tube you ride through. Radius 4 m, length L along z (default 18), snow piled on top, light strips inside.
def('tunnel', 2, (pb, o, v) => {
  const L = o.length || 18, R = 4.2, n = Math.round(L / 0.6);
  for (let i = 0; i < n; i++) { const z = -L / 2 + (i + 0.5) * L / n; pb.tor(R, 0.16, i % 2 ? PAL.steel : PAL.metal, 0, 0, z, 0, 0, 0, PI, 18); }
  const shell = new T.CylinderGeometry(R + 0.12, R + 0.12, L, 18, 1, true, -PI / 2, PI); prep(shell);
  pb.add(shell, '#9AA2B8', 0, 0, 0, 1, 1, 1, -PI / 2, 0, 0);
  const cap = new T.CylinderGeometry(R + 0.55, R + 0.55, L - 0.6, 18, 1, true, -1.15, 2.3); prep(cap);
  pb.add(cap, 'snow', 0, 0, 0, 1, 1, 1, -PI / 2, 0, 0);
  for (const sx of [-1, 1]) drift(pb, sx * (R + 0.6), 0, 0, 1.4, 1.6, L * 0.5);
  for (const sz of [-1, 1]) { pb.tor(R + 0.2, 0.35, v ? PAL.yellow : PAL.orange, 0, 0, sz * L / 2, 0, 0, 0, PI, 18); }
  const b = brandOf(o, v); pb.text(b[0], R * 1.5, 1.0, 0, R + 0.6, -L / 2 - 0.4, 0, brandStyle(b, 768, 160));
  pb.lit(() => { for (const sx of [-1, 1]) pb.box(0.12, 0.12, L - 1, '#BFF0FF', sx * R * 0.72, R * 0.68, 0); });
  for (let i = 0; i < 3; i++) pb.light(0, R * 0.7, -L / 2 + (i + 0.5) * L / 3, '#BFF0FF', 9);
  for (const sx of [-1, 1]) for (const sz of [-1, 0, 1]) pb.collide(sx * (R + 0.8), sz * L / 3, 1.0, R);
  return { wob: 0.01, autoLight: false };
});
// ice-fishing shack: 3 x 2.4 m, 2.8 m tall, bright plank walls, stove pipe, glowing window. Faces -z.
def('ice_shack', 3, (pb, o, v) => {
  const c = ['#E0322A', '#1F6FB8', '#F2B623'][v];
  pb.add(G.boxSX(), (x, y, z) => (Math.floor((x + 0.5) * 12) % 2 ? c : bright(c, 0.85)), 0, 1.15, 0, 3, 2.3, 2.4);
  pb.roof(3.4, 0.8, 2.8, 'darkwood', 0, 2.3, 0); pb.add(G.prism(), 'snow', 0, 2.45, 0, 2.9, 0.7, 3.2, 0, PI / 2, 0);
  pb.box(0.9, 1.8, 0.08, bright(c, 0.6), 0.6, 0.95, -1.22); pb.win(-0.7, 1.4, -1.22, 0.6, 0.5, 0, PAL.cream, '#FFC870', false);
  pb.cylB(0.09, 1.4, 'ink', 1.0, 2.4, 0.5, 6); pb.cylB(0.14, 0.12, 'ink', 1.0, 3.75, 0.5, 6);
  pb.boxB(3.2, 0.15, 0.4, 'darkwood', 0, 0, -1.4); pb.cylB(0.18, 0.5, 'darkwood', -1.2, 0, -1.6, 6);
  pb.light(-0.7, 1.4, -1.6, '#FFC870', 7);
  pb.collide(0, 0, 1.8, 2.8);
  return { wob: 0.05, autoLight: false };
});
// light rig: truss arch spanning `length` (default 16 m, 8 m clear) with par-can lights + brand banner. Lights glow at night.
def('light_rig', 2, (pb, o, v) => {
  const L = o.length || 16, Hh = 8, b = brandOf(o, v);
  for (const sx of [-1, 1]) { lattice(pb, sx * L / 2, 0, 0, Hh, 0.6, 0.6, 4, 'steel', 0.05, 'metal'); pb.boxB(1.2, 0.3, 1.2, 'concrete', sx * L / 2, 0, 0); }
  for (const dz of [-0.3, 0.3]) for (const dy of [0, 0.6]) pb.seg([-L / 2, Hh + dy, dz], [L / 2, Hh + dy, dz], 0.05, 'steel', 6);
  for (let i = 0; i <= Math.round(L / 1.2); i++) { const x = -L / 2 + i * 1.2; pb.seg([x, Hh, -0.3], [x + 0.6, Hh + 0.6, 0.3], 0.03, 'metal', 4); }
  pb.text(b[0], L * 0.55, 1.4, 0, Hh - 1.0, -0.35, 0, brandStyle(b, 1024, 180));
  const n = Math.max(4, Math.round(L / 2.2)), cols = ['#FF3FA4', '#3AD7FF', '#FFE14A', '#9CEB7A'];
  for (let i = 0; i < n; i++) { const x = -L / 2 + 1 + i * (L - 2) / (n - 1); pb.cyl(0.22, 0.45, 'ink', x, Hh - 0.35, -0.35, -0.7, 0, 0, 8); pb.lit(() => pb.cyl(0.17, 0.05, cols[i % 4], x, Hh - 0.53, -0.55, -0.7, 0, 0, 8)); }
  for (let i = 0; i < 3; i++) pb.light(-L / 3 + i * L / 3, Hh - 1, -1, cols[i % 4], 14);
  for (const sx of [-1, 1]) pb.collide(sx * L / 2, 0, 0.7, Hh);
  return { wob: 0.0, autoLight: false };
});
// inflatable brand arch: 12 m span, 7 m tall tube arch with a brand banner. Origin centre, riders pass along +z.
def('arch_inflatable', 3, (pb, o, v) => {
  const L = o.length || 12, b = brandOf(o, v), R = L / 2;
  pb.add(G.tor(0.11, PI, 24, 10), (x, y, z) => (Math.floor((Math.atan2(y, x) / PI) * 10) % 2 ? b[1] : b[2]), 0, 0.2, 0, R, R * 1.1, R);
  for (const sx of [-1, 1]) { pb.cyl(1.0, 0.8, b[1], sx * R, 0.4, 0, 0, 0, 0, 12); pb.sph(0.35, 'ink', sx * R, 0.2, -1.0, 1, 0.5, 1, 6); }
  pb.text(b[0], L * 0.62, 1.5, 0, R * 1.1 - 0.6, -0.75, 0, brandStyle(b, 1024, 200));
  for (const sx of [-1, 1]) pb.collide(sx * R, 0, 1.1, R);
  return { wob: 0.02 };
});
// feather flag: 4.6 m teardrop flag on a bent pole, brand colours, sways. 1 x 0.2 m footprint.
def('feather_flag', 4, (pb, o, v) => {
  const b = brandOf(o, v);
  pb.cylB(0.04, 4.6, 'steel', 0, 0, 0, 5); pb.boxB(0.6, 0.12, 0.6, 'metal', 0, 0, 0);
  pb.into('cloth', [0, 0, 0]);
  const g = new T.PlaneGeometry(1, 1, 2, 10); prep(g);
  const p = g.attributes.position.array; for (let i = 0; i < p.length; i += 3) { const t = p[i + 1] + 0.5, x = p[i] + 0.5; const w = 0.85 * Math.sin(Math.min(1, t * 1.25) * PI * 0.62) + 0.15; p[i] = x * w; p[i + 1] = 0.6 + t * 4.0 + x * w * 0.25 * t; }
  g.computeVertexNormals();
  pb.add(g, (x, y, z) => (y > 3.2 && y < 3.7 ? b[2] : x > 0.75 * (y / 4.6) ? bright(b[1], 0.8) : b[1]), 0.04, 0, 0, 1, 1, 1);
  pb.into();
  return { wob: 0.0, ao: false, anim: (grp) => { const f = grp.getObjectByName('cloth'); const ph = v * 1.7 + (o.seed | 0) * 0.37; return t => { if (f) f.rotation.y = Math.sin(t * 1.9 + ph) * 0.35 - 0.3; }; } };
});
// safety net: orange B-net course boundary on poles, `length` along x (default 20 m), 2.2 m tall.
def('safety_net', 1, (pb, o) => {
  const L = o.length || 20, n = Math.max(2, Math.round(L / 4));
  for (let i = 0; i <= n; i++) { const x = -L / 2 + i * L / n; pb.cylB(0.06, 2.5, 'yellow', x, 0, 0, 6); pb.sph(0.08, 'ink', x, 2.5, 0, 1, 1, 1, 6); }
  pb.add(G.boxSX(), (x, y) => (Math.floor((y + 0.5) * 8) % 2 ? '#FF6A1E' : '#F25410'), 0, 1.3, 0, L, 2.0, 0.04);
  pb.box(L, 0.12, 0.06, '#FFFFFF', 0, 2.3, -0.02);
  for (let i = 0; i < n; i++) pb.collide(-L / 2 + (i + 0.5) * L / n, 0, L / n / 2, 2.4);
  return { wob: 0.01, ao: false };
});

/* ------------------------------------------------------------------ ART.build */
const _buildCache = {};
function build(type, opts) {
  const o = Object.assign({ seed: 0, scale: 1 }, opts || {});
  const d = DEFS[type] || DEFS._placeholder;
  const v = o.variant != null ? (o.variant | 0) % d.variants : Math.abs((o.seed | 0)) % d.variants;
  const key = [type, v, o.text || '', o.brand != null ? o.brand : '', o.length || '', o.color || '', o.count || '', o.width || '', o.depth || '', o.height || '', type === 'crowd' || type === 'fireworks_launcher' ? o.seed : ''].join('|');
  let e = _buildCache[key];
  if (!e) {
    const pb = new PB(hashStr(key)); pb.trim = !/crowd|fan|cab|gondola|truck|cat|bus|van|car|snowmobile|sled|container|sign|banner|screen|gate|ramp|kicker|rail|box|tunnel/.test(type);
    const res = d.fn(pb, o, v) || {};
    const g = pb.done({ wob: res.wob, lean: res.lean, freq: res.freq, seed: hashStr(key), ao: res.ao, mat: res.mat, autoLight: res.autoLight });
    g.name = type;
    e = _buildCache[key] = { g, anim: res.anim };
  }
  const g = e.g.clone();
  g.userData = { type, variant: v, colliders: e.g.userData.colliders, rails: e.g.userData.rails, ramps: [], lights: e.g.userData.lights || [], geomKey: key };
  if (e.anim) { const f = e.anim(g); if (f) { g.userData.animate = f; st.animated.push(g); } }
  if (o.scale !== 1) g.scale.multiplyScalar(o.scale);
  return g;
}
/* ------------------------------------------------------------------ characters (v9: 18 unique character concepts, original designs)
   Every rider shares one rig (setPose) but has its own head, body, hands, feet and optional animated flap (cape / tail / scarf /
   banner), built by hooks in riderGeos. Signature colours carry onto the board / ski / sled top sheet (paint.top).
   Players first (PLAYER_COUNT), rivals after. */
const _cc = (a, b, k) => col(a).clone().lerp(col(b), Math.max(0, Math.min(1, k)));
const bright = (c, k) => col(c).clone().multiplyScalar(k);
const camoAt = (x, y, z, sc, cols, seed) => {
  const n = vnoise3(x * sc + seed, y * sc + 3.1, z * sc), m = vnoise3(x * sc * 2.3 + 7, y * sc * 2.3 + seed, z * sc * 2.3);
  return n > 0.6 ? cols[1] : n < 0.38 ? cols[2] : m > 0.64 ? cols[3] || cols[0] : cols[0];
};
const plaidAt = (a, b, s, c1, c2, c3) => { const ia = Math.floor(a / s + 100) % 2, ib = Math.floor(b / s + 100) % 2; return ia && ib ? c2 : ia || ib ? c3 : c1; };
const angA = (x, z) => Math.atan2(x, z);   // around-limb / around-body angle (0 = front)
// face kit: canvas helpers for 256 x 256 face cells (cx, cy = cell centre; eyes sit at ~cy-20, mouth at ~cy+40)
function glowFill(ctx, path, c) {   // self-lit face paint: alpha 0.72 marks emissive texels (USE_EMIT)
  ctx.save(); ctx.globalCompositeOperation = 'destination-out'; ctx.fillStyle = '#000'; ctx.beginPath(); path(); ctx.fill();
  ctx.globalCompositeOperation = 'source-over'; ctx.globalAlpha = 0.72; ctx.fillStyle = c; ctx.beginPath(); path(); ctx.fill(); ctx.restore();
}
function FK(ctx, oy) {
  const ink = PAL.ink, k = { ctx, cx: 128, cy: oy + 128, ink };
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  k.E = (x, y, rx, ry, c, rot) => { ctx.fillStyle = c; ctx.beginPath(); ctx.ellipse(x, y, rx, ry, rot || 0, 0, TAU); ctx.fill(); };
  k.O = (x, y, rx, ry, c, w, rot) => { ctx.strokeStyle = c; ctx.lineWidth = w; ctx.beginPath(); ctx.ellipse(x, y, rx, ry, rot || 0, 0, TAU); ctx.stroke(); };
  k.S = (pts, w, c) => { ctx.strokeStyle = c || ink; ctx.lineWidth = w; ctx.beginPath(); ctx.moveTo(pts[0], pts[1]); if (pts.length === 6) ctx.quadraticCurveTo(pts[2], pts[3], pts[4], pts[5]); else for (let i = 2; i < pts.length; i += 2) ctx.lineTo(pts[i], pts[i + 1]); ctx.stroke(); };
  k.P = (pts, c) => { ctx.fillStyle = c; ctx.beginPath(); for (let i = 0; i < pts.length; i += 2) (i ? ctx.lineTo(pts[i], pts[i + 1]) : ctx.moveTo(pts[i], pts[i + 1])); ctx.closePath(); ctx.fill(); };
  k.G = (path, c) => glowFill(ctx, path, c);
  // round cartoon eye: white, iris, pupil, glint, ink rim; lid 0..1 closes from the top
  k.eye = (x, y, r, iris, look, lid, slit) => {
    look = look || 0;
    ctx.save(); ctx.beginPath(); ctx.ellipse(x, y, r, r * 1.12, 0, 0, TAU); ctx.fillStyle = '#FBF7F2'; ctx.fill(); ctx.clip();
    k.E(x + look, y + r * 0.08, r * 0.64, r * 0.72, iris);
    if (slit) k.E(x + look, y + r * 0.08, r * 0.14, r * 0.6, ink); else k.E(x + look, y + r * 0.08, r * 0.34, r * 0.38, ink);
    k.E(x + look - r * 0.24, y - r * 0.24, r * 0.17, r * 0.17, '#FFFFFF');
    if (lid) { ctx.fillStyle = k.lidC || ink; ctx.fillRect(x - r - 2, y - r * 1.2 - 2, r * 2 + 4, r * 2.24 * lid + 2); }
    ctx.restore(); k.O(x, y, r, r * 1.12, ink, 6);
  };
  return k;
}
// cape / panel outline helper (flat extruded trapezoid hanging from y = 0 down to -h; depth along z)
const capeGeo = (key, wt, wb, h, d) => G.ext('cape_' + key, [[-wt / 2, 0], [wt / 2, 0], [wb / 2, -h], [wb * 0.25, -h * 0.94], [0, -h], [-wb * 0.25, -h * 0.94], [-wb / 2, -h]], d || 0.02);
const flagGeo = () => base('flagSeg', () => new T.BoxGeometry(1, 1, 1, 10, 10, 1));
const RAINBOW = ['#FF4F8B', '#FF9A3A', '#FFE14A', '#5FE08A', '#4FB8FF', '#A06BFF'];

const CHARS = [
  /* ===================================== players ===================================== */
  { // 0 — RATTLES: skeleton. Real bones (ribcage, spine, bone limbs), skull with glowing cyan eyes, torn red scarf.
    name: 'Rattles', blurb: 'Bailed a triple cork in 1986. Came back for the rematch. Still all bones, all style.', stats: { speed: 3, tricks: 5, air: 3 }, pref: 'board',
    jacket: '#15131C', pants: '#EDE6D2', gear: ['#E0262A', '#EDE6D2', '#15131C'], skin: '#EDE6D2', boneC: '#EDE6D2', glowC: '#62F2FF',
    build: [1.0, 1.0], fit: 1.0, torso: 'custom', limb: 'bone', hand: 'bone', foot: 'bone', boot: '#15131C', headMode: 'custom', neck: false, head: [0.92, 1.0, 1.0],
    sleeve: () => '#EDE6D2', pant: () => '#EDE6D2',
    torsoX(C) {
      const { pb, bw, bh } = C, b = C.ch.boneC, d = bright(b, 0.86);
      for (let i = 0; i < 9; i++) pb.sph(0.038, i % 2 ? b : d, 0, (-0.06 + i * 0.07) * bh, -0.075 + 0.02 * Math.sin(i * 0.45), 1.3, 0.75, 1, 7);   // spine
      pb.add(G.frus(1.35, 12), b, 0, -0.1, -0.005, 0.11 * bw, 0.1, 0.085);   // pelvis bowl
      for (const sx of [-1, 1]) pb.sph(0.07, b, sx * 0.1 * bw, -0.07, -0.01, 0.9, 1, 0.45, 8);   // hip wings
      for (let i = 0; i < 5; i++) {   // ribs: arcs from the spine round to the sternum, sloping down at the front
        const y0 = (0.2 + i * 0.062) * bh, w = (0.135 + 0.05 * Math.sin((i + 1) / 6 * PI)) * bw, dd = 0.11 + 0.02 * Math.sin((i + 1) / 6 * PI);
        for (const sx of [-1, 1]) { const pts = []; for (let k = 0; k <= 6; k++) { const a = PI - k / 6 * (PI - 0.38); pts.push([sx * w * Math.sin(a), y0 - 0.05 * (1 - a / PI), dd * Math.cos(a) - 0.01]); } tubeP(pb, pts, 0.024, 0.021, b, 5, false); }
      }
      pb.box(0.05, 0.25 * bh, 0.03, b, 0, 0.32 * bh, 0.11);   // sternum
      for (const sx of [-1, 1]) pb.add(G.sph(8), b, sx * 0.1 * bw, 0.37 * bh, -0.1, 0.07, 0.1, 0.022, 0.15, sx * 0.35, sx * 0.25);   // shoulder blades
      for (const sx of [-1, 1]) { pb.seg([0, 0.47 * bh, 0.08], [sx * 0.2 * bw, 0.45 * bh, 0.0], 0.018, b, 5); pb.sph(0.055, b, sx * 0.205 * bw, 0.44 * bh, 0, 1, 1, 1, 8); }
      pb.tor(0.065, 0.032, '#E0262A', 0, C.NECK - 0.03, -0.01, PI / 2, 0, 0, TAU, 12);   // scarf knot round the neck
      pb.sph(0.04, '#B81C22', 0.05, C.NECK - 0.07, 0.06, 1, 1, 0.8, 7);
    },
    shoulder: C => [0.205 * C.bw, 0.44 * C.bh, 0],
    headX(C) {
      const { pb, R, hy, fz, sideX, hs } = C, b = C.ch.boneC;
      pb.sph(0.03, b, 0, 0.005, -0.01, 1.2, 0.7, 1, 7); pb.sph(0.03, b, 0, 0.05, -0.01, 1.2, 0.7, 1, 7);
      pb.add(G.sph(14), b, 0, hy, 0, sideX, R * hs[1], fz);   // cranium
      pb.sph(R * 0.62, b, 0, hy - R * 0.55, R * 0.26, 1.08, 0.72, 1.0, 10);   // maxilla
      for (const sx of [-1, 1]) pb.sph(R * 0.3, b, sx * R * 0.56, hy - R * 0.34, R * 0.55, 1, 0.75, 1, 7);   // cheekbones
      pb.add(G.boxSX(), (x) => (Math.floor((x + 0.5) * 7) % 2 ? '#FBF7EA' : '#C9BFA4'), 0, hy - R * 0.8, R * 0.74, R * 0.95, R * 0.24, R * 0.3);   // teeth
      pb.sph(R * 0.55, b, 0, hy - R * 1.08, R * 0.24, 1.05, 0.42, 1.0, 10);   // mandible
      pb.add(G.boxSX(), (x) => (Math.floor((x + 0.5) * 7) % 2 ? '#FBF7EA' : '#C9BFA4'), 0, hy - R * 0.98, R * 0.7, R * 0.85, R * 0.16, R * 0.26);
      for (const sx of [-1, 1]) { const a = 0.32; pb.sph(0.022, EM(C.ch.glowC), sx * Math.sin(a) * sideX * 1.0, hy + 0.0, Math.cos(a) * fz * 0.99, 1, 1, 0.55, 7); }
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k, so = '#15131C';
      const r = shock ? 1.2 : 1;
      for (const sx of [-1, 1]) { k.E(cx + sx * 40, cy - 16, 27 * r, 30 * r, so, sx * 0.25); }
      k.P([cx - 10, cy + 26, cx + 10, cy + 26, cx, cy + 8], so); k.E(cx - 6, cy + 22, 7, 9, so); k.E(cx + 6, cy + 22, 7, 9, so);   // nose hole
      k.S([cx - 20, cy - 80, cx - 10, cy - 62, cx - 18, cy - 52, cx - 8, cy - 44], 4, '#9A9078');   // crack
      if (!shock) { k.S([cx - 70, cy - 52, cx - 40, cy - 60, cx - 14, cy - 46], 9, so); k.S([cx + 14, cy - 46, cx + 40, cy - 60, cx + 70, cy - 52], 9, so); }
    },
    flap: { type: 'scarf', build(C) { const { pb } = C, p = [0, C.NECK - 0.04, -0.07];
      pb.segBox(p, [0.05, p[1] - 0.1, -0.33], 0.075, 0.014, '#E0262A'); pb.segBox([0.04, p[1] - 0.02, -0.08], [-0.05, p[1] - 0.2, -0.27], 0.06, 0.014, '#B81C22');
      pb.box(0.04, 0.02, 0.03, '#E0262A', 0.06, p[1] - 0.11, -0.36, 0.3, 0, 0.5); return p; } },
    paint: { top(T) { T.fill('#15131C'); for (let i = 0; i < 7; i++) { const u = 0.08 + i * 0.14; T.poly([[u - 0.03, 0.18], [u + 0.03, 0.82], [u + 0.04, 0.8], [u - 0.02, 0.16]], '#3A3444'); T.poly([[u + 0.03, 0.18], [u - 0.03, 0.82], [u - 0.02, 0.84], [u + 0.04, 0.16]], '#3A3444'); }
      T.dot(0.78, 0.5, 70, '#EDE6D2'); T.dot(0.755, 0.42, 14, '#15131C'); T.dot(0.755, 0.58, 14, '#15131C'); T.rect(0.81, 0.4, 0.84, 0.6, '#EDE6D2');
      T.text('RATTLES', 0.38, 0.5, 96, '#EDE6D2', { stroke: '#E0262A' }); T.rect(0, 0, 1, 0.06, '#E0262A'); T.rect(0, 0.94, 1, 1, '#E0262A'); } },
  },
  { // 1 — ULF STORMBEARD: viking. Horned helm with nose guard, huge braided red beard, fur mantle, round shield on the back.
    name: 'Ulf Stormbeard', blurb: 'Raided every peak in the north. Now he just wants the podium, and your lunch.', stats: { speed: 5, tricks: 2, air: 4 }, pref: 'ski',
    jacket: '#7A2A1E', pants: '#5E472C', gear: ['#C8302A', '#F2C230', '#2A1E18'], skin: '#E8B194', eyeC: '#2E6A9A', face: 'fierce', browC: '#C0502A', hairC: '#C0502A',
    build: [1.25, 1.02], size: 1.06, fit: 1.08, head: [1.0, 1.04, 1.02], collar: 'none', beltC: '#3A2418', mitt: '#5A3A22', boot: '#3A2418', hand: 'mitt',
    sleeve: (t, x, y, z) => (t > 0.8 && t < 0.9 ? (vnoise3(x * 60, y * 60, z * 60) > 0.5 ? '#8E7050' : '#6E5238') : (vnoise3(x * 90, y * 90, z * 90) > 0.5 ? '#9AA0B0' : '#787E8E')),
    pant: (t, up, x, y, z) => (!up && t > 0.15 && t < 0.85 ? ((((y * 14 + angA(x, z) * 0.5) % 1 + 1) % 1 < 0.45) !== (((y * 14 - angA(x, z) * 0.5) % 1 + 1) % 1 < 0.45) ? '#C9B58E' : '#5E472C') : '#5E472C'),
    torsoX(C) {
      const { pb, bw, NECK } = C;
      pb.add(G.tor(0.5, TAU, 18, 7), furF('#6E5238', '#9A7A54', 40, 0.5), 0, NECK - 0.07, -0.01, 0.17 * bw, 0.13, 0.13, PI / 2, 0, 0);   // fur mantle
      pb.box(0.09, 0.07, 0.03, '#F2C230', 0, -0.12, C.frontZ(-0.12) + 0.03);   // buckle
      for (const sx of [-1, 1]) pb.segBox([sx * 0.13 * bw, 0.45, 0.05], [-sx * 0.12 * bw, -0.05, 0.16], 0.04, 0.02, '#3A2418');   // crossed straps (front)
      // round shield on the back: red / cream quarters, iron rim, gold boss
      const sh = (x, y, z) => { const r = Math.hypot(x, z); return r > 0.86 ? '#8F96AE' : r < 0.22 ? '#F2C230' : (x * z > 0 ? '#C8302A' : '#F3EAD8'); };
      pb.add(G.cyl(18), sh, 0, 0.26, -0.2, 0.25, 0.03, 0.25, PI / 2, 0, 0); pb.sph(0.06, '#F2C230', 0, 0.26, -0.22, 1, 1, 0.6, 8);
    },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, ch = C.ch, hc = ch.hairC;
      pb.sph(R * 1.02, hc, 0, hy - 0.07, -R * 0.55, 1.02, 0.85, 0.7, 10);   // hair at the back
      pb.add(G.sph(14), furF(hc, bright(hc, 0.82), 22), 0, hy - R * 0.78, R * 0.3, sideX * 1.02, R * 0.82, fz * 0.78);   // beard mass
      pb.sph(0.06, bright(hc, 1.1), 0, hy - 0.03, fz * 0.92, 1.7, 0.45, 0.6, 8);   // moustache
      for (const sx of [-1, 1]) { let y = hy - R * 1.35, z = R * 0.52; for (let i = 0; i < 4; i++) { pb.sph(0.033 - i * 0.003, i % 2 ? bright(hc, 0.85) : hc, sx * 0.045, y, z, 1, 1.3, 1, 7); y -= 0.045; z += 0.01; } pb.tor(0.024, 0.01, '#F2C230', sx * 0.045, y + 0.03, z, PI / 2, 0, 0, TAU, 8); }
      // helm: steel dome, bronze band, ridge, nose guard
      pb.add(G.hemi(16), '#B8C0D0', 0, hy + 0.035, -0.004, sideX * 1.14, R * 1.06 * 1.08, fz * 1.14);
      pb.add(OPEN(1, 16), '#C8902E', 0, hy + 0.05, -0.004, sideX * 1.16, 0.04, fz * 1.16);
      pb.box(0.025, 0.02, R * 2.1, '#C8902E', 0, top + 0.02, -0.01, 0, 0, 0);
      pb.box(0.03, 0.1, 0.022, '#B8C0D0', 0, hy + 0.0, fz * 1.13);
      for (const sx of [-1, 1]) {   // horns: curve out, then up and forward
        const pts = qbez([sx * sideX * 1.02, hy + 0.07, 0], [sx * 0.33, hy + 0.08, 0.0], [sx * 0.3, hy + 0.34, 0.08], 5);
        tubeP(pb, pts, 0.042, 0.016, k => _cc('#E8DCC0', '#FBF7EA', k), 8); pb.cone(0.016, 0.06, '#FBF7EA', sx * 0.295, hy + 0.37, 0.095, 0.3, 0, -sx * 0.05, 6);
        pb.tor(0.04, 0.012, '#C8902E', sx * sideX * 1.06, hy + 0.07, 0, 0, PI / 2, 0, TAU, 10);
      }
    },
    paint: { jacket(P) { P.band(0, 1, '#7A2A1E'); P.band(0.62, 1, '#787E8E'); for (let i = 0; i < 60; i++) for (let j = 0; j < 7; j++) P.circle((i + (j % 2) * 0.5) / 60, 0.66 + j * 0.05, 2.5, '#9AA0B0');
        P.band(0.6, 0.64, '#F2C230'); for (let i = 0; i < 24; i++) P.poly([[i / 24, 0.13], [i / 24 + 1 / 48, 0.2], [(i + 1) / 24, 0.13]], '#F2C230'); P.band(0.1, 0.12, '#F2C230'); },
      top(T) { T.fill('#2A1E18'); T.rect(0, 0.1, 1, 0.9, '#C8302A'); for (let i = 0; i < 20; i++) T.poly([[i / 20, 0.1], [i / 20 + 0.025, 0.2], [(i + 1) / 20, 0.1]], '#F2C230'); for (let i = 0; i < 20; i++) T.poly([[i / 20, 0.9], [i / 20 + 0.025, 0.8], [(i + 1) / 20, 0.9]], '#F2C230');
        T.text('STORMBEARD', 0.5, 0.5, 74, '#F3EAD8', { stroke: '#2A1E18', italic: false }); } },
  },
  { // 2 — PRISM: unicorn. Horse head with a glowing spiral horn and a rainbow mane, hooves, rainbow tail, pastel hoodie.
    name: 'Prism', blurb: 'Gallops on powder and leaves a rainbow on every landing. Very real. Do not ask.', stats: { speed: 2, tricks: 4, air: 5 }, pref: 'board',
    jacket: '#F6F2FF', jacket2: '#C8B6FF', pants: '#C8B6FF', gear: ['#FF5FA8', '#7FD8FF', '#FFD95A'], skin: '#FBF8FF', eyeC: '#7A3CE0',
    build: [0.98, 1.0], fit: 1.12, head: [0.95, 1.0, 1.0], headMode: 'custom', neckC: '#FBF8FF', neckR: 1.3, hood: true, hoodC: '#C8B6FF', hand: 'hoof', mitt: '#B9A4F0', foot: 'hoof', boot: '#B9A4F0', fluff: '#FBF8FF',
    sleeve: t => (t > 0.86 ? RAINBOW[Math.min(5, ((t - 0.86) / 0.14 * 6) | 0)] : '#F6F2FF'),
    pant: (t, up) => (!up && t > 0.9 ? '#B9A4F0' : !up && Math.abs(t - 0.12) < 0.05 ? '#FFFFFF' : '#C8B6FF'),
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, w = C.ch.skin;
      pb.add(G.sph(14), w, 0, hy, -0.005, sideX, R, fz);   // cranium
      pb.add(G.sph(12), w, 0, hy - R * 0.5, R * 0.95, R * 0.5, R * 0.5, R * 1.15, -0.42, 0, 0);   // long snout
      pb.add(G.sph(10), '#F1E8FF', 0, hy - R * 0.98, R * 1.72, R * 0.5, R * 0.42, R * 0.48, -0.3, 0, 0);   // muzzle
      for (const sx of [-1, 1]) pb.sph(0.012, '#9A7ABA', sx * R * 0.2, hy - R * 0.86, R * 2.12, 1, 1.5, 0.6, 6);
      pb.seg([-0.03, hy - R * 1.28, R * 1.98], [0.03, hy - R * 1.28, R * 1.98], 0.005, '#9A7ABA', 4);
      for (const sx of [-1, 1]) pb.sph(R * 0.3, w, sx * R * 0.55, hy - R * 0.45, R * 0.2, 0.8, 1.2, 1, 8);   // cheeks
      for (const sx of [-1, 1]) { pb.cone(0.042, 0.12, w, sx * R * 0.55, top + 0.02, -R * 0.15, -0.15, 0, -sx * 0.35, 6); pb.cone(0.022, 0.07, '#FFB3D0', sx * R * 0.56, top + 0.01, -R * 0.1, -0.15, 0, -sx * 0.35, 5); }
      // spiral horn (light stripes self-lit)
      const hb = [0, hy + R * 0.8, R * 0.5];
      pb.add(G.cone(12), (x, y, z) => ((((y * 4 + angA(x, z) / TAU) % 1) + 1) % 1 < 0.5 ? '#FFC93A' : EM('#FFF3B0')), hb[0], hb[1] + 0.11, hb[2] + 0.05, 0.036, 0.25, 0.036, 0.42, 0, 0);
      // rainbow mane: forelock, crest and down the back of the neck, flicked to the side
      const mane = [[0.35, 1.04, 0.05], [-0.1, 1.08, 0.065], [-0.6, 1.08, 0.07], [-1.1, 1.06, 0.072], [-1.6, 1.04, 0.07], [-2.1, 1.0, 0.066], [-2.5, 0.95, 0.06]];
      mane.forEach(([a, rr, s], i) => pb.sph(s, RAINBOW[i % 6], 0.03 + i * 0.006, hy + Math.cos(a) * R * rr, Math.sin(a) * R * rr, 1.15, 1, 1.2, 8));
      for (let i = 0; i < 3; i++) pb.sph(0.052 - i * 0.006, RAINBOW[(i + 3) % 6], 0.05, hy - R - 0.03 - i * 0.06, -R * 0.75 - i * 0.02, 1.1, 1.2, 1, 7);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      for (const sx of [-1, 1]) {
        k.E(cx + sx * 54, cy - 24, 30, 24, 'rgba(255,140,200,0.35)');
        if (shock) { k.E(cx + sx * 54, cy - 22, 23, 26, '#FBF7F2'); k.E(cx + sx * 54, cy - 20, 6, 6, k.ink); k.O(cx + sx * 54, cy - 22, 23, 26, k.ink, 6); }
        else { k.eye(cx + sx * 54, cy - 22, 22, '#8A4BE8', sx * 3); }
        for (let i = 0; i < 3; i++) k.S([cx + sx * (62 + i * 8), cy - 44 + i * 4, cx + sx * (74 + i * 9), cy - 56 + i * 6], 5);   // lashes
      }
      k.E(cx - 70, cy + 8, 9, 5, '#FF8FC4'); k.E(cx + 70, cy + 8, 9, 5, '#FF8FC4');
    },
    flap: { type: 'tail', build(C) { const { pb } = C, p = [0, -0.07, -0.14];
      const pts = qbez(p, [0, -0.2, -0.36], [0.02, -0.46, -0.42], 6);
      pts.forEach((q, i) => { if (i) pb.sph(0.06 - i * 0.004, RAINBOW[i % 6], q[0], q[1], q[2], 1.2, 1.1, 1, 8); });
      pb.sph(0.04, '#FBF8FF', p[0], p[1], p[2], 1, 1, 1, 6); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#F6F2FF'); P.band(0, 0.1, '#C8B6FF'); RAINBOW.forEach((c, i) => P.poly([[0.3, 0.68 - i * 0.035], [0.7, 0.48 - i * 0.035], [0.7, 0.45 - i * 0.035], [0.3, 0.65 - i * 0.035]], c));
        P.star(0.62, 0.72, 16, '#FFD95A'); P.text('PRISM', 0, 0.62, 40, '#FF5FA8', { stroke: '#FFFFFF', lw: 6 }); },
      top(T) { T.gradL('#FFC3E1', '#C9E8FF', '#E3D2FF'); RAINBOW.forEach((c, i) => T.rect(0, 0.2 + i * 0.1, 1, 0.3 + i * 0.1, _cc(c, '#FFFFFF', 0.25).getStyle()));
        for (const u of [0.12, 0.85]) { T.dot(u, 0.5, 38, '#FFFFFF'); T.dot(u + 0.03, 0.4, 30, '#FFFFFF'); T.dot(u - 0.03, 0.42, 26, '#FFFFFF'); }
        T.star(0.3, 0.2, 18, '#FFD95A'); T.star(0.7, 0.82, 22, '#FFD95A'); T.text('PRISM', 0.5, 0.5, 110, '#FFFFFF', { stroke: '#A06BFF' }); } },
  },
  { // 3 — BIG YOWZA: yeti. Shaggy white-blue fur, blue face, little horns, fangs, huge paws, orange knit scarf.
    name: 'Big Yowza', blurb: 'Lives above the treeline. Rips the steering bar off every sled he rides. Still wins.', stats: { speed: 5, tricks: 2, air: 4 }, pref: 'sled',
    jacket: '#EEF3FF', pants: '#C4D2F0', gear: ['#4FA8F0', '#FF7A1A', '#1D2E6E'], skin: '#6F86C4', eyeC: '#1D2E6E',
    build: [1.35, 1.05], size: 1.1, fit: 1.2, torso: 'custom', headMode: 'custom', neck: false, neckY: 0.5, head: [1.14, 1.0, 1.04], headY: 0.02,
    armR: 1.45, legR: 1.3, hand: 'claw', mitt: '#EEF3FF', clawC: '#3A3446', foot: 'paw', boot: '#6F86C4', legFlare: false,
    sleeve: (t, x, y, z) => (vnoise3(x * 30, y * 20, z * 30) > 0.6 ? '#DCE5F8' : '#EEF3FF'), pant: (t, up, x, y, z) => (!up && t > 0.9 ? '#C4D2F0' : vnoise3(x * 30, y * 20, z * 30) > 0.6 ? '#DCE5F8' : '#EEF3FF'),
    torsoX(C) {
      const { pb, bw, RINGS, NECK } = C;
      const rings = RINGS.map(([y, rx, rz, zo]) => [y, rx * 1.12, rz * 1.15, zo]);
      putF(pb, ringTube(rings, 16, true, 2), (x, y, z) => (z > 0.1 && Math.abs(x) < 0.12 && y > -0.05 && y < 0.36 ? '#C9D6F2' : _cc('#EEF3FF', '#C4D2F0', vnoise3(x * 14, y * 10, z * 14) * 1.6 - 0.6)), 'vert');
      for (let i = 0; i < 12; i++) { const a = i / 12 * TAU; pb.cone(0.045, 0.11, i % 2 ? '#C4D2F0' : '#EEF3FF', Math.sin(a) * 0.2 * bw, -0.17, Math.cos(a) * 0.17, PI + Math.cos(a) * 0.4, 0, -Math.sin(a) * 0.4, 5); }   // shaggy hem
      for (const sx of [-1, 1]) { pb.sph(0.13, furF('#EEF3FF', '#C4D2F0', 26), sx * 0.22 * bw, 0.43, -0.01, 1, 0.9, 1, 9); pb.cone(0.05, 0.12, '#EEF3FF', sx * 0.3 * bw, 0.5, -0.02, 0, 0, -sx * 0.7, 5); }
      pb.tor(0.13 * bw, 0.045, (x, y, z) => (((x * 30 | 0) % 2) ? '#FF7A1A' : '#E85A0E'), 0, NECK - 0.02, 0.0, PI / 2, 0, 0, TAU, 14);   // knit scarf
      pb.sph(0.06, '#FF7A1A', 0.08, NECK - 0.08, 0.14, 1, 1.1, 0.8, 8);
    },
    shoulder: C => [0.24 * C.bw, 0.42 * C.bh, 0],
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C;
      pb.add(G.sph(14), (x, y, z) => (z > 0.42 && y < 0.42 && y > -0.62 && Math.abs(x) < 0.78 ? '#6F86C4' : vnoise3(x * 6, y * 6, z * 6) > 0.55 ? '#C4D2F0' : '#EEF3FF'), 0, hy, 0, sideX, R, fz);
      pb.add(G.sph(10), furF('#EEF3FF', '#C4D2F0', 6), 0, hy + R * 0.42, fz * 0.72, sideX * 0.85, R * 0.24, R * 0.36);   // brow
      for (const sx of [-1, 1]) {
        pb.add(G.sph(9), furF('#EEF3FF', '#C4D2F0', 6), sx * sideX * 0.85, hy - R * 0.4, R * 0.35, 0.07, 0.08, 0.07);   // cheek fluff
        tubeP(pb, qbez([sx * sideX * 0.72, hy + R * 0.62, -0.02], [sx * 0.22, hy + R * 0.95, -0.01], [sx * 0.21, hy + R * 1.35, 0.06], 4), 0.032, 0.012, '#3A3446', 6); pb.cone(0.012, 0.035, '#3A3446', sx * 0.21, hy + R * 1.42, 0.07, 0.3, 0, 0, 5);
      }
      for (let i = 0; i < 5; i++) pb.cone(0.035, 0.09, i % 2 ? '#C4D2F0' : '#EEF3FF', -0.06 + i * 0.03, top + 0.02, -0.02 - (i % 2) * 0.03, -0.3, 0, (i - 2) * 0.25, 5);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      if (shock) { for (const sx of [-1, 1]) { k.E(cx + sx * 34, cy - 18, 17, 19, '#FBF7F2'); k.E(cx + sx * 34, cy - 16, 6, 6, k.ink); k.O(cx + sx * 34, cy - 18, 17, 19, k.ink, 5); }
        k.E(cx, cy + 46, 28, 30, '#2A1830'); k.P([cx - 22, cy + 22, cx - 14, cy + 22, cx - 18, cy + 40], '#FFFFFF'); k.P([cx + 22, cy + 22, cx + 14, cy + 22, cx + 18, cy + 40], '#FFFFFF'); }
      else { for (const sx of [-1, 1]) k.eye(cx + sx * 34, cy - 16, 15, '#1D2E6E', 0, 0.3);
        k.S([cx - 44, cy + 30, cx, cy + 52, cx + 44, cy + 30], 8); k.P([cx - 30, cy + 34, cx - 20, cy + 38, cx - 26, cy + 18], '#FFFFFF'); k.P([cx + 30, cy + 34, cx + 20, cy + 38, cx + 26, cy + 18], '#FFFFFF'); }
      k.P([cx - 16, cy + 4, cx + 16, cy + 4, cx, cy + 20], '#1D2238');   // nose
    },
    flap: { type: 'scarf', amp: 0.8, build(C) { const { pb } = C, p = [0.05, C.NECK - 0.05, -0.12];
      pb.segBox(p, [0.12, p[1] - 0.12, -0.42], 0.09, 0.025, (x, y, z) => (((y * 8 + 10) | 0) % 2 ? '#FF7A1A' : '#E85A0E')); pb.box(0.1, 0.03, 0.03, '#FFFFFF', 0.12, p[1] - 0.13, -0.45, 0.4, 0, 0); return p; } },
    paint: { top(T) { T.gradL('#DDF2FF', '#9FD2FF', '#4FA8F0'); const r = rng(9); for (let i = 0; i < 18; i++) T.star(r(), r(), 8 + r() * 10, '#FFFFFF');
        for (const [u, v] of [[0.2, 0.32], [0.42, 0.68], [0.64, 0.32]]) { T.dot(u, v, 34, '#1D2E6E'); for (let j = 0; j < 3; j++) T.dot(u + 0.045, v - 0.18 + j * 0.18, 11, '#1D2E6E'); }
        T.text('YOWZA', 0.84, 0.5, 90, '#FF7A1A', { stroke: '#1D2E6E' }); } },
  },
  { // 4 — SERVO-X: robot. Boxy head with an LED screen face and antenna, orange armour over chrome joints, jet pack.
    name: 'Servo-X', blurb: 'Downloaded every ski manual ever written, then deleted them to improvise.', stats: { speed: 5, tricks: 3, air: 3 }, pref: 'ski',
    jacket: '#FF7A1A', pants: '#C9D2E6', gear: ['#FF7A1A', '#2A2C34', '#5FF0FF'], skin: '#C9D2E6',
    build: [1.05, 1.0], fit: 1.0, torso: 'custom', headMode: 'custom', neckC: '#8F96AE', neckR: 0.8, armR: 0.7, legR: 0.78, hand: 'robot', mitt: '#2A2C34', fingerC: '#C9D2E6', foot: 'robot', boot: '#2A2C34', legFlare: false,
    faceGeo: { plane: [0.215, 0.15], dy: 0.0, dz: 0.1275 }, headY: -0.03,
    sleeve: t => (Math.abs(t - 0.5) < 0.05 ? '#2A2C34' : '#C9D2E6'), pant: (t, up) => (t < 0.06 ? '#2A2C34' : '#C9D2E6'),
    torsoX(C) {
      const { pb, bw, bh } = C, O = '#FF7A1A', K = '#2A2C34', S = '#C9D2E6';
      pb.box(0.26 * bw, 0.1, 0.18, K, 0, -0.1, 0); pb.box(0.28 * bw, 0.03, 0.2, O, 0, -0.05, 0);
      pb.cyl(0.1, 0.16, S, 0, 0.05, 0, 0, 0, 0, 12); pb.tor(0.1, 0.014, K, 0, 0.03, 0, PI / 2, 0, 0, TAU, 12); pb.tor(0.1, 0.014, K, 0, 0.09, 0, PI / 2, 0, 0, TAU, 12);
      pb.box(0.38 * bw, 0.3 * bh, 0.25, O, 0, 0.3 * bh, 0); pb.box(0.4 * bw, 0.06, 0.26, K, 0, 0.47 * bh, 0);   // chest + shoulder yoke
      pb.box(0.22, 0.13, 0.02, S, 0, 0.3, 0.13); for (let i = 0; i < 3; i++) pb.box(0.035, 0.025, 0.012, EM(['#5FF0FF', '#B6F23A', '#FF4A5A'][i]), -0.05 + i * 0.05, 0.27, 0.142);
      for (let i = 0; i < 3; i++) pb.box(0.15, 0.008, 0.01, K, 0, 0.33 + i * 0.022, 0.141);
      for (const sx of [-1, 1]) { pb.sph(0.075, S, sx * 0.215 * bw, 0.42, 0, 1, 1, 1, 9);
        pb.cyl(0.05, 0.24, sx > 0 ? O : O, sx * 0.075, 0.3, -0.17, 0, 0, 0, 10); pb.cyl(0.054, 0.03, K, sx * 0.075, 0.42, -0.17, 0, 0, 0, 10); pb.frus(0.05, 0.035, 0.06, K, sx * 0.075, 0.16, -0.17, 10); pb.cyl(0.03, 0.012, EM('#FFA53A'), sx * 0.075, 0.13, -0.17, 0, 0, 0, 8); }
      pb.box(0.2, 0.2, 0.06, K, 0, 0.3, -0.14);
    },
    shoulder: C => [0.215 * C.bw, 0.42, 0],
    headX(C) {
      const { pb, hy } = C, O = '#FF7A1A', K = '#2A2C34', S = '#C9D2E6';
      pb.box(0.28, 0.23, 0.24, O, 0, hy, 0); pb.box(0.24, 0.17, 0.02, K, 0, hy, 0.115);
      pb.box(0.3, 0.035, 0.25, S, 0, hy - 0.125, 0); pb.box(0.05, 0.05, 0.22, O, 0, hy + 0.13, -0.01);
      for (const sx of [-1, 1]) { pb.cyl(0.055, 0.035, S, sx * 0.15, hy, 0, 0, 0, PI / 2, 12); pb.cyl(0.03, 0.04, K, sx * 0.16, hy, 0, 0, 0, PI / 2, 10); }
      pb.seg([0.09, hy + 0.11, -0.04], [0.12, hy + 0.27, -0.06], 0.008, S, 5); pb.sph(0.024, EM('#FF3A4A'), 0.12, hy + 0.285, -0.06, 1, 1, 1, 8);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k, y0 = oy - 30;
      ctx.fillStyle = '#0E1420'; ctx.fillRect(0, y0, 256, 256);
      const c = '#5FF0FF';
      if (shock) { for (const sx of [-1, 1]) k.G(() => { ctx.moveTo(cx + sx * 56 + 26, cy - 30); ctx.arc(cx + sx * 56, cy - 30, 26, 0, TAU); ctx.moveTo(cx + sx * 56 + 12, cy - 30); ctx.arc(cx + sx * 56, cy - 30, 12, 0, TAU, true); }, c);
        k.G(() => { ctx.ellipse(cx, cy + 52, 22, 28, 0, 0, TAU); }, '#FF4A5A'); }
      else { for (const sx of [-1, 1]) k.G(() => { roundRect(ctx, cx + sx * 56 - 26, cy - 50, 52, 40, 14); }, c);
        k.G(() => { for (let i = 0; i < 7; i++) { const h = 8 + 14 * Math.abs(Math.sin(i * 1.7)); ctx.rect(cx - 70 + i * 21, cy + 44 - h, 13, h * 2); } }, c); }
    },
    paint: { top(T) { T.fill('#FF7A1A'); T.stripes('#2A2C34', 30, 70, 0.7); T.rect(0.18, 0.18, 0.82, 0.82, '#2A2C34');
        const r = rng(3); for (let i = 0; i < 10; i++) { const v = 0.24 + r() * 0.52, u = 0.2 + r() * 0.2; T.rect(u, v, u + 0.2, v + 0.012, '#5FF0FF'); T.dot(u + 0.2, v + 0.006, 6, '#5FF0FF'); }
        T.text('SERVO-X', 0.6, 0.5, 92, '#FF7A1A', { italic: false }); } },
  },
  { // 5 — MAJOR DRIFT: astronaut. Big round helmet with a raised gold visor, puffy white suit, control box, life-support pack.
    name: 'Major Drift', blurb: 'Trained for zero-g. Treats every kicker like a launch pad and every landing as optional.', stats: { speed: 3, tricks: 3, air: 5 }, pref: 'board',
    jacket: '#F4F5FA', pants: '#F4F5FA', gear: ['#FF6A1A', '#2F78EA', '#F4F5FA'], skin: '#C88E62', eyeC: '#2A1A10', face: 'grin', browC: '#2A1A10',
    build: [1.08, 1.0], fit: 1.22, collar: 'none', caps: true, mitt: '#FF6A1A', boot: '#E6E8F0', beltC: '#8F96AE', ears: false,
    sleeve: t => (t > 0.86 ? '#2F78EA' : Math.abs(t - 0.3) < 0.04 ? '#FF6A1A' : '#F4F5FA'),
    pant: (t, up) => (!up && t > 0.86 ? '#E6E8F0' : !up && Math.abs(t - 0.1) < 0.06 ? '#FF6A1A' : up && Math.abs(t - 0.5) < 0.03 ? '#2F78EA' : '#F4F5FA'),
    torsoX(C) {
      const { pb, bw, NECK, frontZ } = C;
      pb.tor(0.11, 0.035, '#9AA2B8', 0, NECK - 0.0, 0.0, PI / 2, 0, 0, TAU, 14);   // helmet neck ring
      const fzc = frontZ(0.28) + 0.03; pb.box(0.17, 0.1, 0.05, '#D8DCE6', 0, 0.28, fzc); for (let i = 0; i < 3; i++) pb.box(0.028, 0.022, 0.012, EM(['#FF4A3A', '#3AF27A', '#5FD8FF'][i]), -0.045 + i * 0.045, 0.29, fzc + 0.028);
      for (const sx of [-1, 1]) pb.seg([sx * 0.085, 0.27, fzc], [sx * 0.17 * bw, 0.12, 0.1], 0.014, '#2F78EA', 6);
      pb.box(0.34 * bw, 0.44, 0.17, '#F4F5FA', 0, 0.28, -0.22); pb.box(0.3 * bw, 0.06, 0.18, '#2F78EA', 0, 0.42, -0.22);
      for (const sx of [-1, 1]) pb.cyl(0.045, 0.3, '#FF6A1A', sx * 0.12 * bw, 0.22, -0.32, 0, 0, 0, 10);
      pb.box(0.12, 0.08, 0.01, '#2A2C34', 0, 0.2, -0.31); pb.seg([0.12, 0.48, -0.22], [0.14, 0.66, -0.24], 0.007, '#8F96AE', 4); pb.sph(0.016, EM('#FF4A3A'), 0.14, 0.67, -0.24, 1, 1, 1, 6);
    },
    headX(C) {
      const { pb, R, hy, sideX, fz } = C, RH = R * 1.45, W = '#F4F5FA';
      pb.sph(R * 1.0, '#1A1210', 0, hy + 0.02, -0.03, 0.98, 0.98, 0.95, 10);   // hair under the helmet
      const back = new T.SphereGeometry(1, 18, 11, PI / 2 + 0.86, TAU - 1.72, 0, PI * 0.8); prep(back); pb.add(back, W, 0, hy + 0.01, -0.012, RH, RH, RH);
      const cap = new T.SphereGeometry(1, 8, 4, PI / 2 - 0.88, 1.76, 0, 0.66); prep(cap); pb.add(cap, W, 0, hy + 0.01, -0.012, RH * 1.002, RH, RH * 1.002);
      const vis = new T.SphereGeometry(1, 10, 3, PI / 2 - 0.98, 1.96, 0.16, 0.52); prep(vis); pb.cmode = 'vert';
      pb.add(vis, (x, y, z) => (y > 0.93 ? '#FFF2B0' : _cc('#FFC23A', '#B86A10', (0.97 - y) * 2.5)), 0, hy + 0.01, -0.012, RH * 1.03, RH * 1.03, RH * 1.03); pb.cmode = 'tri';
      for (const sx of [-1, 1]) { pb.cyl(0.03, 0.03, '#2F78EA', sx * RH * 0.98, hy + 0.02, -0.02, 0, 0, PI / 2, 10); pb.cyl(0.02, 0.035, EM('#FFF6D0'), sx * RH * 0.92, hy + 0.08, 0.1, PI / 2 - 0.4, sx * 0.4, 0, 8); }
    },
    paint: { jacket(P) { P.band(0, 1, '#F4F5FA'); P.band(0.55, 0.6, '#FF6A1A'); P.rect(0.3, 0.1, 0.36, 0.55, '#2F78EA'); P.rect(0.64, 0.1, 0.7, 0.55, '#2F78EA');
        P.circle(0.62, 0.72, 16, '#1D2E6E'); P.circle(0.62, 0.72, 11, '#FF6A1A'); P.circle(0.64, 0.74, 5, '#FFFFFF'); P.text('DRIFT', 0, 0.74, 34, '#1D2E6E', { italic: false }); P.band(0.08, 0.12, '#8F96AE'); },
      top(T) { T.fill('#0E1638'); const r = rng(17); for (let i = 0; i < 70; i++) T.dot(r(), r(), 2 + r() * 5, '#FFFFFF');
        T.dot(0.82, 0.5, 70, '#FF6A1A'); T.dot(0.8, 0.45, 56, '#FF8A3A'); T.poly([[0.68, 0.62], [0.96, 0.36], [0.97, 0.4], [0.69, 0.66]], '#FFD95A');
        T.poly([[0.05, 0.7], [0.35, 0.45], [0.37, 0.5], [0.07, 0.76]], '#2F78EA'); T.text('MAJOR DRIFT', 0.42, 0.5, 66, '#FFFFFF', { stroke: '#FF6A1A' }); } },
  },
  { // 6 — KAGE: ninja. Wrapped head with only the eyes showing, long red headband tails, katana on the back, red scarf.
    name: 'Kage', blurb: 'Nobody has ever seen Kage stop. Nobody has seen Kage start, either.', stats: { speed: 4, tricks: 5, air: 2 }, pref: 'ski',
    jacket: '#1E1D2A', jacket2: '#2E2C3E', pants: '#1E1D2A', gear: ['#D0242C', '#1E1D2A', '#F2C230'], skin: '#24222F', skinReal: '#D9A27C', eyeC: '#3A2A1A',
    build: [0.98, 1.03], fit: 1.04, collar: 'high', nose: false, ears: false, mitt: '#1E1D2A', boot: '#1E1D2A', beltC: '#D0242C',
    sleeve: (t, x, y, z) => (t > 0.66 && t < 0.88 ? ((((t * 40) | 0) % 3) ? '#D0242C' : '#8A1A20') : '#1E1D2A'),
    pant: (t, up, x, y, z) => (!up && t > 0.45 && t < 0.92 ? ((((t * 36) | 0) % 2) ? '#4A4858' : '#2E2C3E') : '#1E1D2A'),
    torsoX(C) {
      const { pb, bw } = C;
      pb.tor(0.16 * bw, 0.032, '#D0242C', 0, -0.06, 0, PI / 2, 0, 0, TAU, 14); pb.sph(0.04, '#D0242C', 0.15 * bw, -0.07, 0.07, 1, 1, 0.8, 7);
      pb.segBox([0.15 * bw, -0.08, 0.08], [0.2 * bw, -0.28, 0.1], 0.04, 0.01, '#D0242C');
      // katana across the back: scabbard, gold guard, red-wrapped grip
      const a = [-0.17, -0.02, -0.18], b = [0.15, 0.5, -0.19], c = [0.24, 0.65, -0.19];
      pb.seg(a, b, 0.024, '#141218', 6); pb.cyl(0.04, 0.012, '#F2C230', b[0], b[1], b[2], 0, 0, -0.55, 10);
      pb.seg(b, c, 0.02, (x, y, z) => (((y * 12 + 10) | 0) % 2 ? '#D0242C' : '#141218'), 6); pb.seg(a, [-0.19, -0.05, -0.18], 0.026, '#F2C230', 6);
      for (const sx of [-1, 1]) pb.segBox([sx * 0.16 * bw, 0.48, 0.04], [-sx * 0.04, 0.12, C.frontZ(0.12) + 0.004], 0.03, 0.008, '#8A1A20');   // gi lapels
    },
    headX(C) {
      const { pb, R, hy, sideX, fz } = C;
      pb.add(OPEN(1, 16), '#D0242C', 0, hy + R * 0.48, -0.002, sideX * 1.06, 0.045, fz * 1.06);
      pb.sph(0.035, '#D0242C', 0, hy + R * 0.48, -fz * 1.05, 1.2, 1, 0.8, 7);
      pb.segBox([0.01, hy + R * 0.46, -fz * 1.06], [0.06, hy - 0.06, -fz * 1.6], 0.04, 0.008, '#D0242C'); pb.segBox([-0.01, hy + R * 0.46, -fz * 1.06], [-0.02, hy - 0.12, -fz * 1.45], 0.035, 0.008, '#B01E24');
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      ctx.fillStyle = ch.skinReal; roundRect(ctx, cx - 74, cy - 46, 148, 52, 22); ctx.fill();
      k.lidC = ch.skinReal;
      for (const sx of [-1, 1]) { if (shock) { k.E(cx + sx * 34, cy - 20, 19, 20, '#FBF7F2'); k.E(cx + sx * 34, cy - 18, 6, 6, k.ink); k.O(cx + sx * 34, cy - 20, 19, 20, k.ink, 5); }
        else { k.eye(cx + sx * 34, cy - 18, 17, '#3A2A1A', 2, 0.42); k.S([cx + sx * 60, cy - 46, cx + sx * 14, cy - 34], 11, '#141218'); } }
      k.S([cx - 74, cy + 8, cx + 74, cy + 8], 5, '#141218');
    },
    flap: { type: 'scarf', build(C) { const { pb } = C, p = [0, C.NECK - 0.02, -0.09];
      pb.segBox(p, [-0.04, p[1] - 0.06, -0.5], 0.08, 0.012, '#D0242C'); pb.segBox([0.03, p[1], -0.09], [0.08, p[1] - 0.16, -0.42], 0.06, 0.012, '#B01E24'); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#1E1D2A'); P.band(0, 0.1, '#141218'); P.circle(0, 0.6, 34, '#D0242C'); P.circle(0, 0.6, 25, '#1E1D2A'); P.star(0, 0.6, 16, '#D0242C'); P.text('KAGE', 0, 0.32, 30, '#D0242C', { italic: false }); },
      top(T) { T.fill('#141218'); T.dot(0.5, 0.5, 92, '#D0242C'); T.dot(0.52, 0.48, 76, '#141218'); for (const u of [0.18, 0.82]) T.star(u, 0.5, 40, '#D0242C');
        T.stripes('#2A2838', 8, 60, 0.3); T.text('KAGE', 0.5, 0.5, 100, '#FFFFFF', { italic: false }); } },
  },
  { // 7 — WADDELL: rockhopper penguin. Egg body, flippers, orange beak, spiky yellow crest, red eyes, blue scarf, webbed feet.
    name: 'Waddell', blurb: 'Has been belly-sliding since the egg. The sled is just for show.', stats: { speed: 4, tricks: 3, air: 4 }, pref: 'sled',
    jacket: '#1E2230', pants: '#1E2230', gear: ['#2F78EA', '#FF9A1E', '#F6F7FB'], skin: '#1E2230',
    build: [1.2, 0.95], size: 0.9, fit: 1.0, torso: 'custom', headMode: 'custom', neck: false, neckY: 0.48, head: [1.0, 0.95, 1.0], headY: 0.0,
    armR: 0.72, legR: 1.1, hand: 'flipper', mitt: '#1E2230', flipC2: '#F6F7FB', foot: 'webbed', boot: '#FF9A1E', legFlare: false,
    sleeve: () => '#1E2230', pant: (t, up) => (!up && t > 0.6 ? '#FF9A1E' : '#1E2230'),
    torsoX(C) {
      const { pb, bw, bh, NECK } = C;
      const rings = [[-0.22, 0.12, 0.11], [-0.16, 0.19, 0.17], [-0.05, 0.225, 0.2], [0.1, 0.23, 0.205], [0.25, 0.215, 0.19], [0.38, 0.18, 0.16], [0.46, 0.14, 0.125], [0.5, 0.09, 0.08]].map(([y, rx, rz]) => [y * bh, rx * bw, rz * (0.5 + 0.5 * bw), 0]);
      putF(pb, ringTube(rings, 18, true, 2), (x, y, z) => (Math.abs(angA(x, z)) < 0.78 && y < 0.43 ? '#F6F7FB' : '#1E2230'));
      pb.tor(0.11 * bw, 0.035, (x, y, z) => (((x * 30 + 10) | 0) % 2 ? '#2F78EA' : '#1D4EB8'), 0, NECK - 0.02, 0, PI / 2, 0, 0, TAU, 14);
    },
    shoulder: C => [0.2 * C.bw, 0.36 * C.bh, 0],
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C;
      pb.add(G.sph(14), '#1E2230', 0, hy, 0, sideX, R * 0.95, fz);
      pb.add(G.cone(8), '#FF9A1E', 0, hy - R * 0.22, fz + 0.06, 0.042, 0.14, 0.034, PI / 2 + 0.15, 0, 0);
      pb.add(G.cone(8), '#E0761A', 0, hy - R * 0.4, fz + 0.03, 0.03, 0.09, 0.022, PI / 2 + 0.3, 0, 0);
      for (const sx of [-1, 1]) for (let i = 0; i < 3; i++) pb.cone(0.018, 0.13 - i * 0.02, '#FFD12A', sx * (R * 0.42 + i * 0.03), hy + R * 0.42 + i * 0.012, R * 0.65 - i * 0.07, -1.0 - i * 0.2, 0, -sx * (0.9 + i * 0.25), 4);
      pb.cone(0.03, 0.1, '#1E2230', 0, top + 0.03, -0.01, -0.3, 0, 0, 5);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      for (const sx of [-1, 1]) { k.E(cx + sx * 40, cy - 18, 30, 30, '#F6F7FB');
        if (shock) { k.E(cx + sx * 40, cy - 18, 22, 24, '#FBF7F2'); k.E(cx + sx * 40, cy - 16, 6, 6, k.ink); k.O(cx + sx * 40, cy - 18, 22, 24, k.ink, 5); }
        else { k.eye(cx + sx * 40, cy - 18, 18, '#E0262A', sx * 2, 0.25); k.S([cx + sx * 64, cy - 52, cx + sx * 18, cy - 38], 10, '#FFD12A'); } }
    },
    flap: { type: 'scarf', build(C) { const { pb } = C, p = [-0.04, C.NECK - 0.04, -0.1];
      pb.segBox(p, [-0.1, p[1] - 0.1, -0.38], 0.08, 0.016, (x, y, z) => (((y * 10 + 10) | 0) % 2 ? '#2F78EA' : '#1D4EB8')); pb.box(0.09, 0.02, 0.03, '#F6F7FB', -0.1, p[1] - 0.11, -0.4, 0.3, 0, 0); return p; } },
    paint: { top(T) { T.gradL('#F6F7FB', '#BFE6FF', '#6FC2FF'); for (let i = 0; i < 5; i++) T.poly(Array.from({ length: 12 }, (_, j) => [j / 11, 0.82 + 0.04 * Math.sin(j * 1.7 + i) - i * 0.0]).concat([[1, 1], [0, 1]]), _cc('#2F78EA', '#6FC2FF', i / 5).getStyle());
        for (const u of [0.15, 0.85]) { T.poly([[u - 0.06, 0.5], [u + 0.03, 0.4], [u + 0.08, 0.5], [u + 0.03, 0.6]], '#1E2230'); T.poly([[u - 0.06, 0.5], [u - 0.1, 0.42], [u - 0.1, 0.58]], '#1E2230'); }
        T.text('WADDELL', 0.5, 0.42, 92, '#1E2230', { stroke: '#FFD12A' }); } },
  },
  { // 8 — CHOMP: a T-rex in an orange hoodie (hood up, with fabric spikes). Big snout, teeth, long spiky tail, tiny claws.
    name: 'Chomp', blurb: 'Tiny arms, huge spins. Please do not ask him to hold your board.', stats: { speed: 4, tricks: 4, air: 3 }, pref: 'board',
    jacket: '#FF8A1E', jacket2: '#E86A0E', pants: '#8C8EA0', gear: ['#4FBF4A', '#FF8A1E', '#18161F'], skin: '#4FBF4A', eyeC: '#E8B020',
    build: [1.08, 1.0], fit: 1.16, head: [1.0, 0.92, 1.05], headMode: 'custom', neckC: '#4FBF4A', neckR: 1.3, collar: 'none', mitt: '#4FBF4A', clawC: '#F6F7FB', hand: 'claw', foot: 'dino', boot: '#F6F7FB', zip: '#E86A0E',
    sleeve: t => (t > 0.82 ? '#E86A0E' : '#FF8A1E'), pant: (t, up, x, y, z) => (!up && t > 0.86 ? '#6E7080' : Math.abs(Math.abs(angA(x, z)) - PI / 2) < 0.16 ? '#FF8A1E' : '#8C8EA0'),
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, g = '#4FBF4A', g2 = '#2E8A3A';
      pb.add(G.sph(14), g, 0, hy, 0, sideX, R * 0.92, fz);
      pb.add(G.sph(12), g, 0, hy - R * 0.28, R * 0.95, R * 0.8, R * 0.56, R * 1.0);   // snout
      pb.add(G.sph(10), '#C8E070', 0, hy - R * 0.68, R * 0.85, R * 0.7, R * 0.28, R * 0.9);   // lower jaw
      for (let i = 0; i <= 8; i++) { const a = -1.15 + i / 8 * 2.3; pb.cone(0.011, 0.032, '#FFFFFF', Math.sin(a) * R * 0.74, hy - R * 0.62, R * 0.95 + Math.cos(a) * R * 0.86, PI, 0, 0, 4); }
      for (const sx of [-1, 1]) { pb.sph(0.012, '#1A3A1A', sx * R * 0.22, hy - R * 0.05, R * 1.86, 1, 0.6, 1, 6); pb.sph(R * 0.26, g2, sx * R * 0.46, hy + R * 0.5, R * 0.55, 1.1, 0.55, 0.8, 7); }
      // orange hood up, fabric spikes along the ridge, drawstrings
      const hg = new T.SphereGeometry(1, 14, 9, PI / 2 + 0.95, TAU - 1.9, 0, PI * 0.8); prep(hg);
      pb.add(hg, '#FF8A1E', 0, hy + 0.01, -0.035, sideX * 1.3, R * 0.92 * 1.32, fz * 1.25);
      pb.add(G.tor(0.12, TAU, 18, 6), '#E86A0E', 0, hy + 0.0, fz * 0.78, sideX * 0.98, R * 1.12, 0.05, 0, 0, 0);
      for (let i = 0; i < 5; i++) { const a = 0.35 - i * 0.42; pb.cone(0.035 - i * 0.003, 0.085, '#FFD12A', 0, hy + 0.01 + Math.cos(a) * R * 1.24, -0.035 + Math.sin(a) * R * 1.22, a, 0, 0, 4); }
      for (const sx of [-1, 1]) pb.seg([sx * 0.06, hy - R * 0.85, fz * 0.7], [sx * 0.07, hy - R * 1.55, fz * 0.85], 0.007, '#FFFFFF', 4);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      for (const sx of [-1, 1]) { if (shock) { k.E(cx + sx * 46, cy - 22, 20, 22, '#FBF7F2'); k.E(cx + sx * 46, cy - 20, 5, 5, k.ink); k.O(cx + sx * 46, cy - 22, 20, 22, k.ink, 5); }
        else { k.eye(cx + sx * 46, cy - 22, 17, '#F2C230', sx * 2, 0.2, true); k.S([cx + sx * 70, cy - 52, cx + sx * 26, cy - 44], 10, '#1E6A2A'); } }
    },
    flap: { type: 'tail', build(C) { const { pb } = C, p = [0, -0.06, -0.15];
      const pts = qbez(p, [0, -0.2, -0.52], [0.02, -0.12, -0.86], 6);
      tubeP(pb, pts, 0.1, 0.03, k => (k > 0.5 ? '#43A83F' : '#4FBF4A'), 9); pb.cone(0.03, 0.1, '#43A83F', 0.02, -0.11, -0.95, -PI / 2 - 0.2, 0, 0, 7);
      pts.forEach((q, i) => { if (i && i < 6) pb.cone(0.03 - i * 0.003, 0.08 - i * 0.008, '#FFD12A', q[0], q[1] + 0.09 - i * 0.012, q[2], -0.3, 0, 0, 4); }); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#FF8A1E'); P.band(0, 0.1, '#8C8EA0'); P.band(0.1, 0.15, '#E86A0E'); P.rect(0.38, 0.17, 0.62, 0.38, '#E86A0E');
        P.text('RAWR', 0.5, 0.62, 30, '#18161F', { italic: false }); for (let i = 0; i < 6; i++) P.circle(0.08 + i * 0.03, 0.2, 9, '#FFFFFF'); P.circle(0, 0.55, 30, '#4FBF4A'); for (const d of [-0.05, 0, 0.05]) P.circle(d, 0.72, 9, '#4FBF4A'); },
      top(T) { T.fill('#4FBF4A'); for (let i = 0; i < 30; i++) for (let j = 0; j < 4; j++) T.dot((i + (j % 2) * 0.5) / 30, (j + 0.5) / 4, 10, '#43A83F');
        for (let i = 0; i < 8; i++) T.dot(0.9 + 0.08 * Math.cos(i / 8 * TAU), 0.5 + 0.6 * Math.sin(i / 8 * TAU), 16, '#FFFFFF');
        T.text('CHOMP', 0.45, 0.5, 112, '#FF8A1E', { stroke: '#18161F' }); } },
  },
  /* ===================================== rivals ===================================== */
  { // 9 — OLD ZEPHYR: wizard. Tall bent star-spangled hat (stars glow at night), beard to the belt, robe skirt, purple cape.
    name: 'Old Zephyr', blurb: 'Seven hundred winters on this mountain. Waxes his skis with a spell nobody else knows.', stats: { speed: 3, tricks: 4, air: 4 }, pref: 'ski',
    jacket: '#2A3A9E', jacket2: '#F6C23A', pants: '#22306E', gear: ['#2A3A9E', '#F6C23A', '#6A3CB8'], skin: '#F0D2BE', eyeC: '#3A6A9A', face: 'smile', browC: '#F3F3F7',
    build: [1.0, 1.0], fit: 1.14, collar: 'high', armR: 1.15, mitt: '#7A4A2A', boot: '#5A3420', beltC: '#F6C23A',
    sleeve: t => (t > 0.8 && t < 0.88 ? '#F6C23A' : t > 0.88 ? '#22306E' : '#2A3A9E'), pant: (t, up) => (!up && t > 0.6 ? '#5A3420' : '#22306E'),
    torsoX(C) {
      const { pb, bw } = C;
      pb.add(G.frus(0.72, 16), (x, y, z) => (y < -0.36 ? '#F6C23A' : vnoise3(x * 9, y * 9, z * 9) > 0.78 ? '#F6C23A' : '#2A3A9E'), 0, -0.25, 0, 0.26 * bw, 0.24, 0.21);   // robe skirt
      pb.tor(0.15 * bw, 0.018, '#F6C23A', 0, -0.1, 0, PI / 2, 0, 0, TAU, 14); pb.seg([0.1 * bw, -0.11, 0.1], [0.12 * bw, -0.3, 0.13], 0.012, '#F6C23A', 5);
    },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, W = '#F3F3F7', B = '#2A3A9E';
      pb.add(G.sph(12), furF(W, '#D8D8E4', 18), 0, hy - R * 0.72, R * 0.32, sideX * 0.98, R * 0.8, fz * 0.75);
      pb.add(G.cone(10), furF(W, '#D8D8E4', 10), 0, hy - R * 1.65 - 0.06, R * 0.5, 0.1, 0.36, 0.07, PI - 0.25, 0, 0);
      pb.sph(0.055, W, 0, hy - 0.03, fz * 0.92, 1.8, 0.45, 0.6, 8);
      for (const sx of [-1, 1]) { pb.sph(0.03, W, sx * R * 0.42, hy + R * 0.5, fz * 0.86, 1.7, 0.55, 0.7, 6); pb.sph(0.045, W, sx * sideX * 0.95, hy - 0.02, -0.02, 0.8, 1.2, 1, 7); }
      const hb = hy + R * 0.62;
      pb.add(G.cyl(20), B, 0, hb, -0.01, 0.3, 0.022, 0.3);
      pb.add(OPEN(0.9, 16), '#F6C23A', 0, hb + 0.04, -0.015, 0.165, 0.05, 0.165);
      pb.add(G.frus(0.42, 14), B, 0, hb + 0.16, -0.025, 0.16, 0.3, 0.16);
      pb.add(G.cone(10), B, 0, hb + 0.36, -0.07, 0.07, 0.2, 0.07, -0.6, 0, 0);
      const r = rng(77); for (let i = 0; i < 9; i++) { const yy = 0.04 + r() * 0.26, a = r() * TAU, rr = 0.16 - yy * 0.31; pb.add(G.ico(), EM('#FFD95A'), Math.sin(a) * rr, hb + 0.02 + yy, -0.025 + Math.cos(a) * rr, 0.017, 0.017, 0.017, r(), r(), 0); }
      pb.tor(0.04, 0.01, EM('#FFF3B0'), 0, hb + 0.2, 0.08, 0, 0, 0.6, PI * 1.2, 10);
    },
    flap: { type: 'cape', build(C) { const { pb, bw } = C, p = [0, 0.48, -0.12];
      pb.add(capeGeo('wiz', 0.34, 0.56, 0.74), (x, y, z) => (Math.hypot(x, y + 0.34) < 0.085 && Math.hypot(x - 0.03, y + 0.33) > 0.07 ? '#F6C23A' : y < -0.7 ? '#F6C23A' : '#6A3CB8'), p[0], p[1], p[2] - 0.02, bw, 1, 1, 0, 0, 0);
      pb.tor(0.11 * bw, 0.025, '#6A3CB8', 0, p[1], -0.04, PI / 2, 0, 0, PI, 10); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#2A3A9E'); const r = rng(21); for (let i = 0; i < 30; i++) P.star(r(), 0.12 + r() * 0.8, 5 + r() * 6, '#F6C23A'); P.rect(0.48, 0.0, 0.52, 1, '#F6C23A'); for (const u of [0.3, 0.8]) P.circle(u, 0.6, 10, '#F6C23A'); },
      top(T) { T.gradL('#0E1638', '#2A3A9E', '#6A3CB8'); const r = rng(5); for (let i = 0; i < 26; i++) T.star(r(), r(), 6 + r() * 12, '#F6C23A');
        T.dot(0.15, 0.5, 70, '#FFE9A0'); T.dot(0.18, 0.45, 62, '#1A2460'); T.text('ZEPHYR', 0.55, 0.5, 100, '#F6C23A', { stroke: '#0E1638' }); } },
  },
  { // 10 — ZIB: alien. Huge green head with giant black eyes and glowing antennae, thin limbs, silver jumpsuit.
    name: 'Zib', blurb: 'Came to collect scientific samples. Stayed for the half-pipe.', stats: { speed: 4, tricks: 5, air: 4 }, pref: 'board',
    jacket: '#C9D2E6', jacket2: '#7A3CE0', pants: '#C9D2E6', gear: ['#7A3CE0', '#7EE04A', '#18161F'], skin: '#7EE04A',
    build: [0.9, 1.0], size: 0.92, fit: 0.96, collar: 'high', head: [1.25, 1.3, 1.15], headY: 0.02, headMode: 'custom', neckR: 0.7, armR: 0.78, legR: 0.85, hand: 'alien', mitt: '#7EE04A', boot: '#7A3CE0', beltC: '#7A3CE0',
    sleeve: t => (t > 0.86 ? '#7A3CE0' : '#C9D2E6'), pant: (t, up, x, y, z) => (!up && t > 0.86 ? '#7A3CE0' : Math.abs(Math.abs(angA(x, z)) - PI / 2) < 0.18 ? '#7A3CE0' : '#C9D2E6'),
    torsoX(C) { const { pb, frontZ } = C; pb.cyl(0.045, 0.015, EM('#7EE04A'), 0.08, 0.36, frontZ(0.36) + 0.01, PI / 2, 0, 0, 12); pb.tor(0.05, 0.01, '#7A3CE0', 0.08, 0.36, frontZ(0.36) + 0.012, 0, 0, 0, TAU, 12); },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, g = '#7EE04A';
      pb.add(G.sph(16), g, 0, hy, 0, sideX, R * 1.3, fz);
      pb.sph(R * 0.6, g, 0, hy - R * 0.95, R * 0.35, 1, 1, 1, 10);
      for (const sx of [-1, 1]) { pb.seg([sx * 0.06, top - 0.03, 0], [sx * 0.14, top + 0.14, 0.03], 0.01, '#4FB02A', 5); pb.sph(0.028, EM('#FF5FD0'), sx * 0.145, top + 0.155, 0.032, 1, 1, 1, 8); }
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      for (const sx of [-1, 1]) { const r = shock ? 1.12 : 1; k.E(cx + sx * 44, cy - 4, 32 * r, (shock ? 24 : 19) * r, '#120E1E', sx * 0.45); k.E(cx + sx * 40, cy - 12, 10, 6, 'rgba(180,120,255,0.8)', sx * 0.45); k.E(cx + sx * 34, cy - 14, 5, 4, '#FFFFFF'); }
      if (shock) k.E(cx, cy + 58, 9, 12, '#120E1E'); else k.S([cx - 10, cy + 56, cx, cy + 60, cx + 10, cy + 56], 5, '#2A5A1A');
    },
    paint: { jacket(P) { P.band(0, 1, '#C9D2E6'); P.chev(0.5, 0.98, 0.2, 0.35, 0.1, '#7A3CE0'); P.chev(0, 0.98, 0.2, 0.35, 0.1, '#7A3CE0'); P.band(0, 0.12, '#7A3CE0'); P.text('ZIB', 0, 0.5, 40, '#7A3CE0', { italic: false }); },
      top(T) { T.gradL('#7A3CE0', '#2A1450', '#120E1E'); const r = rng(8); for (let i = 0; i < 40; i++) T.dot(r(), r(), 2 + r() * 4, '#FFFFFF');
        T.poly([[0.72, 0.5], [0.62, 0.98], [0.9, 0.98]], 'rgba(126,224,74,0.5)'); T.dot(0.76, 0.42, 60, '#C9D2E6'); T.dot(0.76, 0.32, 30, '#7EE04A'); T.rect(0.66, 0.44, 0.86, 0.48, '#18161F');
        T.text('ZIB', 0.32, 0.5, 130, '#7EE04A', { stroke: '#120E1E' }); } },
  },
  { // 11 — CAP'N BESS BARNACLE: pirate. Tricorn hat, eyepatch, wild red curls, long red coat with gold trim and tails, parrot.
    name: "Cap'n Bess", blurb: 'Steers her sled like a galleon and boards every rival on the way down.', stats: { speed: 4, tricks: 3, air: 3 }, pref: 'sled',
    jacket: '#B01E2A', jacket2: '#F2C230', pants: '#18161F', gear: ['#B01E2A', '#F2C230', '#18161F'], skin: '#E2B48E', eyeC: '#2A5A3A', face: 'smirk', browC: '#8A2A1A', hairC: '#B8402A',
    build: [1.0, 1.0], fit: 1.1, collar: 'none', mitt: '#5A3A22', boot: '#5A3A22', beltC: '#18161F',
    sleeve: t => (t > 0.76 && t < 0.9 ? '#F2C230' : t > 0.9 ? '#F6F7FB' : '#B01E2A'),
    pant: (t, up) => (!up && t > 0.3 ? (t < 0.38 ? '#7A5232' : '#5A3A22') : '#18161F'),
    torsoX(C) {
      const { pb, bw, NECK, frontZ } = C;
      pb.sph(0.06, '#F6F7FB', 0, NECK - 0.08, frontZ(NECK - 0.08) + 0.02, 1.2, 1.1, 0.7, 8); pb.sph(0.04, '#F6F7FB', 0, NECK - 0.15, frontZ(NECK - 0.15) + 0.03, 1, 1.2, 0.7, 7);
      pb.tor(0.16 * bw, 0.03, '#18161F', 0, -0.06, 0, PI / 2, 0, 0, TAU, 14); pb.box(0.08, 0.07, 0.03, '#F2C230', 0, -0.06, frontZ(-0.06) + 0.035);
      // parrot on her left shoulder
      const px = 0.2 * bw, py = 0.52;
      pb.sph(0.05, '#2EB84A', px, py + 0.05, -0.02, 1, 1.35, 1, 9); pb.sph(0.04, '#2EB84A', px, py + 0.14, 0.01, 1, 1, 1, 8);
      pb.cone(0.016, 0.05, '#FFB13A', px, py + 0.13, 0.06, PI / 2 + 0.5, 0, 0, 6); pb.sph(0.009, '#18161F', px + 0.03, py + 0.15, 0.03, 1, 1, 1, 5); pb.sph(0.009, '#18161F', px - 0.03, py + 0.15, 0.03, 1, 1, 1, 5);
      pb.sph(0.035, '#E0262A', px + 0.04, py + 0.05, -0.03, 0.5, 1.3, 1.1, 7); pb.sph(0.035, '#2F78EA', px - 0.04, py + 0.05, -0.03, 0.5, 1.3, 1.1, 7);
      pb.segBox([px, py, -0.05], [px, py - 0.12, -0.13], 0.04, 0.01, '#E0262A'); pb.cone(0.02, 0.04, '#FFD12A', px, py + 0.2, 0.0, -0.3, 0, 0, 5);
    },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, hc = C.ch.hairC;
      for (let i = 0; i < 9; i++) { const a = PI * 0.55 + i / 8 * PI * 0.9, sa = Math.sin(a), ca = Math.cos(a); pb.sph(0.055, i % 2 ? hc : bright(hc, 1.15), sa * sideX * 0.95, hy - 0.05 - (i % 3) * 0.04, ca * fz * 0.9 - 0.02, 1, 1.3, 1, 7); }
      for (const sx of [-1, 1]) pb.sph(0.05, hc, sx * sideX * 0.95, hy - 0.16, -0.02, 1, 1.4, 1, 7);
      const hb = hy + R * 0.5;
      pb.add(G.hemi(14), '#18161F', 0, hb, -0.005, sideX * 1.12, R * 0.78, fz * 1.12);
      pb.add(G.cyl(3), '#F2C230', 0, hb + 0.005, 0.0, 0.31, 0.012, 0.31); pb.add(G.cyl(3), '#18161F', 0, hb + 0.016, 0.0, 0.29, 0.02, 0.29);
      for (let i = 0; i < 3; i++) { const a0 = i / 3 * TAU, a1 = (i + 1) / 3 * TAU, x0 = Math.sin(a0) * 0.27, z0 = Math.cos(a0) * 0.27, x1 = Math.sin(a1) * 0.27, z1 = Math.cos(a1) * 0.27;
        const mx = (x0 + x1) / 2, mz = (z0 + z1) / 2, L = Math.hypot(x1 - x0, z1 - z0), ry = Math.atan2(-(z1 - z0), x1 - x0), q = new T.Quaternion().setFromEuler(new T.Euler(0.38, ry, 0, 'YXZ'));
        const up = new T.Vector3(0, 1, 0).applyQuaternion(q);
        pb.put(G.box(), '#18161F', new T.Vector3(mx * 0.92, hb + 0.07, mz * 0.92), q, new T.Vector3(L * 0.86, 0.13, 0.022));
        pb.put(G.box(), '#F2C230', new T.Vector3(mx * 0.92 + up.x * 0.067, hb + 0.07 + up.y * 0.067, mz * 0.92 + up.z * 0.067), q, new T.Vector3(L * 0.86, 0.016, 0.03)); }
      pb.sph(0.03, '#F6F7FB', 0, hb + 0.08, fz * 0.98, 1, 1, 0.4, 7); pb.sph(0.02, '#F6F7FB', 0, hb + 0.05, fz * 0.99, 1.6, 0.5, 0.4, 5);
    },
    faceOver(ctx, ch, oy, shock) { const k = FK(ctx, oy), { cx, cy } = k; k.E(cx + 36, cy - 20, 26, 22, '#141218'); k.S([cx - 70, cy - 70, cx + 36, cy - 20, cx + 90, cy - 4], 6, '#141218'); },
    flap: { type: 'coat', build(C) { const { pb, bw } = C, p = [0, -0.1, -0.13];
      pb.add(capeGeo('coat', 0.36, 0.44, 0.46), (x, y, z) => (y < -0.42 || Math.abs(x) > 0.19 + y * -0.1 ? '#F2C230' : '#B01E2A'), p[0], p[1], p[2], bw, 1, 1.2, 0, 0, 0); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#B01E2A'); P.poly([[0.42, 1], [0.58, 1], [0.5, 0.72]], '#F6F7FB'); P.rect(0.42, 0.06, 0.445, 0.98, '#F2C230'); P.rect(0.555, 0.06, 0.58, 0.98, '#F2C230');
        for (let i = 0; i < 4; i++) for (const u of [0.4, 0.6]) P.circle(u, 0.25 + i * 0.13, 5, '#F2C230'); P.band(0.06, 0.1, '#F2C230'); P.circle(0, 0.62, 26, '#F2C230'); P.circle(0, 0.62, 19, '#B01E2A'); },
      top(T) { T.fill('#5A3A22'); for (let j = 0; j < 5; j++) T.rect(0, j / 5, 1, j / 5 + 0.02, '#3A2414'); const r = rng(4); for (let i = 0; i < 12; i++) { const u = r(), v = (r() * 5 | 0) / 5; T.rect(u, v, u + 0.006, v + 0.2, '#3A2414'); }
        T.dot(0.2, 0.5, 66, '#F6F7FB'); T.dot(0.18, 0.42, 14, '#18161F'); T.dot(0.18, 0.58, 14, '#18161F'); T.poly([[0.07, 0.12], [0.33, 0.88], [0.34, 0.84], [0.08, 0.08]], '#F2C230'); T.poly([[0.07, 0.88], [0.33, 0.12], [0.34, 0.16], [0.08, 0.92]], '#F2C230');
        T.text('BARNACLE', 0.64, 0.5, 80, '#F2C230', { stroke: '#18161F' }); } },
  },
  { // 12 — RONIN REI: samurai. Kabuto with gold crescent crest and flared neck guard, lacquered plates, big shoulder guards, banner.
    name: 'Ronin Rei', blurb: 'Carves the mountain like a blade. Bows to the hill before every run, then shows it no mercy.', stats: { speed: 4, tricks: 4, air: 3 }, pref: 'ski',
    jacket: '#B0182A', jacket2: '#18161F', pants: '#18161F', gear: ['#B0182A', '#E8B020', '#18161F'], skin: '#F0CDB0', eyeC: '#2A1E2E', face: 'fierce', browC: '#18161F', mask: 'menpo',
    build: [1.08, 1.0], fit: 1.06, collar: 'none', hand: 'gauntlet', mitt: '#18161F', trimC: '#E8B020', boot: '#18161F', legR: 1.12, beltC: '#E8B020', caps: false,
    sleeve: t => (t < 0.32 ? '#B0182A' : t > 0.66 && t < 0.88 ? '#B0182A' : '#18161F'),
    pant: (t, up) => (!up && t > 0.3 && t < 0.86 ? '#B0182A' : '#18161F'),
    torsoX(C) {
      const { pb, bw } = C;
      for (const sx of [-1, 1]) { pb.box(0.05, 0.22, 0.2, (x, y) => (y < -0.38 ? '#E8B020' : ((y * 5 + 10) | 0) % 2 ? '#B0182A' : '#8A1220'), sx * 0.29 * bw, 0.36, 0, 0, 0, sx * 0.4); }
      const r0 = 0.18 * bw;
      pb.box(0.2, 0.17, 0.025, '#B0182A', 0, -0.22, r0 * 0.95, -0.22, 0, 0); pb.box(0.2, 0.17, 0.025, '#B0182A', 0, -0.22, -r0 * 0.95, 0.22, 0, 0);
      pb.box(0.025, 0.17, 0.18, '#8A1220', r0, -0.22, 0, 0, 0, 0.22); pb.box(0.025, 0.17, 0.18, '#8A1220', -r0, -0.22, 0, 0, 0, -0.22);
      for (const z of [1, -1]) pb.box(0.2, 0.015, 0.03, '#E8B020', 0, -0.3, z * r0 * 1.02, z * -0.22, 0, 0);
    },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, Rd = '#B0182A', Gd = '#E8B020';
      pb.add(G.hemi(16), (x, y, z) => ((((angA(x, z) / TAU) * 16 + 100) | 0) % 2 ? Rd : '#8A1220'), 0, hy + 0.02, -0.005, sideX * 1.16, R * 1.06 * 1.12, fz * 1.16);
      pb.add(OPEN(1, 16), Gd, 0, hy + 0.025, -0.005, sideX * 1.18, 0.022, fz * 1.18);
      for (let i = 0; i < 2; i++) { const g = new T.CylinderGeometry(0.2 + i * 0.03, 0.25 + i * 0.035, 0.07, 16, 1, true, 1.1, TAU - 2.2); prep(g); pb.add(g, i ? '#8A1220' : Rd, 0, hy - 0.025 - i * 0.055, -0.01, 1, 1, 1); }
      for (const sx of [-1, 1]) { pb.box(0.025, 0.08, 0.07, Rd, sx * sideX * 1.22, hy + 0.0, fz * 0.62, 0, sx * 0.6, 0); tubeP(pb, qbez([0, hy + R * 0.62, fz * 1.12], [sx * 0.09, hy + R * 0.85, fz * 1.2], [sx * 0.21, hy + R * 1.75, fz * 1.0], 5), 0.017, 0.008, Gd, 6); }
      pb.sph(0.035, Gd, 0, hy + R * 0.6, fz * 1.14, 1, 1, 0.5, 8);
      pb.add(G.sph(12), (x, y, z) => (y > 0.6 ? '#18161F' : '#8A1220'), 0, hy - R * 0.66, R * 0.24, sideX * 1.06, R * 0.52, fz * 0.97);   // menpo half-mask
      pb.box(0.09, 0.012, 0.02, '#F3EAD8', 0, hy - R * 0.74, fz * 1.13); for (const sx of [-1, 1]) pb.seg([sx * 0.02, hy - R * 0.48, fz * 1.12], [sx * 0.08, hy - R * 0.62, fz * 1.0], 0.009, '#18161F', 4);
    },
    flap: { type: 'flag', build(C) { const { pb } = C, p = [0, 0.5, -0.17];
      pb.seg([0, 0.15, -0.17], [0, 1.02, -0.17], 0.011, '#18161F', 5); pb.sph(0.02, '#E8B020', 0, 1.03, -0.17, 1, 1, 1, 6);
      pb.cmode = 'quad'; pb.add(flagGeo(), (x, y) => { const r = Math.hypot(x, y + 0.02); return r < 0.15 ? '#B0182A' : Math.abs(r - 0.3) < 0.05 ? '#18161F' : '#E8B020'; }, 0.12, 0.78, -0.17, 0.22, 0.42, 0.008); pb.cmode = 'tri';
      pb.seg([0, 0.99, -0.17], [0.24, 0.99, -0.17], 0.008, '#18161F', 4); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#B0182A'); for (let j = 0; j < 9; j++) P.band(0.12 + j * 0.095, 0.13 + j * 0.095, '#18161F'); for (let i = 0; i < 24; i++) for (let j = 0; j < 9; j++) P.circle(i / 24, 0.16 + j * 0.095, 2.5, '#F3EAD8');
        P.band(0, 0.12, '#18161F'); P.band(0.92, 1, '#18161F'); },
      top(T) { T.fill('#B0182A'); for (let i = 0; i < 6; i++) T.poly(Array.from({ length: 14 }, (_, j) => [j / 13, 0.7 + 0.08 * Math.sin(j * 1.3 + i * 0.6) + i * 0.05]).concat([[1, 1], [0, 1]]), i % 2 ? '#8A1220' : '#18161F');
        T.dot(0.2, 0.38, 46, '#E8B020'); T.dot(0.2, 0.38, 30, '#B0182A'); T.text('RONIN', 0.6, 0.34, 100, '#E8B020', { stroke: '#18161F', italic: false }); } },
  },
  { // 13 — MUMBLES: mummy. Wrapped from head to toe, one glowing eye, gold-and-turquoise collar, trailing loose bandage.
    name: 'Mumbles', blurb: 'Three thousand years in a tomb and zero patience for slow chairlifts.', stats: { speed: 4, tricks: 2, air: 4 }, pref: 'sled',
    jacket: '#E8DCC0', pants: '#E8DCC0', gear: ['#18B8B0', '#F2C230', '#5A4A3A'], skin: '#E8DCC0', headMode: 'custom',
    build: [0.95, 1.02], fit: 1.0, collar: 'none', mitt: '#E8DCC0', boot: '#CDBE98', beltC: '#F2C230', neckC: '#CDBE98', caps: false,
    sleeve: (t, x, y, z) => ((((t * 16 + angA(x, z) * 0.35) % 1) + 1) % 1 < 0.22 ? '#BBA97E' : '#EADFC4'),
    pant: (t, up, x, y, z) => ((((t * 16 - angA(x, z) * 0.35) % 1) + 1) % 1 < 0.22 ? '#BBA97E' : '#EADFC4'),
    torsoX(C) {
      const { pb, bw, NECK } = C;
      [['#F2C230', 0.17], ['#18B8B0', 0.14], ['#F2C230', 0.11]].forEach(([c, r], i) => pb.add(G.tor(0.18, TAU, 18, 5), c, 0, NECK - 0.06 + i * 0.012, 0.005, r * bw, r * 0.85, 0.12, PI / 2, 0, 0));
      pb.box(0.07, 0.06, 0.03, '#18B8B0', 0, -0.1, C.frontZ(-0.1) + 0.03);
    },
    armX(C, part) { if (part === 'fa') C.pb.cyl(0.075 * C.af, 0.05, '#F2C230', 0, 0.18, 0, 0, 0, 0, 12); if (part === 'ua') C.pb.segBox([0.065, 0.2, 0], [0.11, 0.15, -0.02], 0.035, 0.006, '#BBA97E'); },
    headX(C) {
      const { pb, R, hy, fz, sideX } = C;
      pb.add(G.sph(14), (x, y, z) => ((((y * 5.5 + angA(x, z) * 0.25) % 1) + 1) % 1 < 0.22 ? '#BBA97E' : '#EADFC4'), 0, hy, 0, sideX, R * 1.06, fz);
      pb.sph(R * 0.62, '#E8DCC0', 0, hy - R * 0.5, R * 0.2, 0.99, 0.9, 1.0, 9);
      pb.segBox([sideX * 0.8, hy + R * 0.6, -0.04], [sideX * 1.6, hy + R * 0.2, -0.2], 0.04, 0.008, '#CDBE98');
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k, d = '#2A2018';
      k.P([cx - 76, cy - 38, cx + 76, cy - 48, cx + 78, cy - 2, cx - 74, cy + 4], d);
      k.G(() => ctx.ellipse(cx + 36, cy - 22, shock ? 20 : 15, shock ? 20 : 15, 0, 0, TAU), '#FFE14A');
      if (shock) { k.G(() => ctx.ellipse(cx - 36, cy - 20, 18, 18, 0, 0, TAU), '#FFE14A'); k.E(cx, cy + 48, 16, 20, d); } else k.S([cx - 50, cy - 18, cx - 22, cy - 22], 6, '#6A5A3A');
      for (let i = 0; i < 4; i++) k.S([cx - 90, cy + 18 + i * 22, cx + 90, cy + 8 + i * 22], 4, '#CDBE98');
    },
    flap: { type: 'scarf', build(C) { const { pb } = C, p = [0.04, 0.3, -0.15];
      pb.segBox(p, [0.08, 0.1, -0.5], 0.05, 0.008, '#E8DCC0'); pb.segBox([-0.06, 0.05, -0.14], [-0.1, -0.12, -0.4], 0.045, 0.008, '#CDBE98'); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#E8DCC0'); for (let i = 0; i < 18; i++) { const v = i * 0.06; P.poly([[0, v], [1, v + 0.12], [1, v + 0.14], [0, v + 0.02]], '#BBA97E'); }
        const r = rng(2); for (let i = 0; i < 8; i++) { const u = r(), v = r(); P.rect(u, v, u + 0.03, v + 0.02, '#3A2E24'); } },
      top(T) { T.gradL('#E8C88A', '#D8A860', '#B8843A'); T.rect(0, 0.08, 1, 0.16, '#18B8B0'); T.rect(0, 0.84, 1, 0.92, '#18B8B0');
        const glyph = [(u) => { T.dot(u, 0.5, 18, '#5A3A1E'); T.dot(u, 0.5, 8, '#E8C88A'); }, (u) => T.poly([[u - 0.025, 0.62], [u, 0.36], [u + 0.025, 0.62]], '#5A3A1E'), (u) => { T.rect(u - 0.02, 0.38, u + 0.02, 0.42, '#5A3A1E'); T.rect(u - 0.005, 0.38, u + 0.005, 0.64, '#5A3A1E'); }];
        for (let i = 0; i < 12; i++) if (i < 3 || i > 8) glyph[i % 3](0.04 + i * 0.08); T.text('MUMBLES', 0.5, 0.5, 72, '#5A3A1E', { italic: false }); } },
  },
  { // 14 — MOJO: gorilla. Massive arms and shoulders, silverback, grey face, backwards red cap, gold chain, board shorts.
    name: 'Mojo', blurb: 'Silverback of the terrain park. Rides switch, because he can.', stats: { speed: 4, tricks: 3, air: 3 }, pref: 'board',
    jacket: '#26232E', pants: '#E0262A', gear: ['#E0262A', '#F2C230', '#26232E'], skin: '#26232E', eyeC: '#3A2414',
    build: [1.45, 1.0], size: 1.06, fit: 1.12, head: [1.05, 0.98, 1.0], headMode: 'custom', neckC: '#26232E', neckR: 1.4, collar: 'none', armR: 1.5, legR: 1.12, hand: 'paw', mitt: '#4A4656', boot: '#18161F', belt: false,
    sleeve: (t, x, y, z) => (t > 0.84 && t < 0.92 ? '#E0262A' : vnoise3(x * 40, y * 30, z * 40) > 0.62 ? '#302C3A' : '#26232E'),
    pant: (t, up, x, y, z) => (up && t < 0.62 ? (Math.abs(Math.abs(angA(x, z)) - PI / 2) < 0.2 ? '#F6F7FB' : '#E0262A') : vnoise3(x * 40, y * 30, z * 40) > 0.62 ? '#302C3A' : '#26232E'),
    torsoX(C) { const { pb, bw, NECK, frontZ } = C; pb.add(G.tor(0.06, TAU, 20, 5), '#F2C230', 0, NECK - 0.08, 0.04, 0.15 * bw, 0.15, 0.12, PI / 2 + 0.5, 0, 0); pb.cyl(0.035, 0.012, '#F2C230', 0, NECK - 0.2, frontZ(NECK - 0.2) + 0.015, PI / 2, 0, 0, 10); },
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, f = '#26232E', s = '#4A4656';
      pb.add(G.sph(14), (x, y, z) => (z > 0.5 && y < 0.35 && y > -0.5 ? s : vnoise3(x * 6, y * 6, z * 6) > 0.6 ? '#3A3646' : f), 0, hy, 0, sideX, R * 0.98, fz);
      pb.sph(1, f, 0, top - 0.01, -0.03, 0.06, 0.07, 0.12, 8);
      pb.add(G.sph(10), s, 0, hy + R * 0.32, fz * 0.8, sideX * 0.88, R * 0.22, R * 0.34);   // brow ridge
      pb.add(G.sph(12), '#6E6A78', 0, hy - R * 0.55, fz * 0.62, sideX * 0.8, R * 0.5, R * 0.62);   // muzzle
      for (const sx of [-1, 1]) { pb.sph(0.014, '#18161F', sx * 0.025, hy - R * 0.25, fz * 1.18, 1.2, 0.8, 1, 6); pb.sph(0.03, s, sx * sideX * 1.0, hy - 0.0, -0.01, 0.6, 1, 0.8, 6); }
      pb.box(0.1, 0.008, 0.01, '#18161F', 0, hy - R * 0.72, fz * 1.22);
      // backwards red cap
      const c1 = '#E0262A';
      pb.add(G.hemi(14), c1, 0, hy + R * 0.32, -0.006, sideX * 1.08, R * 0.72, fz * 1.08);
      pb.add(G.cyl(14), c1, 0, hy + R * 0.38, -fz * 1.08 - 0.07, 0.11, 0.012, 0.09, -0.12, 0, 0); pb.sph(0.016, '#F6F7FB', 0, hy + R * 1.05, -0.006, 1, 0.6, 1, 6);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      k.lidC = '#4A4656';
      for (const sx of [-1, 1]) { if (shock) { k.E(cx + sx * 30, cy - 8, 15, 16, '#FBF7F2'); k.E(cx + sx * 30, cy - 6, 5, 5, k.ink); k.O(cx + sx * 30, cy - 8, 15, 16, k.ink, 5); } else k.eye(cx + sx * 30, cy - 8, 12, '#5A3414', 0, 0.35); }
    },
    paint: { jacket(P) { P.band(0, 1, '#26232E'); const r = rng(13); for (let i = 0; i < 260; i++) { const u = r(), v = r(); P.rect(u, v, u + 0.004, v + 0.03, '#3A3646'); }
        for (const o of [-ATL.W, 0, ATL.W]) { const g = P.ctx.createRadialGradient(o, P.Y(0.58), 4, o, P.Y(0.58), 90); g.addColorStop(0, '#B4B2C0'); g.addColorStop(0.65, '#8A8898'); g.addColorStop(1, 'rgba(138,136,152,0)'); P.ctx.fillStyle = g; P.ctx.fillRect(o - 100, 0, 200, ATL.JH); } for (let i = 0; i < 40; i++) { const u = (r() - 0.5) * 0.26, v = 0.38 + r() * 0.4; P.rect(u, v, u + 0.003, v + 0.045, '#C4C2CE'); }
        for (const u of [0.42, 0.58]) P.circle(u, 0.6, 30, '#3A3646'); P.band(0, 0.12, '#E0262A'); },
      top(T) { T.fill('#1F6A3A'); const r = rng(6); for (let i = 0; i < 16; i++) { const u = r(), v = r(); T.poly([[u, v], [u + 0.08, v - 0.25], [u + 0.16, v], [u + 0.08, v + 0.25]], i % 2 ? '#2E8A4A' : '#185A30'); }
        T.poly([[0.78, 0.3], [0.92, 0.42], [0.95, 0.62], [0.9, 0.7], [0.88, 0.55], [0.8, 0.4]], '#FFD12A'); T.text('MOJO', 0.42, 0.5, 120, '#FFD12A', { stroke: '#18161F' }); } },
  },
  { // 15 — SIR SHRED: knight. Great helm with a visor slit and a huge red plume, plate armour, blue heraldic tabard, blue cape.
    name: 'Sir Shred', blurb: 'Took a sacred vow never to brake. Has kept it, mostly by accident.', stats: { speed: 5, tricks: 2, air: 3 }, pref: 'sled',
    jacket: '#C9D2E6', jacket2: '#8F96AE', pants: '#C9D2E6', gear: ['#2448B8', '#F2C230', '#C9D2E6'], skin: '#C9D2E6', headMode: 'custom', faceGeo: null, neckC: '#8F96AE',
    build: [1.12, 1.02], fit: 1.04, collar: 'none', hand: 'gauntlet', mitt: '#C9D2E6', trimC: '#F2C230', boot: '#8F96AE', beltC: '#5A3420', caps: false,
    sleeve: t => (Math.abs(t - 0.5) < 0.05 || Math.abs(t - 0.2) < 0.02 ? '#8F96AE' : '#C9D2E6'),
    pant: (t, up) => (Math.abs(t - 0.05) < 0.04 ? '#8F96AE' : '#C9D2E6'),
    armX(C, part) { if (part === 'fa') { C.pb.sph(0.075 * C.af, '#8F96AE', 0, 0, 0, 1, 1, 1, 8); C.pb.cone(0.04, 0.06, '#C9D2E6', 0, -0.02, -0.06, PI / 2, 0, 0, 6); } },
    legX(C, part) { if (part === 'sh') { C.pb.sph(0.09 * C.lf, '#8F96AE', 0, 0, 0, 1, 1, 1, 8); C.pb.sph(0.05, '#C9D2E6', 0, 0.0, 0.08, 1, 1, 0.6, 6); } },
    torsoX(C) {
      const { pb, bw, NECK } = C;
      for (const sx of [-1, 1]) for (let i = 0; i < 2; i++) pb.add(G.hemi(12), i ? '#8F96AE' : '#C9D2E6', sx * (0.22 + i * 0.02) * bw, 0.44 - i * 0.05, 0, 0.13 - i * 0.01, 0.1, 0.13, 0, 0, -sx * (0.45 + i * 0.25));
      pb.tor(0.1, 0.035, '#8F96AE', 0, NECK - 0.03, 0, PI / 2, 0, 0, TAU, 14);
      pb.add(G.frus(0.85, 14), (x, y, z) => (((y * 4 + 10) | 0) % 2 ? '#C9D2E6' : '#8F96AE'), 0, -0.21, 0, 0.21 * bw, 0.16, 0.17);
      pb.box(0.08, 0.06, 0.03, '#F2C230', 0, -0.13, C.frontZ(-0.13) + 0.03);
    },
    headX(C) {
      const { pb, R, hy, fz, sideX } = C, S = '#C9D2E6', D = '#18161F';
      pb.add(G.frus(0.94, 18), S, 0, hy - 0.01, 0, R * 1.1, 0.3, R * 1.14);
      pb.add(G.hemi(16), S, 0, hy + 0.14, 0, R * 1.04, R * 0.75, R * 1.08);
      pb.box(0.22, 0.026, 0.03, D, 0, hy + 0.035, fz * 1.08); pb.box(0.026, 0.2, 0.03, '#F2C230', 0, hy - 0.02, fz * 1.12);
      for (let i = 0; i < 3; i++) for (let j = 0; j < 2; j++) pb.box(0.012, 0.012, 0.02, D, 0.05 + i * 0.025, hy - 0.04 - j * 0.03, fz * 1.06);
      pb.tor(R * 1.12, 0.014, '#F2C230', 0, hy - 0.15, 0, PI / 2, 0, 0, TAU, 16);
      const pts = qbez([0, hy + 0.24, 0.0], [0, hy + 0.5, -0.12], [0, hy + 0.32, -0.42], 6);
      tubeP(pb, pts, 0.065, 0.035, k => (k > 0.6 ? '#B81C22' : '#E0262A'), 8); pb.cone(0.035, 0.09, '#B81C22', 0, hy + 0.26, -0.47, -PI / 2 - 0.9, 0, 0, 7);
    },
    flap: { type: 'cape', build(C) { const { pb, bw } = C, p = [0, 0.47, -0.13];
      pb.add(capeGeo('kn', 0.32, 0.52, 0.72), (x, y) => (y < -0.68 || Math.abs(x) > 0.15 - y * 0.12 ? '#F2C230' : '#2448B8'), p[0], p[1], p[2] - 0.02, bw, 1, 1, 0, 0, 0); return p; } },
    paint: { jacket(P) { P.grad(0, 1, '#8F96AE', '#E4E8F2'); for (let j = 0; j < 8; j++) P.band(0.1 + j * 0.11, 0.11 + j * 0.11, '#8F96AE');
        for (const uc of [0.5, 0]) { P.rect(uc - 0.14, 0.02, uc + 0.14, 0.82, '#2448B8'); P.chev(uc, 0.7, 0.13, -0.12, 0.06, '#F2C230'); for (const [du, v] of [[-0.07, 0.35], [0.07, 0.35], [0, 0.18]]) P.star(uc + du, v, 9, '#F2C230'); } },
      top(T) { T.fill('#2448B8'); T.rect(0, 0, 1, 0.5, '#F2C230'); T.rect(0.5, 0, 1, 1, '#2448B8'); T.rect(0.5, 0, 1, 0.5, '#2448B8'); T.rect(0.5, 0.5, 1, 1, '#F2C230');
        T.chev(0.3, 0.12, 0.05, '#C9D2E6'); T.text('SIR SHRED', 0.5, 0.5, 78, '#FFFFFF', { stroke: '#18161F', italic: false }); } },
  },
  { // 16 — EL AVALANCHA: luchador. Magenta-and-gold flame mask with a fin, bare muscled arms, championship belt, cape.
    name: 'El Avalancha', blurb: 'Undefeated in the ring and on the rail. The mask never, ever comes off.', stats: { speed: 3, tricks: 5, air: 4 }, pref: 'board',
    jacket: '#E0207A', jacket2: '#FFC21A', pants: '#E0207A', gear: ['#E0207A', '#FFC21A', '#18161F'], skin: '#E0207A', skinReal: '#C88E62', eyeC: '#2A1A10', ears: false,
    build: [1.18, 1.0], fit: 1.02, collar: 'none', armR: 1.22, hand: 'wrap', mitt: '#F6F7FB', boot: '#F6F7FB', belt: false, caps: false,
    sleeve: (t, x, y, z) => (t > 0.86 ? '#F6F7FB' : '#C88E62'),
    pant: (t, up, x, y, z) => (!up && t > 0.7 ? '#F6F7FB' : Math.abs(Math.abs(angA(x, z)) - PI / 2) < 0.22 + (Math.sin(y * 60) * 0.12) ? '#FFC21A' : '#E0207A'),
    torsoX(C) {
      const { pb, bw, frontZ } = C;
      pb.tor(0.165 * bw, 0.045, '#18161F', 0, -0.07, 0, PI / 2, 0, 0, TAU, 16);
      const fzb = frontZ(-0.07) + 0.04; pb.add(G.cyl(14), '#FFC21A', 0, -0.06, fzb, 0.1, 0.02, 0.075, PI / 2, 0, 0); pb.cyl(0.05, 0.024, '#E0207A', 0, -0.06, fzb + 0.006, PI / 2, 0, 0, 10);
      for (const sx of [-1, 1]) pb.sph(0.02, '#3AE0FF', sx * 0.1, -0.06, fzb - 0.01, 1, 1, 0.6, 6);
      for (const sx of [-1, 1]) pb.sph(0.095 * bw, '#C88E62', sx * 0.212 * bw, 0.44, -0.005, 1.05, 0.95, 1, 8);
    },
    headX(C) {
      const { pb, R, hy, top } = C;
      tubeP(pb, [[0, hy + R * 0.7, R * 0.72], [0, top + 0.02, 0.0], [0, hy + R * 0.7, -R * 0.75], [0, hy, -R * 1.05]].map(p => p), 0.02, 0.016, '#FFC21A', 6);
      for (let i = 0; i < 3; i++) pb.seg([-0.03, hy - 0.02 - i * 0.03, -R * 1.0], [0.03, hy - 0.035 - i * 0.03, -R * 1.0], 0.006, '#F6F7FB', 4);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k, Gd = '#FFC21A';
      for (const sx of [-1, 1]) { k.P([cx + sx * 8, cy - 70, cx + sx * 40, cy - 110, cx + sx * 30, cy - 78, cx + sx * 62, cy - 96, cx + sx * 46, cy - 58], Gd);
        k.P([cx + sx * 12, cy - 40, cx + sx * 76, cy - 52, cx + sx * 70, cy + 6, cx + sx * 20, cy + 2], '#F6F7FB'); k.S([cx + sx * 12, cy - 40, cx + sx * 76, cy - 52, cx + sx * 70, cy + 6, cx + sx * 20, cy + 2, cx + sx * 12, cy - 40], 6, Gd);
        k.lidC = '#F6F7FB';
        if (shock) { k.E(cx + sx * 42, cy - 20, 17, 18, '#FBF7F2'); k.E(cx + sx * 42, cy - 18, 5, 5, k.ink); k.O(cx + sx * 42, cy - 20, 17, 18, k.ink, 5); } else k.eye(cx + sx * 42, cy - 20, 15, '#2A1A10', 0, 0.35); }
      k.E(cx, cy + 44, 34, 24, ch.skinReal); k.O(cx, cy + 44, 34, 24, Gd, 5);
      if (shock) k.E(cx, cy + 46, 14, 16, '#2A1018'); else { k.S([cx - 18, cy + 42, cx, cy + 56, cx + 18, cy + 42], 6); }
    },
    flap: { type: 'cape', build(C) { const { pb, bw } = C, p = [0, 0.47, -0.14];
      pb.add(capeGeo('lu', 0.36, 0.6, 0.7), (x, y) => (y < -0.64 || Math.abs(x) > 0.16 - y * 0.15 ? '#FFC21A' : Math.hypot(x, y + 0.3) < 0.07 ? '#FFC21A' : '#E0207A'), p[0], p[1], p[2] - 0.02, bw, 1, 1, 0, 0, 0); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#C88E62'); for (const u of [0.42, 0.58]) P.circle(u, 0.66, 26, '#B07A52'); for (let i = 0; i < 3; i++) P.rect(0.47, 0.3 + i * 0.09, 0.53, 0.31 + i * 0.09, '#B07A52');
        P.band(0, 0.16, '#E0207A'); for (const u of [0.36, 0.64, -0.14, 0.14]) P.rect(u - 0.025, 0.16, u + 0.025, 1, '#E0207A'); P.rect(-0.14, 0.16, 0.14, 0.55, '#E0207A'); P.text('AVALANCHA', 0, 0.35, 22, '#FFC21A', { italic: false }); },
      top(T) { T.fill('#E0207A'); for (let i = 0; i < 9; i++) { const u = 0.04 + i * 0.07; T.poly([[u, 1], [u + 0.03, 0.4 + 0.2 * Math.sin(i)], [u + 0.05, 0.7], [u + 0.08, 0.3 + 0.2 * Math.cos(i)], [u + 0.1, 1]], '#FFC21A'); }
        T.star(0.86, 0.5, 70, '#FFC21A'); T.star(0.86, 0.5, 44, '#E0207A'); T.text('AVALANCHA', 0.42, 0.32, 70, '#FFFFFF', { stroke: '#18161F' }); } },
  },
  { // 17 — VIX: fox. Pointed snout, big black-tipped ears, white cheeks, goggles on the forehead, huge bushy tail, teal jacket.
    name: 'Vix', blurb: 'Quick, quiet, and gone through the trees before you even see the tracks.', stats: { speed: 5, tricks: 4, air: 3 }, pref: 'ski',
    jacket: '#12B3A8', jacket2: '#1D2E6E', pants: '#1D2E6E', gear: ['#F2762E', '#12B3A8', '#1D2E6E'], skin: '#F2762E', eyeC: '#3A8A2A',
    build: [0.96, 1.0], size: 0.97, fit: 1.08, head: [0.95, 0.95, 1.0], headMode: 'custom', neckC: '#FBF4EA', hand: 'paw', mitt: '#1E1A22', boot: '#F6F7FB', zip: '#1D2E6E', collar: 'high',
    sleeve: t => (t > 0.9 ? '#1D2E6E' : Math.abs(t - 0.4) < 0.05 ? '#F2762E' : '#12B3A8'), pant: (t, up) => (!up && t > 0.86 ? '#12B3A8' : !up && Math.abs(t - 0.1) < 0.06 ? '#F2762E' : '#1D2E6E'),
    headX(C) {
      const { pb, R, hy, top, fz, sideX } = C, O = '#F2762E', W = '#FBF4EA', K = '#1E1A22';
      pb.add(G.sph(14), (x, y, z) => (y < -0.2 && z > 0.05 ? W : O), 0, hy, 0, sideX, R * 0.95, fz);
      for (const sx of [-1, 1]) { pb.cone(0.05, 0.1, W, sx * sideX * 0.95, hy - R * 0.45, R * 0.1, 0, 0, sx * 1.9, 5);
        pb.add(G.cone(4), (x, y) => (y > 0.18 ? K : O), sx * R * 0.55, top + 0.05, -0.02, 0.075, 0.17, 0.03, 0, 0, -sx * 0.32); pb.add(G.cone(4), W, sx * R * 0.53, top + 0.035, 0.0, 0.04, 0.1, 0.02, 0, 0, -sx * 0.32); }
      pb.add(G.cone(10), (x, y, z) => (z > 0.1 ? W : O), 0, hy - R * 0.38, fz + 0.06, 0.07, 0.18, 0.06, PI / 2, 0, 0);
      pb.sph(0.024, K, 0, hy - R * 0.38, fz + 0.15, 1.2, 0.9, 1, 7);
      // goggles pushed up on the forehead
      const gy = hy + R * 0.58, gr = fz * 1.0;
      const fr = arcBand(gr + 0.004, 0.07, 2.0, 12, 1); prep(fr); pb.add(fr, '#1D2E6E', 0, gy, 0, 1, 1, 1, -0.5, 0, 0);
      const ln = arcBand(gr + 0.012, 0.05, 1.84, 12, 3); prep(ln); pb.cmode = 'vert'; pb.add(ln, (x, y) => (((x * 3 + y * 9 + 10) % 1) < 0.1 ? new T.Color(1.5, 1.5, 1.5) : _cc('#7AF0FF', '#12B3A8', 0.5 - y / 0.05)), 0, gy, 0, 1, 1, 1, -0.5, 0, 0); pb.cmode = 'tri';
      pb.add(OPEN(1, 14), '#1D2E6E', 0, gy - 0.005, -0.005, gr * 0.98, 0.022, gr * 0.98, -0.5, 0, 0);
    },
    faceFn(ctx, ch, oy, shock) {
      const k = FK(ctx, oy), { cx, cy } = k;
      for (const sx of [-1, 1]) { if (shock) { k.E(cx + sx * 40, cy - 20, 18, 20, '#FBF7F2'); k.E(cx + sx * 40, cy - 18, 5, 5, k.ink); k.O(cx + sx * 40, cy - 20, 18, 20, k.ink, 5); }
        else { k.lidC = '#F2762E'; k.eye(cx + sx * 40, cy - 18, 17, '#4AA83A', sx * 2, 0.4); k.S([cx + sx * 66, cy - 36, cx + sx * 20, cy - 30], 7, k.ink); } }
    },
    flap: { type: 'tail', build(C) { const { pb } = C, p = [0, -0.07, -0.14];
      const pts = qbez(p, [0, -0.28, -0.4], [0.02, -0.08, -0.74], 5);
      pts.forEach((q, i) => { if (i) pb.sph([0, 0.065, 0.09, 0.105, 0.1, 0.07][i], i === 5 ? '#FBF4EA' : '#F2762E', q[0], q[1], q[2], 1, 1, 1.25, 9); }); return p; } },
    paint: { jacket(P) { P.band(0, 1, '#12B3A8'); P.band(0, 0.1, '#1D2E6E'); P.band(0.52, 0.58, '#F2762E'); P.band(0.58, 0.6, '#FBF4EA'); P.text('VIX', 0, 0.75, 44, '#FBF4EA', { stroke: '#1D2E6E', lw: 6 }); },
      top(T) { T.gradL('#F2762E', '#E0462A', '#B82A3A'); T.poly([[0.0, 0.8], [0.3, 0.3], [0.6, 0.2], [0.85, 0.4], [0.6, 0.35], [0.35, 0.5], [0.1, 0.95]], '#FBF4EA'); T.poly([[0.85, 0.4], [0.95, 0.5], [0.9, 0.3]], '#1E1A22');
        T.text('VIX', 0.62, 0.68, 110, '#1D2E6E', { stroke: '#FBF4EA' }); } },
  },
];
const PLAYER_COUNT = 9;


/* ---------------- faces (canvas, 256 x 256 per expression: normal on top, shock below) */
function drawFace(ctx, ch, oy, shock) {
  const cx = 128, cy = oy + 128, ink = PAL.ink;
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  // soft cheekbone shading + jaw shadow (gives structure, not blush)
  const ec = ch.eyeC || '#3B2A22';
  // almond eye: ink upper lash line with a flick, iris clipped by the lid
  const eye = (x, y, w, h, lid, side, look) => {
    lid = lid || 0; look = look || 0; w *= 1.2; h *= 1.35;
    ctx.save();
    ctx.beginPath(); ctx.moveTo(x - w, y); ctx.quadraticCurveTo(x, y - h * 2 * (1 - lid * 0.6), x + w, y - 2 * side); ctx.quadraticCurveTo(x, y + h * 1.4, x - w, y); ctx.closePath();
    ctx.fillStyle = '#FBF7F2'; ctx.fill(); ctx.clip();
    ctx.fillStyle = ec; ctx.beginPath(); ctx.arc(x + look, y - h * 0.15, h * 1.05, 0, TAU); ctx.fill();
    ctx.fillStyle = ink; ctx.beginPath(); ctx.arc(x + look, y - h * 0.15, h * 0.55, 0, TAU); ctx.fill();
    ctx.fillStyle = PAL.white; ctx.beginPath(); ctx.arc(x + look - h * 0.35, y - h * 0.5, h * 0.28, 0, TAU); ctx.fill();
    ctx.restore();
    ctx.strokeStyle = ink; ctx.lineWidth = 9;
    ctx.beginPath(); ctx.moveTo(x - w - 2 * side, y + 2); ctx.quadraticCurveTo(x, y - h * 2 * (1 - lid * 0.6) - 1, x + w + 4 * side, y - 5); ctx.lineTo(x + w + 10 * side, y - 9); ctx.stroke();
  };
  const brow = (x0, y0, x1, y1, bend, w) => { ctx.strokeStyle = ch.browC || ch.hairC || ink; ctx.lineWidth = (w || 11) * 1.3; ctx.beginPath(); ctx.moveTo(x0, y0); ctx.quadraticCurveTo((x0 + x1) / 2, Math.min(y0, y1) - (bend || 4), x1, y1); ctx.stroke(); };
  const masked = !!ch.mask;
  if (shock) {
    ctx.fillStyle = '#FBF7F2';
    for (const sx of [-1, 1]) { ctx.beginPath(); ctx.ellipse(cx + sx * 34, cy - 24, 18, 20, 0, 0, TAU); ctx.fill(); }
    for (const sx of [-1, 1]) { ctx.fillStyle = ink; ctx.beginPath(); ctx.arc(cx + sx * 34, cy - 22, 7, 0, TAU); ctx.fill(); ctx.strokeStyle = ink; ctx.lineWidth = 6; ctx.beginPath(); ctx.ellipse(cx + sx * 34, cy - 24, 18, 20, 0, 0, TAU); ctx.stroke(); }
    brow(cx - 58, cy - 56, cx - 16, cy - 66, 6); brow(cx + 16, cy - 66, cx + 58, cy - 56, 6);
    if (!masked) { ctx.fillStyle = ink; ctx.beginPath(); ctx.ellipse(cx, cy + 48, 20, 22, 0, 0, TAU); ctx.fill(); ctx.fillStyle = '#B23A44'; ctx.beginPath(); ctx.ellipse(cx, cy + 58, 12, 8, 0, 0, TAU); ctx.fill(); }
    return;
  }
  // nose: a crisp side shadow + nostril tick
  ctx.strokeStyle = 'rgba(70,30,25,0.55)'; ctx.lineWidth = 5;
  ctx.beginPath(); ctx.moveTo(cx + 6, cy - 14); ctx.quadraticCurveTo(cx + 13, cy + 12, cx + 2, cy + 16); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(cx - 10, cy + 16); ctx.lineTo(cx - 4, cy + 18); ctx.stroke();
  const mouth = (pts, w) => { ctx.strokeStyle = ink; ctx.lineWidth = (w || 6) * 1.35; ctx.beginPath(); ctx.moveTo(pts[0], pts[1]); ctx.quadraticCurveTo(pts[2], pts[3], pts[4], pts[5]); ctx.stroke(); };
  switch (ch.face) {
    case 'smirk':   // one brow up, lids low, half smile pulled to one side
      eye(cx - 36, cy - 20, 20, 9, 0.35, -1, 3); eye(cx + 36, cy - 20, 20, 9, 0.35, 1, 3);
      brow(cx - 60, cy - 44, cx - 16, cy - 42, 3); brow(cx + 16, cy - 46, cx + 60, cy - 58, 8);
      mouth([cx - 22, cy + 46, cx + 6, cy + 52, cx + 30, cy + 36]); ctx.lineWidth = 4; ctx.beginPath(); ctx.moveTo(cx + 28, cy + 34); ctx.lineTo(cx + 35, cy + 40); ctx.stroke();
      break;
    case 'grin':    // confident wide grin, teeth
      eye(cx - 36, cy - 22, 19, 10, 0.15, -1, 0); eye(cx + 36, cy - 22, 19, 10, 0.15, 1, 0);
      brow(cx - 60, cy - 48, cx - 16, cy - 50, 6); brow(cx + 16, cy - 50, cx + 60, cy - 48, 6);
      ctx.fillStyle = ink; ctx.beginPath(); ctx.moveTo(cx - 36, cy + 32); ctx.quadraticCurveTo(cx, cy + 74, cx + 38, cy + 28); ctx.quadraticCurveTo(cx, cy + 44, cx - 36, cy + 32); ctx.fill();
      ctx.fillStyle = '#FBF7F2'; ctx.beginPath(); ctx.moveTo(cx - 30, cy + 36); ctx.quadraticCurveTo(cx, cy + 48, cx + 32, cy + 33); ctx.lineTo(cx + 28, cy + 42); ctx.quadraticCurveTo(cx, cy + 54, cx - 26, cy + 42); ctx.closePath(); ctx.fill();
      break;
    case 'fierce':  // narrowed eyes, hard angled brows (mouth under a mask)
      eye(cx - 36, cy - 18, 20, 8, 0.45, -1, 2); eye(cx + 36, cy - 18, 20, 8, 0.45, 1, 2);
      brow(cx - 62, cy - 46, cx - 14, cy - 30, -2, 13); brow(cx + 14, cy - 30, cx + 62, cy - 46, -2, 13);
      mouth([cx - 24, cy + 40, cx + 4, cy + 46, cx + 30, cy + 34]);
      break;
    case 'smile':   // bright, assured closed smile
      eye(cx - 36, cy - 22, 19, 11, 0.1, -1, 0); eye(cx + 36, cy - 22, 19, 11, 0.1, 1, 0);
      brow(cx - 58, cy - 50, cx - 18, cy - 52, 5, 9); brow(cx + 18, cy - 52, cx + 58, cy - 50, 5, 9);
      mouth([cx - 26, cy + 36, cx, cy + 56, cx + 26, cy + 36]);
      ctx.lineWidth = 3; for (const sx of [-1, 1]) { ctx.beginPath(); ctx.moveTo(cx + sx * 26, cy + 36); ctx.lineTo(cx + sx * 31, cy + 31); ctx.stroke(); }
      break;
    case 'focus':   // locked in
      eye(cx - 36, cy - 18, 20, 9, 0.4, -1, 0); eye(cx + 36, cy - 18, 20, 9, 0.4, 1, 0);
      brow(cx - 60, cy - 40, cx - 14, cy - 34, 0, 12); brow(cx + 14, cy - 34, cx + 60, cy - 40, 0, 12);
      mouth([cx - 20, cy + 42, cx, cy + 40, cx + 20, cy + 42], 6);
      break;
    case 'cool':    // calm, half-lidded
      eye(cx - 36, cy - 20, 20, 9, 0.5, -1, 0); eye(cx + 36, cy - 20, 20, 9, 0.5, 1, 0);
      brow(cx - 58, cy - 44, cx - 16, cy - 44, 3, 8); brow(cx + 16, cy - 44, cx + 58, cy - 44, 3, 8);
      mouth([cx - 18, cy + 42, cx + 2, cy + 48, cx + 22, cy + 40]);
      break;
    case 'wink':    // wink + cocky smile
      eye(cx - 36, cy - 22, 19, 10, 0.15, -1, 0);
      ctx.strokeStyle = ink; ctx.lineWidth = 7; ctx.beginPath(); ctx.moveTo(cx + 16, cy - 20); ctx.quadraticCurveTo(cx + 36, cy - 10, cx + 58, cy - 22); ctx.stroke();
      brow(cx - 60, cy - 50, cx - 16, cy - 52, 6); brow(cx + 16, cy - 42, cx + 60, cy - 46, 2);
      ctx.fillStyle = ink; ctx.beginPath(); ctx.moveTo(cx - 32, cy + 34); ctx.quadraticCurveTo(cx + 4, cy + 68, cx + 36, cy + 28); ctx.quadraticCurveTo(cx, cy + 46, cx - 32, cy + 34); ctx.fill();
      ctx.fillStyle = '#FBF7F2'; ctx.beginPath(); ctx.moveTo(cx - 26, cy + 38); ctx.quadraticCurveTo(cx, cy + 48, cx + 30, cy + 33); ctx.lineTo(cx + 26, cy + 41); ctx.quadraticCurveTo(cx, cy + 52, cx - 22, cy + 43); ctx.closePath(); ctx.fill();
      break;
  }
}
const _faceTex = {};
function faceTexture(ci) {
  if (_faceTex[ci]) return _faceTex[ci];
  const ch = CHARS[ci];
  const f = (ctx, oy, shock) => { ctx.save(); ctx.beginPath(); ctx.rect(0, oy - 30, 256, 256); ctx.clip(); (ch.faceFn || drawFace)(ctx, ch, oy, shock); if (ch.faceOver) ch.faceOver(ctx, ch, oy, shock); ctx.restore(); };
  const t = canvasTex(256, 512, (ctx) => { ctx.clearRect(0, 0, 256, 512); f(ctx, 30, false); f(ctx, 256 + 30, true); });
  t.repeat.set(1, 0.5); t.offset.set(0, 0.5);
  return (_faceTex[ci] = t);
}

/* ---------------- per-rider atlas: jacket wrap (top half) + top-sheet graphic (lower half) + a white texel.
   One canvas + one toon material per character; the torso and the board / skis / sled meshes use it, so crisp
   graphics and original wordmarks cost no extra draw calls. Jacket u: 0 back centre, .25 rider's right, .5 front, .75 left;
   v: 0 = bottom of the hips, 1 = neck (hem at ~.09, chest ~.7, shoulders ~.87). Top sheet: u tail -> nose, v across. */
const ATL = { W: 512, JH: 252, TY: 260, TH: 236, WHITE: [0.985, 0.012] };
const JV = y => (y + 0.2) / 0.75;   // torso y (unscaled) -> jacket v
const RFONT = (px, it) => `${it === false ? '' : 'italic '}900 ${px}px "Futura", "Arial Black", "Helvetica Neue", Impact, sans-serif`;
function jacketPainter(ctx) {
  const W = ATL.W, H = ATL.JH;
  const X = u => u * W, Y = v => (1 - v) * H;
  const wrap = fn => { for (const o of [-W, 0, W]) { ctx.save(); ctx.translate(o, 0); fn(); ctx.restore(); } };
  const P = {
    ctx, X, Y,
    band(v0, v1, c) { ctx.fillStyle = c; ctx.fillRect(0, Y(v1), W, Y(v0) - Y(v1) + 0.6); },
    grad(v0, v1, c0, c1) { const g = ctx.createLinearGradient(0, Y(v0), 0, Y(v1)); g.addColorStop(0, c0); g.addColorStop(1, c1); ctx.fillStyle = g; ctx.fillRect(0, Y(v1), W, Y(v0) - Y(v1) + 0.6); },
    rect(u0, v0, u1, v1, c) { wrap(() => { ctx.fillStyle = c; ctx.fillRect(X(u0), Y(v1), X(u1) - X(u0), Y(v0) - Y(v1)); }); },
    poly(pts, c) { wrap(() => { ctx.fillStyle = c; ctx.beginPath(); pts.forEach(([u, v], i) => (i ? ctx.lineTo(X(u), Y(v)) : ctx.moveTo(X(u), Y(v)))); ctx.closePath(); ctx.fill(); }); },
    // chevron pointing down (dh > 0) or up (dh < 0), centred at uc, top edge at vc
    chev(uc, vc, hw, dh, th, c) { P.poly([[uc - hw, vc], [uc, vc - dh], [uc + hw, vc], [uc + hw, vc - th], [uc, vc - dh - th], [uc - hw, vc - th]], c); },
    text(str, uc, vc, px, c, o) { o = o || {}; wrap(() => { ctx.save(); ctx.translate(X(uc), Y(vc)); ctx.scale(o.sx || 1, o.sy || 0.72); ctx.rotate(o.rot || 0);
      ctx.font = RFONT(px, o.italic); ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      if (o.stroke) { ctx.lineWidth = o.lw || px * 0.16; ctx.strokeStyle = o.stroke; ctx.lineJoin = 'round'; ctx.strokeText(str, 0, 0); }
      ctx.fillStyle = c; ctx.fillText(str, 0, 0); ctx.restore(); }); },
    circle(uc, vc, r, c) { wrap(() => { ctx.fillStyle = c; ctx.beginPath(); ctx.ellipse(X(uc), Y(vc), r, r * 0.72, 0, 0, TAU); ctx.fill(); }); },
    star(uc, vc, r, c, rot) { wrap(() => { ctx.save(); ctx.translate(X(uc), Y(vc)); ctx.scale(1, 0.72); ctx.rotate(rot || 0); ctx.fillStyle = c; ctx.beginPath();
      for (let i = 0; i < 10; i++) { const a = -PI / 2 + i * PI / 5, rr = i % 2 ? r * 0.45 : r; ctx.lineTo(Math.cos(a) * rr, Math.sin(a) * rr); } ctx.closePath(); ctx.fill(); ctx.restore(); }); },
    // all-over patterns in canvas pixels
    camo(cols, seed, v0, v1) { const r = rng(seed); ctx.save(); ctx.beginPath(); ctx.rect(0, Y(v1), W, Y(v0) - Y(v1)); ctx.clip(); ctx.fillStyle = cols[0]; ctx.fillRect(0, 0, W, H);
      for (let k = 1; k < cols.length; k++) for (let i = 0; i < 26; i++) { const x = r() * W, y = r() * H, s = 10 + r() * 22; ctx.fillStyle = cols[k]; ctx.beginPath();
        for (let j = 0; j < 7; j++) { const a = j / 7 * TAU, rr = s * (0.6 + r() * 0.7); ctx.lineTo(x + Math.cos(a) * rr * 1.4, y + Math.sin(a) * rr * 0.8); } ctx.closePath(); ctx.fill();
        if (x < 40) { ctx.save(); ctx.translate(W, 0); ctx.fill(); ctx.restore(); } } ctx.restore(); },
    plaid(c1, c2, c3, sz, v0, v1) { ctx.save(); ctx.beginPath(); ctx.rect(0, Y(v1), W, Y(v0) - Y(v1)); ctx.clip(); ctx.fillStyle = c1; ctx.fillRect(0, 0, W, H);
      ctx.globalAlpha = 0.6; ctx.fillStyle = c2; for (let x = 0; x < W; x += sz * 2) ctx.fillRect(x, 0, sz, H); for (let y = 0; y < H; y += sz * 2 * 0.72) ctx.fillRect(0, y, W, sz * 0.72);
      ctx.globalAlpha = 1; ctx.fillStyle = c3; for (let x = 0; x < W; x += sz * 2) for (let y = 0; y < H; y += sz * 2 * 0.72) ctx.fillRect(x, y, sz, sz * 0.72); ctx.restore(); },
  };
  return P;
}
// top sheet painter: x = along (0 tail .. 1 nose), y = across (0..1). Text / shapes are scaled so they read undistorted on a board.
function topPainter(ctx) {
  const W = ATL.W, H = ATL.TH, K = (W / 1.6) / (H / 0.3);   // horizontal px per metre / vertical px per metre
  const X = u => u * W, Y = v => v * H;
  const T = {
    ctx, X, Y, K,
    fill(c) { ctx.fillStyle = c; ctx.fillRect(0, 0, W, H); },
    gradL(c0, c1, c2) { const g = ctx.createLinearGradient(0, 0, W, 0); g.addColorStop(0, c0); if (c2) { g.addColorStop(0.5, c1); g.addColorStop(1, c2); } else g.addColorStop(1, c1); ctx.fillStyle = g; ctx.fillRect(0, 0, W, H); },
    rect(u0, v0, u1, v1, c) { ctx.fillStyle = c; ctx.fillRect(X(u0), Y(v0), X(u1) - X(u0), Y(v1) - Y(v0)); },
    poly(pts, c) { ctx.fillStyle = c; ctx.beginPath(); pts.forEach(([u, v], i) => (i ? ctx.lineTo(X(u), Y(v)) : ctx.moveTo(X(u), Y(v)))); ctx.closePath(); ctx.fill(); },
    // chevron pointing to the nose, tip at u
    chev(u, du, th, c) { T.poly([[u - du, 0], [u, 0.5], [u - du, 1], [u - du - th, 1], [u - th, 0.5], [u - du - th, 0]], c); },
    stripes(c, w, gap, slope) { ctx.fillStyle = c; for (let x = -H * 2; x < W + H * 2; x += gap) { ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x + w, 0); ctx.lineTo(x + w + slope * H, H); ctx.lineTo(x + slope * H, H); ctx.closePath(); ctx.fill(); } },
    text(str, u, v, px, c, o) { o = o || {}; ctx.save(); ctx.translate(X(u), Y(v)); ctx.scale(K * (o.sx || 1.4), 1); ctx.font = RFONT(px, o.italic); ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      if (o.stroke) { ctx.lineWidth = px * 0.14; ctx.strokeStyle = o.stroke; ctx.lineJoin = 'round'; ctx.strokeText(str, 0, 0); } ctx.fillStyle = c; ctx.fillText(str, 0, 0); ctx.restore(); },
    dot(u, v, r, c) { ctx.fillStyle = c; ctx.beginPath(); ctx.ellipse(X(u), Y(v), r * K, r, 0, 0, TAU); ctx.fill(); },
    star(u, v, r, c) { ctx.save(); ctx.translate(X(u), Y(v)); ctx.scale(K, 1); ctx.fillStyle = c; ctx.beginPath(); for (let i = 0; i < 10; i++) { const a = -PI / 2 + i * PI / 5, rr = i % 2 ? r * 0.45 : r; ctx.lineTo(Math.cos(a) * rr, Math.sin(a) * rr); } ctx.closePath(); ctx.fill(); ctx.restore(); },
    bolt(u, v, s, c) { ctx.save(); ctx.translate(X(u), Y(v)); ctx.scale(K * 1.6, 1); ctx.fillStyle = c; ctx.beginPath();
      [[-0.2, -1], [0.45, -1], [0.1, -0.15], [0.55, -0.15], [-0.35, 1.1], [-0.05, 0.15], [-0.5, 0.15]].forEach(([a, b], i) => (i ? ctx.lineTo(a * s, b * s) : ctx.moveTo(a * s, b * s))); ctx.closePath(); ctx.fill(); ctx.restore(); },
  };
  return T;
}
CHARS.forEach(c => { c.paint = c.paint || {}; });
const _riderAtlas = {};
function riderAtlasMat(ci) {
  if (_riderAtlas[ci]) return _riderAtlas[ci];
  const ch0 = CHARS[ci % CHARS.length], p = ch0.paint;
  const tex = canvasTex(ATL.W, ATL.W, ctx => {
    ctx.fillStyle = '#FFFFFF'; ctx.fillRect(0, 0, ATL.W, ATL.W);
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, ATL.W, ATL.JH); ctx.clip(); (p.jacket || (P => P.band(0, 1, ch0.jacket)))(jacketPainter(ctx)); ctx.restore();
    ctx.save(); ctx.translate(0, ATL.TY); ctx.beginPath(); ctx.rect(0, 0, ATL.W, ATL.TH); ctx.clip(); (p.top || (T => T.fill(ch0.gear[0])))(topPainter(ctx)); ctx.restore();
    ctx.fillStyle = '#FFFFFF'; ctx.fillRect(ATL.W - 24, ATL.W - 14, 24, 14);
  });
  tex.anisotropy = 4;
  return (_riderAtlas[ci] = makeToon({ map: tex, bias: 0.18, rim: 0.85, cls: 1.0, grain: 0.4, fill: 0.8, emit: true }));
}
// uv helpers: jacket (from torso-space y), top sheet (along 0..1, across 0..1), white texel for everything else
const uvJacket = (u, v) => [u, 1 - (1 - v) * ATL.JH / ATL.W];
const uvTop = (a, b) => [a, 1 - (ATL.TY + Math.max(0, Math.min(1, b)) * ATL.TH) / ATL.W];
// give every geometry in a PB list a uv attribute (white texel unless already set)
function fillUV(list) {
  for (const g of list || []) if (!g.attributes.uv) { const n = g.attributes.position.count, a = new Float32Array(n * 2); for (let i = 0; i < n; i++) { a[i * 2] = ATL.WHITE[0]; a[i * 2 + 1] = ATL.WHITE[1]; } g.setAttribute('uv', new T.BufferAttribute(a, 2)); }
}
// per-triangle uv: test(cx, cy, cz) on the triangle centroid; map(x, y, z) -> [u, v] for its vertices; others get the white texel
function triUV(g, test, map) {
  const p = g.attributes.position.array, n = g.attributes.position.count, a = new Float32Array(n * 2);
  for (let i = 0; i < n; i += 3) {
    const cx = (p[i * 3] + p[i * 3 + 3] + p[i * 3 + 6]) / 3, cy = (p[i * 3 + 1] + p[i * 3 + 4] + p[i * 3 + 7]) / 3, cz = (p[i * 3 + 2] + p[i * 3 + 5] + p[i * 3 + 8]) / 3;
    const on = test(cx, cy, cz);
    for (let k = 0; k < 3; k++) { const q = i + k; const uv = on ? map(p[q * 3], p[q * 3 + 1], p[q * 3 + 2]) : ATL.WHITE; a[q * 2] = uv[0]; a[q * 2 + 1] = uv[1]; }
  }
  g.setAttribute('uv', new T.BufferAttribute(a, 2));
}

/* ---------------- geometry helpers */
const LIMB = { ua: 0.31, fa: 0.3, th: 0.45, sh: 0.47 };
const LEG_D = LIMB.th + LIMB.sh - 0.88;      // legs are longer than v6: pelvis heights in setPose add this
const POLE_L = 1.2;
const HEAD_R = 0.155;
const _riderGeo = {};
// tube through rings [y, rx, rz, zoff] (linear between rings), seam at the back, optional end caps. Coordinates are final.
function ringTube(rings0, radial, caps, sub, vOf) {
  let rings = rings0;
  if (sub > 1) { rings = []; for (let i = 0; i < rings0.length - 1; i++) { const a = rings0[i], b = rings0[i + 1]; for (let k = 0; k < sub; k++) { const f = k / sub; rings.push(a.map((v, q) => (v || 0) + ((b[q] || 0) - (v || 0)) * f)); } } rings.push(rings0[rings0.length - 1]); }
  const pos = [], idx = [], nr = rings.length;
  for (let i = 0; i < nr; i++) {
    const [y, rx, rz, zo] = rings[i];
    for (let j = 0; j <= radial; j++) { const a = PI + j / radial * TAU; pos.push(Math.sin(a) * rx, y, Math.cos(a) * rz + (zo || 0)); }
  }
  const W = radial + 1;
  for (let i = 0; i < nr - 1; i++) for (let j = 0; j < radial; j++) { const a = i * W + j, b = a + 1, c = a + W, d = c + 1; idx.push(a, b, d, a, d, c); }
  if (caps) {
    const b0 = pos.length / 3; pos.push(0, rings[0][0], rings[0][3] || 0);
    for (let j = 0; j < radial; j++) idx.push(b0, j + 1, j);
    const t = nr - 1, b1 = pos.length / 3; pos.push(0, rings[t][0], rings[t][3] || 0);
    for (let j = 0; j < radial; j++) idx.push(b1, t * W + j, t * W + j + 1);
  }
  const g = new T.BufferGeometry();
  g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.setIndex(idx); g.computeVertexNormals();
  if (vOf) { const uv = []; for (let i = 0; i < nr; i++) for (let j = 0; j <= radial; j++) uv.push(...uvJacket(j / radial, vOf(rings[i][0])));
    if (caps) { uv.push(...ATL.WHITE, ...ATL.WHITE); } g.setAttribute('uv', new T.Float32BufferAttribute(uv, 2)); }
  // weld the seam normals
  const n = g.attributes.normal;
  for (let i = 0; i < nr; i++) { const a = i * W, b = a + radial; const x = n.getX(a) + n.getX(b), y = n.getY(a) + n.getY(b), z = n.getZ(a) + n.getZ(b), l = Math.hypot(x, y, z) || 1; n.setXYZ(a, x / l, y / l, z / l); n.setXYZ(b, x / l, y / l, z / l); }
  return g;
}
// add a non-unit geometry built in final coordinates (colour fn gets final coordinates)
const OPEN = (k, n) => base('open' + k + '_' + n, () => new T.CylinderGeometry(k, 1, 1, n, 3, true));
const putF = (pb, g, c, mode) => { const m0 = pb.cmode; pb.cmode = mode || 'quad'; const r = pb.put(g, c, _P.set(0, 0, 0), _Q.identity(), _S.set(1, 1, 1)); pb.cmode = m0; return r; };
// curved band (goggle lens / frame): open cylinder arc around the head at radius r, height h, centred on +z
function arcBand(r, h, arc, seg, vseg) { return new T.CylinderGeometry(r, r * 0.97, h, seg || 14, vseg || 3, true, -arc / 2, arc); }
// limb: rings along +y (t 0..1), colour fn (t, x, y, z)
function limbTube(len, prof, cfn, radial, sub) {
  const rings = prof.map(([t, r]) => [t * len, r, r, 0]);
  const g = ringTube(rings, radial || 10, true, sub || 2);
  return { g, c: (x, y, z) => cfn(y / len, x, y, z) };
}

/* ---------------- v9 rider geometry. One rig for every character; each character adds its own head, body, hands,
   feet and an optional animated "flap" (cape / tail / scarf / banner) through hooks. Hook context C:
   { pb, ch, kind, bw, bh, fit, g1, g2, g3, NECK, frontZ(y), R, hy, top, fz, sideX, hs } */
const EM = c => col(c).clone().multiplyScalar(4);   // emissive vertex colour (riderMat USE_EMIT)
// polyline tube through pts with radius r0 -> r1 (+ ball joints so bends stay smooth)
function tubeP(pb, pts, r0, r1, c, n, balls) {
  const N = pts.length - 1;
  for (let i = 0; i < N; i++) {
    const k = i / Math.max(1, N - 1), r = r0 + (r1 - r0) * (N > 1 ? k : 0), cc = typeof c === 'function' ? c(i / N) : c;
    pb.seg(pts[i], pts[i + 1], r, cc, n || 7);
    if (balls !== false && i > 0) pb.sph(r, cc, pts[i][0], pts[i][1], pts[i][2], 1, 1, 1, n || 7);
  }
}
// quadratic bezier sample
function qbez(a, b, c, n) { const o = []; for (let i = 0; i <= n; i++) { const t = i / n, u = 1 - t; o.push([0, 1, 2].map(k => u * u * a[k] + 2 * u * t * b[k] + t * t * c[k])); } return o; }
// fur colour fn (noise between two tones), local coordinates
const furF = (a, b, sc, th) => (x, y, z) => (vnoise3(x * sc + 3.1, y * sc * 1.7, z * sc) > (th || 0.55) ? b : a);
function riderGeos(ci, kind) {
  const key = ci + kind;
  if (_riderGeo[key]) return _riderGeo[key];
  const ch = CHARS[ci], bw = ch.build[0], bh = ch.build[1], fit = ch.fit || 1;
  const out = {};
  const [g1, g2, g3] = ch.gear;
  const C = { ch, kind, bw, bh, fit, g1, g2, g3, out };
  /* ---------- torso: pelvis origin, +z forward */
  let pb = new PB(ci * 13 + 1); pb.jit = 0.012; C.pb = pb;
  const jf = fit;
  const RINGS = (ch.rings || [
    [-0.2, 0.112, 0.098], [-0.16, 0.14, 0.115], [-0.13, 0.148, 0.12],
    [-0.13, 0.198 * jf, 0.158 * jf], [-0.09, 0.192 * jf, 0.154 * jf], [0.02, 0.174 * jf, 0.14 * jf], [0.14, 0.168 * jf, 0.133 * jf, 0.008], [0.24, 0.18 * jf, 0.136 * jf, 0.012],
    [0.33, 0.205 * jf, 0.142 * jf, 0.014], [0.4, 0.214 * jf, 0.138 * jf, 0.01], [0.45, 0.21 * jf, 0.128 * jf, 0], [0.495, 0.178 * jf, 0.112 * jf, -0.006], [0.53, 0.118, 0.088, -0.004], [0.55, 0.07, 0.066, 0],
  ]).map(([y, rx, rz, zo]) => [y * bh, rx * bw, rz * (0.5 + 0.5 * bw), zo || 0]);
  const NECK = (ch.neckY || 0.55) * bh, TOPJ = 0.53 * bh, HEM = -0.13 * bh;
  const frontZ = y => { let a = RINGS[0], b = RINGS[RINGS.length - 1]; for (let i = 0; i < RINGS.length - 1; i++) if (y >= RINGS[i][0] && y <= RINGS[i + 1][0]) { a = RINGS[i]; b = RINGS[i + 1]; break; } const k = (y - a[0]) / Math.max(1e-4, b[0] - a[0]); return a[2] + (b[2] - a[2]) * k + (a[3] || 0); };
  const sideW = y => { let a = RINGS[0], b = RINGS[RINGS.length - 1]; for (let i = 0; i < RINGS.length - 1; i++) if (y >= RINGS[i][0] && y <= RINGS[i + 1][0]) { a = RINGS[i]; b = RINGS[i + 1]; break; } const k = (y - a[0]) / Math.max(1e-4, b[0] - a[0]); return a[1] + (b[1] - a[1]) * k; };
  Object.assign(C, { NECK, HEM, TOPJ, frontZ, sideW, RINGS });
  if (ch.torso !== 'custom') {
    putF(pb, ringTube(RINGS, 20, true, 2, y => JV(y / bh)), '#FFFFFF');
    if (ch.belt !== false) pb.tor(0.142 * bw, 0.016, ch.beltC || PAL.ink, 0, -0.145 * bh, 0, PI / 2, 0, 0, TAU, 12);
    if (ch.zip) for (let i = 0; i < 6; i++) { const y0 = HEM + (TOPJ - 0.04 - HEM) * i / 6, y1 = HEM + (TOPJ - 0.04 - HEM) * (i + 1) / 6; pb.segBox([0, y0, frontZ(y0) + 0.004], [0, y1, frontZ(y1) + 0.004], 0.018, 0.012, ch.zip); }
    if (ch.collar === 'high') pb.frus(0.08, 0.095, 0.085, ch.jacket2, 0, NECK + 0.01, 0.004, 14);
    else if (ch.collar !== 'none') { pb.frus(0.085, 0.1, 0.06, ch.jacket2 || ch.jacket, 0, NECK, 0.005, 14); pb.tor(0.086, 0.022, ch.jacket2 || ch.jacket, 0, NECK + 0.03, 0.005, PI / 2, 0, 0, TAU, 12); }
    if (ch.hood) { pb.sph(0.13, ch.hoodC || ch.jacket, 0, NECK - 0.03, -0.12, 1.25 * bw, 0.62, 0.7, 10); pb.tor(0.1, 0.03, ch.jacket2, 0, NECK - 0.0, -0.1, PI / 2 + 0.5, 0, 0, TAU, 10); }
    if (ch.caps !== false) for (const sx of [-1, 1]) pb.sph(0.09 * Math.min(1.12, fit), ch.sleeve(0.02, sx, 0, 0), sx * 0.212 * bw * Math.min(1.1, jf), 0.44 * bh, -0.005, 1.05, 0.95, 1, 8);
  }
  if (ch.torsoX) ch.torsoX(C);
  fillUV(pb.lists.body); out.torso = pb.geometry('body');
  out.shoulder = ch.shoulder ? ch.shoulder(C) : [0.212 * bw * Math.min(1.1, jf), 0.44 * bh, 0];
  out.neck = NECK;
  /* ---------- flap: animated part, built in torso space, pivot returned by the hook */
  if (ch.flap) {
    pb = new PB(ci * 13 + 11); pb.jit = 0.01; C.pb = pb;
    const piv = ch.flap.build(C);
    const g = pb.geometry('body'); g.translate(-piv[0], -piv[1], -piv[2]); g.computeBoundingSphere();
    out.flap = { geo: g, pivot: piv, type: ch.flap.type || 'cape', amp: ch.flap.amp || 1 };
  }
  /* ---------- head: origin at the neck, face +z */
  const hs = ch.head || [0.94, 1.06, 1.0], R = HEAD_R;
  pb = new PB(ci * 13 + 2); pb.jit = 0.006; C.pb = pb;
  const hy = (ch.headY != null ? ch.headY : 0.055) + R * hs[1], top = hy + R * hs[1], fz = R * hs[2], sideX = R * hs[0];
  Object.assign(C, { R, hy, top, fz, sideX, hs });
  if (ch.neck !== false) pb.cyl(0.058 * Math.min(1.2, bw) * (ch.neckR || 1), 0.12, ch.neckC || ch.skin, 0, 0.03, 0.005, 0, 0, 0, 10);
  if (ch.headMode !== 'custom') {
    const sk = ch.skinF || ch.skin;
    pb.add(G.sph(13), sk, 0, hy, 0, R * hs[0], R * hs[1], R * hs[2]);
    pb.sph(R * 0.62, ch.skin, 0, hy - R * 0.5, R * 0.2, hs[0] * 1.05, 0.9, 1.0, 9);   // jaw
    if (ch.ears !== false) for (const sx of [-1, 1]) pb.sph(0.028, ch.skin, sx * sideX * 0.98, hy - 0.01, -0.01, 0.55, 1, 0.8, 6);
    if (ch.nose !== false) pb.sph(0.02, ch.skin, 0, hy - 0.02, fz - 0.006, 0.7, 1.15, 0.9, 7);
  }
  if (ch.headX) ch.headX(C);
  out.head = pb.geometry('body');
  if (ch.faceGeo === null) out.face = null;
  else {
    const fp = Object.assign({ k: 1.006, dy: 0, dz: 0, hs }, ch.faceGeo || {});
    out.face = new T.SphereGeometry(R * fp.k, 14, 10, PI / 2 - 1.1, 2.2, 0.7, 1.6).scale(fp.hs[0], fp.hs[1], fp.hs[2]).translate(0, hy + fp.dy, fp.dz);
    if (fp.plane) { out.face = new T.PlaneGeometry(fp.plane[0], fp.plane[1]); const uv = out.face.attributes.uv; for (let i = 0; i < uv.count; i++) uv.setXY(i, uv.getX(i), uv.getY(i)); out.face.translate(0, hy + fp.dy, fp.dz); }
  }
  out.headInfo = { R, hy, top, fz, sideX };
  /* ---------- limbs */
  const mitt = ch.mitt || PAL.ink, sl = (t, x, y, z) => ch.sleeve(t, x, y, z);
  const af = Math.min(1.15, fit * 1.05) * (ch.armR || 1);
  C.af = af;
  pb = new PB(ci * 13 + 7); pb.jit = 0; C.pb = pb;
  let L;
  if (ch.limb === 'bone') {
    const bc = ch.boneC;
    pb.seg([0, 0, 0], [0, LIMB.ua, 0], 0.034, bc, 7); pb.sph(0.05, bc, 0, 0.0, 0, 1, 1, 1, 7); pb.sph(0.045, bc, 0, LIMB.ua, 0, 1, 1, 1, 7);
  } else {
    L = limbTube(LIMB.ua, [[0, 0.074 * af], [0.5, 0.072 * af], [1, 0.066 * af]], (t, x, y, z) => sl(t * 0.5, x, y, z), 10);
    putF(pb, L.g, L.c); pb.sph(0.074 * af, sl(0, 0, 0, 0), 0, 0, 0, 1, 1, 1, 6);
  }
  if (ch.armX) ch.armX(C, 'ua');
  out.ua = pb.geometry('body');
  pb = new PB(ci * 13 + 8); pb.jit = 0; C.pb = pb;
  if (ch.limb === 'bone') {
    const bc = ch.boneC;
    pb.seg([0.016, 0, 0], [0.016, LIMB.fa, 0], 0.022, bc, 6); pb.seg([-0.018, 0, 0], [-0.018, LIMB.fa, 0], 0.02, bc, 6); pb.sph(0.03, bc, 0, LIMB.fa, 0, 1.2, 0.8, 1, 6);
  } else {
    const ha = ch.hand === 'mitt' || !ch.hand;
    L = limbTube(LIMB.fa, ha ? [[0, 0.066 * af], [0.84, 0.07 * af], [0.88, 0.072 * af], [0.9, 0.05], [1, 0.05]] : [[0, 0.066 * af], [0.92, 0.064 * af], [1, 0.05 * af]], (t, x, y, z) => (ha && t > 0.89 ? mitt : sl(0.5 + t * 0.5, x, y, z)), 10);
    putF(pb, L.g, L.c); pb.sph(0.066 * af, sl(0.5, 0, 0, 0), 0, 0, 0, 1, 1, 1, 6);
  }
  if (ch.armX) ch.armX(C, 'fa');
  HANDS[ch.hand || 'mitt'](C, pb, mitt);
  out.fa = pb.geometry('body');
  const lf = fit * (ch.legR || 1);
  C.lf = lf;
  const pantF = up => (t, x, y, z) => ch.pant(t, up, x, y, z);
  pb = new PB(ci * 13 + 9); pb.jit = 0; C.pb = pb;
  if (ch.limb === 'bone') {
    const bc = ch.boneC;
    pb.seg([0, 0, 0], [0, LIMB.th, 0], 0.042, bc, 7); pb.sph(0.058, bc, 0, 0.01, 0, 1, 1, 1, 7); pb.sph(0.056, bc, 0, LIMB.th, 0, 1.1, 0.9, 1.1, 7);
  } else {
    L = limbTube(LIMB.th, [[0, 0.118 * lf], [0.3, 0.116 * lf], [0.7, 0.104 * lf], [1, 0.096 * lf]], pantF(true), 10);
    putF(pb, L.g, L.c); pb.sph(0.112 * lf, ch.pant(0, true, 0, 0, 0), 0, 0, 0, 1, 1, 1, 6);
  }
  if (ch.legX) ch.legX(C, 'th');
  out.th = pb.geometry('body');
  pb = new PB(ci * 13 + 10); pb.jit = 0; C.pb = pb;
  if (ch.limb === 'bone') {
    const bc = ch.boneC;
    pb.seg([0.018, 0, 0], [0.018, LIMB.sh, 0], 0.03, bc, 6); pb.seg([-0.02, 0, 0], [-0.02, LIMB.sh, 0], 0.022, bc, 6);
  } else {
    const flare = ch.legFlare === false ? [[0, 0.096 * lf], [0.5, 0.09 * lf], [1, 0.086 * lf]] : [[0, 0.096 * lf], [0.3, 0.092 * lf], [0.55, 0.096 * lf], [0.62, 0.1 * lf], [0.66, 0.097 * lf], [0.78, 0.106 * lf], [0.86, 0.104 * lf], [0.95, 0.118 * lf], [1, 0.12 * lf]];
    L = limbTube(LIMB.sh, flare, pantF(false), 10, 1);
    putF(pb, L.g, L.c); pb.sph(0.096 * lf, ch.pant(0, false, 0, 0, 0), 0, 0, 0, 1, 1, 1, 6);
  }
  if (ch.legX) ch.legX(C, 'sh');
  if (kind === 'sled') FEET[ch.foot || 'boot'](C, pb, ch.boot || PAL.ink);   // sled riders show their feet
  out.sh = pb.geometry('body');
  riderGear(C, ci, kind, out);
  for (const k in out) if (out[k] && out[k].computeBoundingSphere) out[k].computeBoundingSphere();
  if (out.sled) for (const k in out.sled) out.sled[k].computeBoundingSphere();
  return (_riderGeo[key] = out);
}
/* hands, built on the forearm (end of the forearm at y = LIMB.fa) */
const HANDS = {
  mitt(C, pb, c) {   // glove: gauntlet + hand + thumb + knuckle stripe
    pb.frus(0.056, 0.062, 0.06, c, 0, LIMB.fa - 0.005, 0, 10);
    pb.sph(0.05, c, 0, LIMB.fa + 0.055, 0.0, 0.95, 1.3, 0.72, 8);
    pb.sph(0.022, c, 0.045, LIMB.fa + 0.03, 0.02, 1, 1.6, 1, 6);
    pb.box(0.07, 0.014, 0.02, bright(c, 0.7), 0, LIMB.fa + 0.07, 0.03);
  },
  bone(C, pb) {   // skeletal hand: palm + four fingers + thumb
    const c = C.ch.boneC, y = LIMB.fa + 0.03;
    pb.sph(0.034, c, 0, y, 0, 1.1, 0.9, 0.6, 7);
    for (let i = 0; i < 4; i++) { const x = -0.03 + i * 0.02; pb.seg([x, y + 0.02, 0], [x * 1.2, y + 0.075, 0.012], 0.008, c, 4); pb.seg([x * 1.2, y + 0.075, 0.012], [x * 1.25, y + 0.11, 0.03], 0.007, c, 4); }
    pb.seg([0.035, y, 0.01], [0.06, y + 0.04, 0.03], 0.008, c, 4);
  },
  hoof(C, pb, c) {   // fetlock fluff + hoof
    pb.sph(0.062, C.ch.fluff || '#FFFFFF', 0, LIMB.fa - 0.01, 0, 1, 0.9, 1, 8);
    pb.frus(0.045, 0.058, 0.08, c, 0, LIMB.fa + 0.06, 0, 10);
    pb.cyl(0.06, 0.02, bright(c, 0.6), 0, LIMB.fa + 0.105, 0, 0, 0, 0, 10);
  },
  claw(C, pb, c) {   // big furry paw with three claws
    pb.sph(0.072 * C.af / 1.1, furF(c, bright(c, 0.82), 30), 0, LIMB.fa + 0.04, 0, 1, 1.15, 0.9, 8);
    for (let i = -1; i <= 1; i++) pb.cone(0.014, 0.06, C.ch.clawC || '#F3EAD8', i * 0.03, LIMB.fa + 0.12, 0.02, 0.3, 0, 0, 5);
  },
  paw(C, pb, c) {   // round paw / fist
    pb.sph(0.062 * Math.max(1, C.af * 0.85), c, 0, LIMB.fa + 0.045, 0, 1, 1.15, 0.9, 8);
    pb.sph(0.024, c, 0.05, LIMB.fa + 0.03, 0.02, 1, 1.5, 1, 6);
  },
  flipper(C, pb, c) {   // penguin flipper: long flat paddle
    pb.add(G.sph(10), (x, y, z) => (z > 0.2 ? C.ch.flipC2 || '#F6F7FB' : c), 0, LIMB.fa + 0.06, 0, 0.065, 0.15, 0.028);
  },
  gauntlet(C, pb, c) {   // armoured glove: flared cuff, plated hand
    pb.frus(0.06, 0.078, 0.07, c, 0, LIMB.fa - 0.02, 0, 10);
    pb.tor(0.074, 0.01, C.ch.trimC || PAL.ink, 0, LIMB.fa - 0.055, 0, PI / 2, 0, 0, TAU, 10);
    pb.sph(0.05, c, 0, LIMB.fa + 0.055, 0.0, 0.95, 1.3, 0.75, 8);
    pb.box(0.075, 0.02, 0.06, bright(c, 0.75), 0, LIMB.fa + 0.07, 0.0);
    pb.sph(0.022, c, 0.045, LIMB.fa + 0.03, 0.02, 1, 1.6, 1, 6);
  },
  robot(C, pb, c) {   // claw: wrist joint, palm, three fingers
    pb.sph(0.04, PAL.ink, 0, LIMB.fa - 0.005, 0, 1, 1, 1, 8);
    pb.box(0.08, 0.05, 0.05, c, 0, LIMB.fa + 0.04, 0);
    for (const [x, z] of [[-0.028, 0.012], [0.028, 0.012], [0, -0.02]]) { pb.seg([x, LIMB.fa + 0.06, z], [x * 1.3, LIMB.fa + 0.12, z * 1.5], 0.011, C.ch.fingerC || PAL.steel, 5); pb.cone(0.011, 0.03, PAL.ink, x * 1.35, LIMB.fa + 0.14, z * 1.6, 0, 0, 0, 4); }
  },
  alien(C, pb, c) {   // three long fingers with round tips
    pb.sph(0.038, c, 0, LIMB.fa + 0.03, 0, 1, 1, 0.7, 7);
    for (let i = -1; i <= 1; i++) { pb.seg([i * 0.022, LIMB.fa + 0.04, 0], [i * 0.04, LIMB.fa + 0.13, 0.01], 0.01, c, 5); pb.sph(0.016, c, i * 0.04, LIMB.fa + 0.135, 0.01, 1, 1, 1, 5); }
  },
  wrap(C, pb, c) {   // taped fist
    pb.sph(0.052, C.ch.skin, 0, LIMB.fa + 0.05, 0, 1, 1.2, 0.85, 8);
    pb.cyl(0.056, 0.05, c, 0, LIMB.fa + 0.0, 0, 0, 0, 0, 10);
  },
};
/* sled-riding feet, on the shin (ankle at y = LIMB.sh) */
const FEET = {
  boot(C, pb, c) { pb.cyl(0.085, 0.08, c, 0, LIMB.sh + 0.03, 0, 0, 0, 0, 12); pb.sph(0.095, c, 0, LIMB.sh + 0.09, 0, 1, 0.8, 1, 12); pb.cyl(0.098, 0.03, PAL.ink, 0, LIMB.sh + 0.14, 0, 0, 0, 0, 12); },
  hoof(C, pb, c) { pb.sph(0.08, C.ch.fluff || '#FFFFFF', 0, LIMB.sh + 0.0, 0, 1, 0.8, 1, 8); pb.frus(0.07, 0.085, 0.1, c, 0, LIMB.sh + 0.07, 0, 12); },
  paw(C, pb, c) { pb.sph(0.12, furF(c, bright(c, 0.85), 30), 0, LIMB.sh + 0.07, 0, 1, 0.85, 1.05, 10); for (let i = -1; i <= 1; i++) pb.cone(0.016, 0.05, C.ch.clawC || '#F3EAD8', i * 0.05, LIMB.sh + 0.16, 0.05, 0.4, 0, 0, 5); },
  webbed(C, pb, c) { pb.seg([0, LIMB.sh - 0.02, 0], [0, LIMB.sh + 0.06, 0], 0.04, c, 6); for (let i = -1; i <= 1; i++) pb.add(G.sph(8), c, i * 0.045, LIMB.sh + 0.1, 0.02, 0.04, 0.08, 0.02, 0, 0, -i * 0.4); },
  bone(C, pb) { const c = C.ch.boneC; pb.sph(0.045, c, 0, LIMB.sh + 0.02, 0, 1, 1, 1, 7); for (let i = -1; i <= 1; i++) pb.seg([i * 0.02, LIMB.sh + 0.03, 0], [i * 0.035, LIMB.sh + 0.13, 0.02], 0.012, c, 4); },
  robot(C, pb, c) { pb.sph(0.045, PAL.ink, 0, LIMB.sh, 0, 1, 1, 1, 8); pb.box(0.15, 0.1, 0.16, c, 0, LIMB.sh + 0.08, 0); pb.box(0.16, 0.03, 0.17, PAL.ink, 0, LIMB.sh + 0.14, 0); },
  dino(C, pb, c) { pb.sph(0.09, c, 0, LIMB.sh + 0.05, 0, 1, 0.9, 1, 8); for (let i = -1; i <= 1; i++) { pb.sph(0.04, c, i * 0.05, LIMB.sh + 0.12, 0.02, 1, 1.2, 1, 6); pb.cone(0.014, 0.04, '#F6F7FB', i * 0.05, LIMB.sh + 0.17, 0.02, 0, 0, 0, 4); } },
};
/* ride gear with signature top sheets (unchanged v8 shapes; colours from the character's gear) */
function riderGear(C, ci, kind, out) {
  const ch = C.ch, [g1, g2] = ch.gear;
  let pb;
  if (kind === 'board') {
    pb = new PB(ci * 13 + 3); pb.jit = 0;
    const bg = new T.BoxGeometry(0.3, 0.04, 1.6, 6, 1, 24); prep(bg);
    pb.cmode = 'quad';
    const gb = pb.put(bg, (x, y, z) => (y < -0.012 ? (Math.abs(x) > 0.12 ? PAL.steel : _cc(g1, '#18161F', 0.55)) : Math.abs(y) < 0.012 ? g2 : '#FFFFFF'), new T.Vector3(0, 0.05, 0), new T.Quaternion(), new T.Vector3(1, 1, 1));
    triUV(gb, (x, y, z) => y > 0.069, (x, y, z) => uvTop(z / 1.6 + 0.5, 0.5 - x / 0.3));
    const p = gb.attributes.position.array;
    for (let i = 0; i < p.length; i += 3) { const az = Math.abs(p[i + 2]); if (az > 0.55) p[i + 1] += (az - 0.55) * (az - 0.55) * 1.1; const w = az > 0.62 ? Math.max(0.5, 1 - (az - 0.62) * 2.4) : 1 - 0.04 * Math.cos(p[i + 2] / 0.62 * PI / 2); p[i] *= w; }
    gb.computeVertexNormals(); pb.cmode = 'tri';
    const bc = ch.boot || PAL.tire;
    for (const sz of [-0.26, 0.26]) {
      pb.box(0.26, 0.025, 0.2, '#18161F', 0, 0.082, sz);
      pb.add(G.box(), '#18161F', -0.135, 0.21, sz, 0.03, 0.26, 0.19, 0, 0, 0.18);
      pb.box(0.02, 0.16, 0.13, g1, -0.12, 0.2, sz, 0, 0, 0.18);
      pb.box(0.31, 0.04, 0.13, '#18161F', 0.025, 0.11, sz);
      pb.sph(0.075, bc, 0.1, 0.145, sz, 1.2, 0.62, 0.85, 8);
      pb.add(G.cyl(10), bc, -0.03, 0.2, sz, 0.085, 0.17, 0.075, 0, 0, -0.08);
      pb.box(0.03, 0.14, 0.09, bright(bc, 0.85), 0.05, 0.22, sz, 0, 0, -0.35);
      pb.cyl(0.018, 0.012, g2, 0.0, 0.2, sz + (sz > 0 ? 0.075 : -0.075), PI / 2, 0, 0, 8);
      pb.box(0.06, 0.05, 0.22, g2, 0.12, 0.16, sz, 0, 0, -0.5); pb.box(0.06, 0.05, 0.21, g2, -0.02, 0.24, sz, 0, 0, 0.1);
    }
    fillUV(pb.lists.body); out.board = pb.geometry('body');
  } else if (kind === 'ski') {
    pb = new PB(ci * 13 + 4); pb.jit = 0;
    const sg0 = new T.BoxGeometry(0.085, 0.026, 1.8, 2, 1, 24); prep(sg0);
    pb.cmode = 'quad';
    const sg = pb.put(sg0, (x, y, z) => (y < -0.008 ? _cc(g1, '#18161F', 0.6) : Math.abs(y) < 0.008 ? g2 : '#FFFFFF'), new T.Vector3(0, 0.016, 0), new T.Quaternion(), new T.Vector3(1, 1, 1));
    triUV(sg, (x, y, z) => y > 0.028, (x, y, z) => uvTop(z / 1.8 + 0.5, 0.5 - x / 0.085));
    const p = sg.attributes.position.array;
    for (let i = 0; i < p.length; i += 3) {
      const z = p[i + 2] + 0.1;
      p[i + 2] = z;
      if (z > 0.7) { const k = (z - 0.7) / 0.3; p[i + 1] += k * k * 0.16; p[i + 2] -= k * k * 0.05; p[i] *= 1.0 + 0.12 * Math.sin(k * PI); }
      if (z < -0.66) { const k = (-0.66 - z) / 0.14; p[i + 1] += k * k * 0.05; }
      p[i] *= 0.88 + 0.12 * Math.min(1, Math.abs(z) / 0.6);
    }
    sg.computeVertexNormals(); pb.cmode = 'tri';
    pb.box(0.07, 0.03, 0.14, PAL.steel, 0, 0.045, 0.17); pb.box(0.075, 0.045, 0.12, '#18161F', 0, 0.05, -0.19);
    pb.box(0.012, 0.02, 0.36, g2, 0.045, 0.04, -0.02);
    const bc = ch.boot || PAL.white;
    pb.box(0.11, 0.05, 0.32, '#18161F', 0, 0.08, -0.005);
    pb.add(G.sph(8), bc, 0, 0.125, 0.05, 0.06, 0.055, 0.13);
    pb.add(G.cyl(10), bc, 0, 0.2, -0.04, 0.07, 0.2, 0.085, -0.22, 0, 0);
    pb.add(G.cyl(10), bright(bc, 0.8), 0, 0.31, -0.06, 0.074, 0.04, 0.088, -0.22, 0, 0);
    for (let i = 0; i < 3; i++) pb.box(0.15, 0.018, 0.04, i % 2 ? g2 : '#18161F', 0, 0.14 + i * 0.055, 0.03 - i * 0.022, -0.22, 0, 0);
    fillUV(pb.lists.body); out.ski = pb.geometry('body');
    pb = new PB(ci * 13 + 5); pb.jit = 0;   // pole: grip at y=0, tip at y=POLE_L
    pb.cyl(0.022, 0.17, '#18161F', 0, 0.06, 0, 0, 0, 0, 8); pb.cyl(0.026, 0.02, g2, 0, -0.03, 0, 0, 0, 0, 8);
    pb.tor(0.03, 0.006, '#18161F', 0, -0.02, 0.0, 0, 0, 0, TAU, 8);
    pb.cyl(0.0105, POLE_L - 0.12, g1 === '#F6F7FB' ? PAL.steel : g1, 0, 0.12 + (POLE_L - 0.12) / 2, 0, 0, 0, 0, 6);
    pb.cyl(0.012, 0.08, g2, 0, 0.5, 0, 0, 0, 0, 6);
    pb.add(G.cyl(10), g2, 0, POLE_L - 0.1, 0, 0.05, 0.012, 0.05); pb.cone(0.012, 0.05, PAL.steel, 0, POLE_L - 0.01, 0, PI, 0, 0, 5);
    out.pole = pb.geometry('body');
  } else {
    pb = new PB(ci * 13 + 6); pb.jit = 0;
    for (const sx of [-1, 1]) {
      pb.box(0.07, 0.03, 0.95, PAL.steel, sx * 0.22, 0.03, -0.22); pb.box(0.075, 0.012, 0.95, PAL.ink, sx * 0.22, 0.012, -0.22);
      pb.seg([sx * 0.22, 0.04, -0.62], [sx * 0.22, 0.2, -0.5], 0.025, PAL.metal, 5); pb.seg([sx * 0.22, 0.04, 0.12], [sx * 0.2, 0.2, 0.0], 0.025, PAL.metal, 5);
      pb.seg([sx * 0.22, 0.04, 0.25], [sx * 0.22, 0.09, 0.33], 0.02, PAL.steel, 5);
    }
    pb.box(0.1, 0.03, 0.5, PAL.steel, 0, 0.03, 0.62); pb.seg([0, 0.04, 0.85], [0, 0.11, 0.93], 0.03, PAL.steel, 5);
    pb.seg([0, 0.05, 0.6], [0, 0.26, 0.5], 0.03, PAL.metal, 6);
    const deck = new T.BoxGeometry(0.58, 0.07, 1.2, 6, 1, 12); prep(deck);
    pb.cmode = 'quad'; const gd = pb.put(deck, (x, y, z) => (y < 0.02 ? g2 : '#FFFFFF'), new T.Vector3(0, 0.24, -0.05), new T.Quaternion(), new T.Vector3(1, 1, 1));
    triUV(gd, (x, y, z) => y > 0.274, (x, y, z) => uvTop((z + 0.05) / 1.2 + 0.5, 0.5 - x / 0.58)); pb.cmode = 'tri';
    for (const sx of [-1, 1]) { pb.add(G.cyl(10), g2, sx * 0.3, 0.28, -0.08, 0.06, 1.1, 0.06, PI / 2, 0, 0); pb.sph(0.06, g2, sx * 0.3, 0.28, 0.47, 1, 1, 1, 7); pb.sph(0.06, g2, sx * 0.3, 0.28, -0.63, 1, 1, 1, 7); }
    pb.add(G.sph(10), (x, y, z) => (y > 0.1 ? g1 : g2), 0, 0.3, 0.52, 0.3, 0.14, 0.28, 0, 0, 0);
    pb.add(G.sph(10), PAL.white, 0, 0.36, 0.62, 0.1, 0.04, 0.1, 0, 0, 0);
    pb.box(0.36, 0.08, 0.42, '#18161F', 0, 0.3, -0.24); pb.box(0.36, 0.16, 0.06, '#18161F', 0, 0.36, -0.46, -0.2, 0, 0);
    pb.box(0.6, 0.03, 0.14, g2, 0, 0.42, -0.66, 0.25, 0, 0); for (const sx of [-1, 1]) pb.box(0.03, 0.14, 0.12, g1, sx * 0.27, 0.35, -0.64);
    for (const sx of [-1, 1]) pb.box(0.12, 0.03, 0.1, '#18161F', sx * 0.17, 0.3, 0.5);
    pb.seg([0, 0.26, 0.5], [0, 0.5, 0.38], 0.025, '#18161F', 6); pb.seg([-0.27, 0.5, 0.38], [0.27, 0.5, 0.38], 0.022, '#18161F', 6);
    for (const sx of [-1, 1]) pb.cyl(0.03, 0.1, g2, sx * 0.24, 0.5, 0.38, 0, 0, PI / 2, 8);
    pb.lit(() => { for (const sx of [-1, 1]) pb.box(0.08, 0.03, 0.02, '#FF4A3A', sx * 0.2, 0.42, -0.735, 0.25, 0, 0); });
    fillUV(pb.lists.body);
    out.sled = pb.lists['body|g'] ? { body: pb.geometry('body'), glow: pb.geometry('body|g') } : { body: pb.geometry('body') };
  }
}


const _ik = { d: new T.Vector3(), b: new T.Vector3() };
function ik(a, t, l1, l2, pole, mid, end) {
  const d = _ik.d.subVectors(t, a); let len = d.length();
  len = Math.max(Math.abs(l1 - l2) + 1e-3, Math.min(l1 + l2 - 1e-3, len));
  d.normalize();
  const x = (l1 * l1 - l2 * l2 + len * len) / (2 * len), h = Math.sqrt(Math.max(0, l1 * l1 - x * x));
  const b = _ik.b.copy(pole).addScaledVector(d, -pole.dot(d)); if (b.lengthSq() < 1e-8) b.set(0, 0, 1); b.normalize();
  mid.copy(a).addScaledVector(d, x).addScaledVector(b, h);
  end.copy(a).addScaledVector(d, len);
}
const _sd = new T.Vector3();
function placeSeg(mesh, a, b) { mesh.position.copy(a); _sd.subVectors(b, a).normalize(); mesh.quaternion.setFromUnitVectors(_Y, _sd); }

let _shadowGeo = null, _shadowMat = null;
/* makeRider({kind:'board'|'ski'|'sled', character}) -> { root, setPose, shadow, kind, character, info, head, torso, parts }
   setPose({ crouch, lean, grab, grabStyle, flail, tuck, wipe, t, poleL, poleR, spin })
   board: unchanged v5 rig.  ski: grabStyle 0 safety, 1 mute, 2 japan, 3 tail; poleL / poleR 0..1 pole plants; tuck = racing egg.
   sled: sits on a snow-racer; tuck = lies head-first (skeleton style); grabStyle 0 no-hands, 1 superman, 2 kick-out, 3 tweak (sled pulled sideways).
   'bike' (removed in v6) maps to 'ski'. */
function makeRider(opts) {
  opts = opts || {};
  const kind = opts.kind === 'ski' || opts.kind === 'bike' ? 'ski' : opts.kind === 'sled' ? 'sled' : 'board';
  const n = CHARS.length, ci = (((opts.character | 0) % n) + n) % n, ch = CHARS[ci];
  const geo = riderGeos(ci, kind);
  const root = new T.Group(); root.name = 'rider:' + ch.name;
  const rig = new T.Group(); root.add(rig); rig.scale.setScalar(ch.size || 1);
  const M = (g, mat) => { const m = new T.Mesh(g, mat || riderMat); rig.add(m); return m; };
  const atlas = riderAtlasMat(ci);
  const torso = M(geo.torso, atlas); torso.rotation.order = 'YXZ';
  const head = new T.Group(); head.position.y = geo.neck; head.rotation.order = 'YXZ'; torso.add(head);
  head.add(new T.Mesh(geo.head, riderMat));
  let fUv = new T.Vector4();
  if (geo.face) { const faceMat = makeToon({ map: faceTexture(ci), uvXf: new T.Vector4(1, 0.5, 0, 0.5), vertexColors: false, grain: 0.2, bias: 0.3, rim: 0.5, cls: 1.0, fill: 0.8, emit: true }); fUv = faceMat.uniforms.uUvXf.value; head.add(new T.Mesh(geo.face, faceMat)); }
  // v9: animated flap (cape / tail / scarf / coat tails / banner) on the torso
  let flap = null; const fl = geo.flap;
  if (fl) { flap = new T.Mesh(fl.geo, riderMat); flap.position.set(fl.pivot[0], fl.pivot[1], fl.pivot[2]); flap.rotation.order = 'YXZ'; torso.add(flap); }
  const L = { uaA: M(geo.ua), faA: M(geo.fa), uaB: M(geo.ua), faB: M(geo.fa), thA: M(geo.th), shA: M(geo.sh), thB: M(geo.th), shB: M(geo.sh) };
  let board = null, skiA = null, skiB = null, poleA = null, poleB = null, sled = null;
  if (kind === 'board') board = M(geo.board, atlas);
  else if (kind === 'ski') { skiA = M(geo.ski, atlas); skiB = M(geo.ski, atlas); poleA = M(geo.pole); poleB = M(geo.pole); }
  else { sled = new T.Group(); rig.add(sled); sled.add(new T.Mesh(geo.sled.body, atlas)); if (geo.sled.glow) sled.add(new T.Mesh(geo.sled.glow, glowMat)); }
  if (!_shadowGeo) { _shadowGeo = new T.CircleGeometry(1, 20); _shadowMat = new T.MeshBasicMaterial({ color: PAL.deepShadow, transparent: true, opacity: 0.55, depthWrite: false, fog: true }); }
  const shadow = new T.Mesh(_shadowGeo, _shadowMat); shadow.rotation.x = -PI / 2; shadow.position.y = 0.03;
  shadow.scale.set(kind === 'board' ? 0.45 : kind === 'ski' ? 0.42 : 0.5, kind === 'board' ? 0.95 : 1.0, 1); shadow.layers.set(1); shadow.renderOrder = 2; root.add(shadow);

  const V = () => new T.Vector3();
  const pel = V(), hipA = V(), hipB = V(), shA = V(), shB = V(), fA = V(), fB = V(), hA = V(), hB = V(), mid = V(), end = V(), pole = V(), tmp = V(), tmp2 = V(), tA = V(), tB = V(), dA = V(), dB = V();
  const st2 = { lastT: null };
  const sh = geo.shoulder;
  const lerpV = (out, a, b, k) => out.copy(a).lerp(b, k);
  const clamp01 = x => Math.max(0, Math.min(1, x || 0));
  function limb(up, lo, a, t, l1, l2, poleV) { ik(a, t, l1, l2, poleV, mid, end); placeSeg(up, a, mid); placeSeg(lo, mid, end); }
  function shoulders() {
    torso.updateMatrix();
    shA.set(sh[0], sh[1], sh[2]).applyMatrix4(torso.matrix); shB.set(-sh[0], sh[1], sh[2]).applyMatrix4(torso.matrix);
  }
  function setPose(p) {
    p = p || {};
    const t = p.t != null ? p.t : st.time;
    st2.lastT = t;
    const crouch = clamp01(p.crouch), lean = Math.max(-1, Math.min(1, p.lean || 0)), grab = clamp01(p.grab), gs = (p.grabStyle | 0) & 3,
      flail = clamp01(p.flail), tuck = clamp01(p.tuck), wipe = clamp01(p.wipe);
    const shockFace = flail > 0.5 || wipe > 0.3;
    fUv.w = shockFace ? 0 : 0.5;
    const wob = Math.sin(t * 21) * 0.05 * wipe;
    rig.rotation.set(Math.sin(t * 7.3) * 0.12 * flail, 0, lean * 0.42 * (1 - wipe) + wipe * 1.25 + wob);
    rig.position.y = wipe * 0.25;
    if (kind === 'board') {
      const lift = grab * 0.42 + flail * 0.06;
      board.position.set(0, lift, 0);
      const tw = grab * [0.15, -0.25, -0.55, 0.35][gs];
      board.rotation.set(gs === 2 || gs === 3 ? tw : 0.05 * grab, 0, gs === 1 ? -0.3 * grab : gs === 0 ? 0.2 * grab : 0);
      board.rotation.x += Math.sin(t * 9) * 0.25 * flail; board.rotation.z += Math.cos(t * 8) * 0.2 * flail;
      board.updateMatrix();
      const py = 0.88 + LEG_D - crouch * 0.2 - tuck * 0.3 + lift * 0.45 - wipe * 0.1;
      pel.set(-0.04 - crouch * 0.04 + lean * 0.05, py, 0);
      const yaw = PI / 2 - 0.42 - tuck * 0.2;
      torso.position.copy(pel);
      torso.rotation.set(0.12 + crouch * 0.38 + tuck * 0.6 + grab * 0.35 - wipe * 0.4, yaw, -lean * 0.12);
      head.rotation.set(-(0.12 + crouch * 0.3 + tuck * 0.45) * 0.8 + wipe * 0.3, -yaw * 0.75 + Math.sin(t * 9) * 0.4 * flail, Math.sin(t * 6) * 0.2 * wipe);
      shoulders();
      hipA.set(0, -0.04, -0.1).add(pel); hipB.set(0, -0.04, 0.1).add(pel);
      fA.set(0.0, 0.2, -0.26).applyMatrix4(board.matrix); fB.set(0.0, 0.2, 0.26).applyMatrix4(board.matrix);
      limb(L.thA, L.shA, hipA, fA, LIMB.th, LIMB.sh, pole.set(1, 0.1, -0.45));
      limb(L.thB, L.shB, hipB, fB, LIMB.th, LIMB.sh, pole.set(1, 0.1, 0.45));
      const cr = crouch * 0.15 + tuck * 0.2;
      hA.set(shA.x + 0.1 + lean * 0.1, shA.y - 0.38 - cr, shA.z - 0.36 + tuck * 0.3);
      hB.set(shB.x + 0.2 - lean * 0.1, shB.y - 0.3 - cr, shB.z + 0.42 - tuck * 0.25);
      if (tuck > 0) { tmp.set(pel.x + 0.42, pel.y - 0.12, -0.08); tmp2.set(pel.x + 0.42, pel.y - 0.1, 0.1); lerpV(hA, hA, tmp, tuck); lerpV(hB, hB, tmp2, tuck); }
      if (grab > 0) {
        const tgt = [[0.15, 0.1, -0.04], [-0.15, 0.1, 0.05], [0, 0.12, 0.72], [0.0, 0.12, -0.7]][gs];
        tmp.set(tgt[0], tgt[1], tgt[2]).applyMatrix4(board.matrix);
        const free = tmp2.set(-0.15, 0.45, 0).add(gs === 0 || gs === 3 ? shB : shA); free.z += gs === 0 || gs === 3 ? 0.3 : -0.3;
        if (gs === 0 || gs === 3) { lerpV(hA, hA, tmp, grab); lerpV(hB, hB, free, grab); } else { lerpV(hB, hB, tmp, grab); lerpV(hA, hA, free, grab); }
      }
    } else if (kind === 'ski') {
      // ---- skis. A = rider's left (+x), B = right (-x). Facing +z.
      const pl = clamp01(p.poleL) * (1 - grab) * (1 - tuck), pr = clamp01(p.poleR) * (1 - grab) * (1 - tuck);
      const lift = grab * (gs === 3 ? 0.42 : 0.55);
      const wide = 0.12 + crouch * 0.02 + flail * 0.08 + wipe * 0.12;
      skiA.position.set(wide, lift, lean < 0 ? -lean * 0.12 : 0); skiB.position.set(-wide, lift, lean > 0 ? lean * 0.12 : 0);
      skiA.rotation.set(0, 0, 0); skiB.rotation.set(0, 0, 0);
      if (grab > 0) {
        if (gs === 0) { skiA.rotation.x = -0.12 * grab; skiB.rotation.x = -0.12 * grab; }                                   // safety: skis level, under the body
        else if (gs === 1) { skiA.rotation.set(-0.2 * grab, -0.3 * grab, 0.25 * grab); skiB.rotation.set(-0.2 * grab, -0.3 * grab, 0.25 * grab); skiA.position.x -= 0.06 * grab; skiB.position.x -= 0.06 * grab; } // mute: both skis swung across
        else if (gs === 2) { skiA.rotation.set(0.35 * grab, -0.55 * grab, 0.2 * grab); skiB.rotation.set(0.35 * grab, 0.55 * grab, -0.2 * grab); skiA.position.z -= 0.1 * grab; skiB.position.z -= 0.1 * grab; } // japan: tips crossed in front, tails up
        else { skiA.rotation.set(-0.7 * grab, 0.12 * grab, 0); skiB.rotation.set(-0.7 * grab, -0.12 * grab, 0); skiA.position.z += 0.25 * grab; skiB.position.z += 0.25 * grab; }  // tail: tips way up
      }
      if (flail > 0) { skiA.rotation.x += Math.sin(t * 9) * 0.5 * flail; skiA.rotation.y += 0.35 * flail; skiB.rotation.x += Math.cos(t * 8) * 0.5 * flail; skiB.rotation.y -= 0.35 * flail; skiA.position.y += 0.15 * flail; skiB.position.y += 0.1 * flail; }
      if (p.split > 0) { const sp = clamp01(p.split); skiA.position.x += 0.3 * sp; skiB.position.x -= 0.3 * sp; skiA.rotation.y += 0.45 * sp; skiB.rotation.y -= 0.45 * sp; } // v10 spread eagle
      if (wipe > 0) { skiA.rotation.y += 0.6 * wipe; skiB.rotation.y -= 0.4 * wipe; }
      skiA.updateMatrix(); skiB.updateMatrix();
      const pitch = 0.2 + crouch * 0.32 + tuck * 0.95 + grab * (gs === 3 ? 0.15 : 0.55) + flail * -0.1 - wipe * 0.35;
      pel.set(lean * 0.06, 0.92 + LEG_D - crouch * 0.24 - tuck * 0.36 + grab * 0.08 - wipe * 0.1, -0.06 - crouch * 0.04 - tuck * 0.1);
      torso.position.copy(pel);
      const twist = grab * (gs === 1 ? -0.35 : gs === 2 ? 0.3 : gs === 3 ? 0.55 : 0);
      torso.rotation.set(pitch, twist + Math.sin(t * 9) * 0.2 * flail, -lean * 0.22);
      head.rotation.set(-pitch * 0.85 + wipe * 0.3, -twist * 0.8 + Math.sin(t * 9) * 0.4 * flail, lean * 0.15 + Math.sin(t * 6) * 0.2 * wipe);
      shoulders();
      hipA.set(0.1, -0.05, 0).add(pel); hipB.set(-0.1, -0.05, 0).add(pel);
      fA.set(0, 0.15, -0.03).applyMatrix4(skiA.matrix); fB.set(0, 0.15, -0.03).applyMatrix4(skiB.matrix);
      limb(L.thA, L.shA, hipA, fA, LIMB.th, LIMB.sh, pole.set(0.15, 0.05, 1));
      limb(L.thB, L.shB, hipB, fB, LIMB.th, LIMB.sh, pole.set(-0.15, 0.05, 1));
      // hands: forward + out at waist height, pole plant reaches forward; tuck = fists in front of the chin
      const cr = crouch * 0.1;
      hA.set(shA.x + 0.14, shA.y - 0.44 + cr * 0.4, shA.z + 0.26 + pl * 0.2); hB.set(shB.x - 0.14, shB.y - 0.44 + cr * 0.4, shB.z + 0.26 + pr * 0.2);
      hA.y += pl * 0.08; hB.y += pr * 0.08;
      // pole directions (from the grip toward the tip)
      dA.set(0.14, -0.78, -0.62).normalize(); dB.set(-0.14, -0.78, -0.62).normalize();
      if (pl > 0) { tA.set(0.38, 0.02, 0.62).sub(hA).normalize(); dA.lerp(tA, pl).normalize(); }
      if (pr > 0) { tB.set(-0.38, 0.02, 0.62).sub(hB).normalize(); dB.lerp(tB, pr).normalize(); }
      if (tuck > 0) {
        tmp.set(0.13, pel.y + 0.2, pel.z + 0.5); tmp2.set(-0.13, pel.y + 0.2, pel.z + 0.5);
        lerpV(hA, hA, tmp, tuck); lerpV(hB, hB, tmp2, tuck);
        dA.lerp(tA.set(0.12, 0.12, -1).normalize(), tuck).normalize(); dB.lerp(tB.set(-0.12, 0.12, -1).normalize(), tuck).normalize();
      }
      if (grab > 0) {
        // [grabbing hand is A?, ski to grab (A/B), point on that ski]
        const G4 = [[false, skiB, [-0.06, 0.08, 0.02]], [true, skiB, [0.0, 0.07, 0.34]], [false, skiA, [0.0, 0.07, 0.55]], [true, skiA, [0.02, 0.08, -0.55]]][gs];
        tmp.set(G4[2][0], G4[2][1], G4[2][2]).applyMatrix4(G4[1].matrix);
        const gA = G4[0];
        const fsh = gA ? shB : shA, sx = gA ? -1 : 1;
        tmp2.set(fsh.x + sx * 0.42, fsh.y + 0.3, fsh.z - 0.08);
        if (gA) { lerpV(hA, hA, tmp, grab); lerpV(hB, hB, tmp2, grab); dA.lerp(tA.set(0.5, -0.7, -0.5).normalize(), grab).normalize(); dB.lerp(tB.set(-0.75, 0.35, -0.55).normalize(), grab).normalize(); }
        else { lerpV(hB, hB, tmp, grab); lerpV(hA, hA, tmp2, grab); dB.lerp(tB.set(-0.5, -0.7, -0.5).normalize(), grab).normalize(); dA.lerp(tA.set(0.75, 0.35, -0.55).normalize(), grab).normalize(); }
      }
    } else {
      // ---- sled. Sit upright (default), lie head-first (tuck), air poses via grabStyle.
      const sup = gs === 1 ? grab : 0, kick = gs === 2 ? grab : 0, twk = gs === 3 ? grab : 0, nh = gs === 0 ? grab : 0;
      const prone = Math.max(tuck, sup);
      sled.position.set(0, twk * 0.25 + flail * 0.05, sup * 0.3);
      sled.rotation.set(-twk * 0.25 + Math.sin(t * 8) * 0.15 * flail - sup * 0.08, twk * 0.25, twk * 0.95 + Math.cos(t * 7) * 0.15 * flail + lean * 0.1);
      sled.updateMatrix();
      const pitchSit = 0.22 + crouch * 0.42 - nh * 0.25 - wipe * 0.3, pitchProne = 1.48;
      const pitch = pitchSit + (pitchProne - pitchSit) * prone;
      pel.set(lean * 0.04, 0.42 - crouch * 0.03, -0.14);
      lerpV(pel, pel, tmp.set(0, 0.52 + sup * 0.35, -0.42 - sup * 0.45), prone);
      if (twk > 0) { tmp.set(0, 0.3, -0.24).applyMatrix4(sled.matrix); tmp.y += 0.12; lerpV(pel, pel, tmp, twk); }
      torso.position.copy(pel);
      torso.rotation.set(pitch, Math.sin(t * 9) * 0.2 * flail, -lean * 0.3 + kick * 0.25 - twk * 0.35);
      head.rotation.set(-pitch * (0.7 + 0.18 * prone) + wipe * 0.3, Math.sin(t * 9) * 0.4 * flail, lean * 0.15);
      shoulders();
      hipA.set(0.1, -0.05, 0).add(pel); hipB.set(-0.1, -0.05, 0).add(pel);
      fA.set(0.17, 0.33, 0.52).applyMatrix4(sled.matrix); fB.set(-0.17, 0.33, 0.52).applyMatrix4(sled.matrix);
      if (prone > 0) { tmp.set(0.17, 0.4 + sup * 0.55, -1.25 - sup * 0.4); tmp2.set(-0.17, 0.4 + sup * 0.55, -1.25 - sup * 0.4); lerpV(fA, fA, tmp, prone); lerpV(fB, fB, tmp2, prone); }
      if (kick > 0) { tmp.set(0.85, 0.62, 0.25); lerpV(fA, fA, tmp, kick); }
      if (flail > 0) { tmp.set(0.3 + Math.sin(t * 11) * 0.2, 0.55 + Math.cos(t * 11) * 0.25, 0.4); lerpV(fA, fA, tmp, flail); tmp.set(-0.3, 0.6 + Math.sin(t * 13) * 0.25, 0.2); lerpV(fB, fB, tmp, flail); }
      const kp = 1 - 2 * prone;
      limb(L.thA, L.shA, hipA, fA, LIMB.th, LIMB.sh, pole.set(0.35, kp, 0.25 * kp));
      limb(L.thB, L.shB, hipB, fB, LIMB.th, LIMB.sh, pole.set(-0.35, kp, 0.25 * kp));
      // hands on the T-bar grips
      hA.set(0.24, 0.5, 0.38).applyMatrix4(sled.matrix); hB.set(-0.24, 0.5, 0.38).applyMatrix4(sled.matrix);
      if (lean !== 0) { const s = Math.abs(lean); if (lean > 0) { hB.z -= 0.08 * s; hB.y -= 0.04 * s; } else { hA.z -= 0.08 * s; hA.y -= 0.04 * s; } }
      if (nh > 0) { tmp.set(shA.x + 0.38, shA.y + 0.5, shA.z + 0.1); tmp2.set(shB.x - 0.38, shB.y + 0.5, shB.z + 0.1); lerpV(hA, hA, tmp, nh); lerpV(hB, hB, tmp2, nh); }
      if (kick > 0) { tmp2.set(shB.x - 0.3, shB.y + 0.5, shB.z); lerpV(hB, hB, tmp2, kick); }
    }
    if (p.armK > 0.01) { // v10 two-finger trick arms: 0 wide T, 1 overhead (superman), 2 windmill (one up, one down), 3 hugged in
      const ak = clamp01(p.armK), as = (p.arm | 0) & 3, bd = kind === 'board';
      const O = [[0.6, 0.1, 0.6, 0.1], [0.22, 0.62, 0.22, 0.62], [0.3, 0.58, 0.3, -0.5], [-0.06, -0.3, -0.06, -0.3]][as], fw = as === 3 ? 0.26 : 0.04;
      if (bd) { tmp.set(shA.x + fw, shA.y + O[1], shA.z - O[0]); tmp2.set(shB.x + fw, shB.y + O[3], shB.z + O[2]); }
      else { tmp.set(shA.x + O[0], shA.y + O[1], shA.z + fw); tmp2.set(shB.x - O[2], shB.y + O[3], shB.z + fw); }
      const gk = ak * (1 - grab); lerpV(hA, hA, tmp, gk); lerpV(hB, hB, tmp2, gk);
    }
    if (flail > 0) {
      const w = t * 13, side = kind === 'board';
      tmp.set(shA.x + Math.cos(w) * 0.1, shA.y + Math.sin(w) * 0.45, shA.z + (side ? -Math.cos(w) * 0.45 : 0)); if (!side) tmp.x += 0.45 * Math.abs(Math.cos(w));
      tmp2.set(shB.x - Math.cos(w + 2) * 0.1, shB.y + Math.sin(w + PI) * 0.45, shB.z + (side ? Math.cos(w + PI) * 0.45 : 0)); if (!side) tmp2.x -= 0.45 * Math.abs(Math.cos(w + PI));
      lerpV(hA, hA, tmp, flail); lerpV(hB, hB, tmp2, flail);
    }
    if (wipe > 0) {
      const tw = Math.sin(t * 17) * 0.08;
      if (kind === 'board') { tmp.set(shA.x - 0.1, shA.y + 0.1 + tw, shA.z - 0.55); tmp2.set(shB.x - 0.1, shB.y + 0.1 - tw, shB.z + 0.55); }
      else { tmp.set(shA.x + 0.55, shA.y + 0.1 + tw, shA.z); tmp2.set(shB.x - 0.55, shB.y + 0.1 - tw, shB.z); }
      lerpV(hA, hA, tmp, wipe); lerpV(hB, hB, tmp2, wipe);
    }
    if (kind === 'board') {
      limb(L.uaA, L.faA, shA, hA, LIMB.ua, LIMB.fa, pole.set(-0.5, -0.6, -0.6));
      limb(L.uaB, L.faB, shB, hB, LIMB.ua, LIMB.fa, pole.set(-0.5, -0.6, 0.6));
    } else {
      limb(L.uaA, L.faA, shA, hA, LIMB.ua, LIMB.fa, pole.set(1, -0.5, -0.45));
      limb(L.uaB, L.faB, shB, hB, LIMB.ua, LIMB.fa, pole.set(-1, -0.5, -0.45));
    }
    if (flap) {   // v9: flap motion: streams back with speed poses, flutters, swings with lean
      const a = fl.amp, fsp = 0.35 + crouch * 0.3 + tuck * 0.6 + grab * 0.3 + flail * 0.4;
      const fx = Math.sin(t * 13 + ci) * 0.05 + Math.sin(t * 7.1) * 0.04 + Math.sin(t * 21) * 0.08 * flail;
      if (fl.type === 'tail') flap.rotation.set(-0.1 + (kind === 'sled' ? 0.75 * (1 - tuck) : tuck * 0.25) + Math.sin(t * 2.3) * 0.06 + flail * 0.3, (Math.sin(t * 3.1) * 0.22 - lean * 0.45) * a, Math.sin(t * 2.7) * 0.08);
      else if (fl.type === 'flag') flap.rotation.set(0, Math.sin(t * 6.3) * 0.22 + Math.sin(t * 11) * 0.06 - lean * 0.2, 0);
      else if (fl.type === 'coat') flap.rotation.set(fsp * 0.7 + fx * 0.5, 0, Math.sin(t * 4) * 0.05 + lean * 0.1);
      else if (fl.type === 'scarf') flap.rotation.set(fsp * 0.6 - 0.1 + fx * 2.2 * a, Math.sin(t * 5.3) * 0.25 * a - lean * 0.3, Math.sin(t * 8.1) * 0.1);
      else flap.rotation.set((kind === 'sled' ? 0.25 : 0) + fsp * 0.75 + fx, Math.sin(t * 3.3) * 0.05 - lean * 0.12, Math.sin(t * 4.7) * 0.04 + lean * 0.12);
    }
    if (kind === 'ski') {
      // poles hang from the actual hand position (end of the forearm), swing with flail / wipe
      if (flail > 0) { dA.lerp(tA.set(Math.sin(t * 13) * 0.6 + 0.3, Math.cos(t * 13), -0.3).normalize(), flail).normalize(); dB.lerp(tB.set(-Math.sin(t * 11) * 0.6 - 0.3, -Math.cos(t * 11), -0.3).normalize(), flail).normalize(); }
      if (wipe > 0) { dA.lerp(tA.set(1, 0.2, -0.3).normalize(), wipe).normalize(); dB.lerp(tB.set(-1, 0.2, 0.3).normalize(), wipe).normalize(); }
      L.faA.updateMatrix(); L.faB.updateMatrix();
      tmp.set(0, LIMB.fa + 0.03, 0).applyMatrix4(L.faA.matrix); tmp2.copy(tmp).addScaledVector(dA, POLE_L); placeSeg(poleA, tmp, tmp2);
      tmp.set(0, LIMB.fa + 0.03, 0).applyMatrix4(L.faB.matrix); tmp2.copy(tmp).addScaledVector(dB, POLE_L); placeSeg(poleB, tmp, tmp2);
    }
  }
  setPose({ t: 0 });
  return { root, setPose, shadow, kind, character: ci, info: ch, head, torso, parts: { board, skiA, skiB, poleA, poleB, sled, rig, flap } };
}

/* ------------------------------------------------------------------ public API */
window.ART = {
  palette: PAL,
  init, resize, render, update, setSpeedFx, surfaceColor, build, makeRider, puff,
  // v5 juice
  spray, trail, track,
  // v5 night mode
  setNight, setLights,
  get isNight() { return st.night; },
  setShadowFocus,
  terrainMaterial: terrainMat,
  characters: CHARS.map((c, i) => ({ name: c.name, blurb: c.blurb, stats: c.stats, pref: c.pref, player: i < PLAYER_COUNT, colors: { jacket: c.jacket, pants: c.pants, accent: c.gear[0] } })),
  rideKinds: ['board', 'ski', 'sled'],
  playerCount: PLAYER_COUNT,
  types: Object.keys(DEFS).filter(k => k[0] !== '_'),
  materials: { prop: propMat, foliage: foliageMat, glow: glowMat, crowd: crowdMat, rider: riderMat, terrain: terrainMat },
  glowMaterial,                           // glowMaterial(colorHex) -> night-switching emissive material for plain geometry
  toon,                                   // toon(colorHex) -> shared cel material for plain geometry
  textTexture: textTex,                   // textTexture(str, style) -> CanvasTexture (hand-lettered)
  sunDir: SUN_DIR,
  setQuality,
  get quality() { return st.quality; },
  detail: detailTex, gov: GOV, setGov,
  setLineWidth(px) { if (st.postMat) st.postMat.uniforms.uThick.value = px; },
  setFog,
  get time() { return st.time; },
  get stats() { return st.stats; },   // v8: draw calls / triangles of the last colour pass
};
})();
