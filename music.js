// music.js — Peak Tour soundtrack. Original, fully synthesised (WebAudio only, no files, no network).
// Skate-punk / pop-punk / big-beat / electro-rock in the spirit of an arcade snowboard game.
// window.MUSIC: init, ctx, play(trackId), setIntensity(k), setAir(on), hit(kind, amt), setNight(on), setVolume(v),
//               pause(), resume(), stop(), tracks, current, onTrack, _renderOffline(trackId, seconds, opts)
(() => {
'use strict';
// All sample synthesis lives in DSP() so it can run in a Web Worker (its source is reused as the worker script).
function DSP() {
'use strict';
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
const mtof = m => 440 * Math.pow(2, (m - 69) / 12);
const TAU = Math.PI * 2;
function RNG(seed) { let s = (seed >>> 0) || 0x9e3779b9; return () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s / 4294967296; }; }

// ------------------------------------------------------------------ JS DSP used to pre-render samples once
function BQ(type, f, q, db, sr) {
  const w = TAU * Math.min(f, sr * 0.45) / sr, cw = Math.cos(w), sw = Math.sin(w), al = sw / (2 * q), A = Math.pow(10, (db || 0) / 40);
  let b0, b1, b2, a0, a1, a2;
  if (type === 'lp') { b0 = (1 - cw) / 2; b1 = 1 - cw; b2 = b0; a0 = 1 + al; a1 = -2 * cw; a2 = 1 - al; }
  else if (type === 'hp') { b0 = (1 + cw) / 2; b1 = -(1 + cw); b2 = b0; a0 = 1 + al; a1 = -2 * cw; a2 = 1 - al; }
  else if (type === 'bp') { b0 = al; b1 = 0; b2 = -al; a0 = 1 + al; a1 = -2 * cw; a2 = 1 - al; }
  else { b0 = 1 + al * A; b1 = -2 * cw; b2 = 1 - al * A; a0 = 1 + al / A; a1 = -2 * cw; a2 = 1 - al / A; }
  b0 /= a0; b1 /= a0; b2 /= a0; a1 /= a0; a2 /= a0;
  let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
  return x => { const y = b0 * x + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2; x2 = x1; x1 = x; y2 = y1; y1 = y; return y; };
}
class SVF { // TPT state-variable filter (cheap per-sample modulation)
  constructor() { this.i1 = 0; this.i2 = 0; this.k = 1; this.a1 = 1; this.a2 = 0; this.a3 = 0; this.bp = 0; }
  set(fc, q, sr) { const g = Math.tan(Math.PI * Math.min(fc, sr * 0.45) / sr); this.k = 1 / q; this.a1 = 1 / (1 + g * (g + this.k)); this.a2 = g * this.a1; this.a3 = g * this.a2; }
  run(x) { const v3 = x - this.i2, v1 = this.a1 * this.i1 + this.a2 * v3, v2 = this.i2 + this.a2 * this.i1 + this.a3 * v3; this.i1 = 2 * v1 - this.i1; this.i2 = 2 * v2 - this.i2; this.bp = v1 * this.k; return v2; }
}
function blep(t, dt) { if (t < dt) { t /= dt; return t + t - t * t - 1; } if (t > 1 - dt) { t = (t - 1) / dt; return t * t + t + t + 1; } return 0; }
const R = 44100; // internal synthesis rate; melodic instruments are decimated to 22050 for memory
function decim(src, g) { const n = src.length >> 1, o = new Float32Array(n); for (let i = 0; i < n; i++) o[i] = (src[2 * i] + src[2 * i + 1]) * 0.5 * g; return o; }
function fadeEnd(y, sr, sec) { const n = Math.min(y.length, Math.floor(sr * sec)); for (let i = 0; i < n; i++) y[y.length - 1 - i] *= i / n; }

// distorted power chord (root+5th+octave, 2 detuned saws each, double-tracked L/R), open or palm-muted
function sat(x) { if (x > 3) return 1; if (x < -3) return -1; const x2 = x * x; return x * (27 + x2) / (27 + 9 * x2); } // fast tanh
function renderGtr(midi, mute) {
  const dur = mute ? 0.3 : 1.6, n = Math.floor(dur * R), chans = [];
  const rnd = RNG(midi * 977 + (mute ? 13 : 7));
  for (let ch = 0; ch < 2; ch++) {
    const P = new Float64Array(6), F = new Float64Array(6), A = new Float64Array(6), notes = [midi, midi + 7, midi + 12], amps = [1, 0.8, 0.55];
    for (let i = 0; i < 3; i++) for (let j = 0; j < 2; j++) { const c = (j ? 1 : -1) * (3 + ch * 2.5 + rnd() * 3), k = i * 2 + j; P[k] = rnd(); F[k] = mtof(notes[i]) * Math.pow(2, c / 1200) / R; A[k] = amps[i] * 0.22; }
    const pre = BQ('hp', 140, 0.7, 0, R), pre2 = mute ? BQ('lp', 1200, 0.8, 0, R) : BQ('peak', 900, 0.8, 4, R);
    const c1 = BQ('lp', 6500, 0.75, 0, R), c3 = BQ('peak', 2400, 1, 4, R), c4 = BQ('hp', 90, 0.7, 0, R), mud = BQ('peak', 320, 1.2, -4, R), body = mute ? BQ('peak', 130, 1, 5, R) : (x => x);
    const drive = mute ? 12 : 15, bias = 0.12, tb = sat(bias), y = new Float32Array(n);
    const kb = Math.exp(-1 / (0.025 * R)), k1 = Math.exp(-1 / (0.05 * R)), k2 = Math.exp(-1 / (0.012 * R)), k3 = Math.exp(-1 / (0.2 * R)), k4 = Math.exp(-1 / (3 * R)), k5 = Math.exp(-1 / (0.004 * R)), k6 = Math.exp(-1 / (0.11 * R));
    let eb = 0.006, e1 = 0.85, e2 = 0.15, e3 = 0.45, e4 = 1, e5 = 0.25, e6 = 1;
    for (let s = 0; s < n; s++) {
      const bend = 1 + eb; eb *= kb;
      let x = 0;
      for (let k = 0; k < 6; k++) { const dt = F[k] * bend; let p = P[k]; x += A[k] * (2 * p - 1 - blep(p, dt)); p += dt; if (p >= 1) p -= 1; P[k] = p; }
      let env;
      if (mute) { env = e1 + e2; e1 *= k1; e2 *= k2; } else { env = (0.55 + e3) * e4; e3 *= k3; e4 *= k4; }
      x = x * env * (s < 66 ? s / 66 : 1) + (rnd() * 2 - 1) * e5; e5 *= k5;
      x = pre2(pre(x));
      let v = sat(drive * x + bias) - tb;
      v = c4(body(mud(c3(c1(v)))));
      if (mute) { v *= e6; e6 *= k6; }
      y[s] = v * 0.42;
    }
    fadeEnd(y, R, 0.02);
    chans.push(y);
  }
  return { ch: chans, sr: R };
}
// gritty pick bass / reese bass, with clean sub
function renderBass(midi, voice) {
  const reese = voice === 'reese', dur = reese ? 1.4 : 1.0, n = Math.floor(dur * R), y = new Float32Array(n), f = mtof(midi), flt = new SVF(), rnd = RNG(midi * 31 + 5);
  let p1 = 0, p2 = 0.37, ph = 0;
  for (let s = 0; s < n; s++) {
    const t = s / R;
    if ((s & 15) === 0) flt.set(reese ? 520 + 900 * Math.exp(-t / 0.25) : 280 + 2400 * Math.exp(-t / 0.05), reese ? 1.4 : 1.2, R);
    let x;
    if (reese) { const d1 = f * 1.0075 / R, d2 = f * 0.9925 / R; x = (2 * p1 - 1 - blep(p1, d1)) + (2 * p2 - 1 - blep(p2, d2)); x *= 0.5; p1 += d1; if (p1 >= 1) p1 -= 1; p2 += d2; if (p2 >= 1) p2 -= 1; }
    else { const d1 = f / R; x = 0.7 * (2 * p1 - 1 - blep(p1, d1)) + 0.3 * ((p1 < 0.5 ? 1 : -1) + blep(p1, d1) - blep((p1 + 0.5) % 1, d1)); p1 += d1; if (p1 >= 1) p1 -= 1; x += (rnd() * 2 - 1) * 0.4 * Math.exp(-t / 0.003); }
    const lp = flt.run(x);
    const env = Math.min(1, t / 0.003) * Math.exp(-t / (reese ? 2.5 : 1.3));
    const sub = Math.sin(ph) * (reese ? 0.26 : 0.38); ph += TAU * f / R;
    y[s] = (Math.tanh(lp * 2.6) * 0.5 + sub) * env;
  }
  fadeEnd(y, R, 0.02);
  return { ch: [decim(y, 0.9)], sr: R / 2 };
}
// lead voices: 'gtr' (distorted lead guitar), 'saw' (supersaw), 'square', 'acid', 'pluck'
function renderLead(voice, midi) {
  const dur = voice === 'acid' ? 0.8 : voice === 'pluck' ? 0.9 : 2.0, n = Math.floor(dur * R), f = mtof(midi), rnd = RNG(midi * 71 + voice.length);
  const cfg = { saw: [[-15, -0.8], [-7, -0.4], [0, 0], [7, 0.4], [15, 0.8]], gtr: [[-5, -0.5], [5, 0.5]], square: [[-4, -0.4], [4, 0.4]], acid: [[0, 0]], pluck: [[-6, -0.5], [6, 0.5]] }[voice];
  const osc = cfg.map(([c, pan]) => ({ p: rnd(), f: f * Math.pow(2, c / 1200), gl: Math.cos((pan + 1) * Math.PI / 4), gr: Math.sin((pan + 1) * Math.PI / 4) }));
  const L = new Float32Array(n), Rr = new Float32Array(n);
  const fl = [new SVF(), new SVF()];
  const gtrF = voice === 'gtr' ? [0, 1].map(() => ({ pre: BQ('lp', 2400, 0.7, 0, R), c1: BQ('lp', 3600, 0.7, 0, R), c2: BQ('lp', 4200, 0.7, 0, R), pk: BQ('peak', 1300, 1, 4, R), hp: BQ('hp', 150, 0.7, 0, R) })) : null;
  const vibOn = voice === 'saw' || voice === 'gtr' || voice === 'square';
  const norm = 1 / Math.sqrt(osc.length);
  for (let s = 0; s < n; s++) {
    const t = s / R;
    const vib = vibOn ? 1 + (t < 0.22 ? 0 : Math.min(1, (t - 0.22) / 0.3)) * 0.008 * Math.sin(TAU * 5.6 * t) : 1;
    let a = 0, b = 0;
    for (let k = 0; k < osc.length; k++) {
      const o = osc[k], dt = o.f * vib / R; let p = o.p, v;
      if (voice === 'square') v = 0.7 * ((p < 0.5 ? 1 : -1) + blep(p, dt) - blep((p + 0.5) % 1, dt)) + 0.3 * (2 * p - 1 - blep(p, dt));
      else v = 2 * p - 1 - blep(p, dt);
      p += dt; if (p >= 1) p -= 1; o.p = p;
      a += v * o.gl; b += v * o.gr;
    }
    a *= norm; b *= norm;
    if ((s & 15) === 0) {
      let fc = 3000, q = 0.8;
      if (voice === 'saw') fc = 1600 + 5000 * Math.exp(-t / 0.3);
      else if (voice === 'acid') { fc = 220 + 3400 * Math.exp(-t / 0.1); q = 7; }
      else if (voice === 'pluck') fc = 500 + 3500 * Math.exp(-t / 0.06);
      else if (voice === 'square') fc = 3800;
      else fc = 9000;
      fl[0].set(fc, q, R); fl[1].set(fc, q, R);
    }
    let env;
    if (voice === 'gtr') {
      for (let c = 0; c < 2; c++) {
        const g = gtrF[c]; let x = c ? b : a;
        x = g.pre(x) * Math.min(1, t / 0.002);
        x = Math.tanh(16 * x * 0.35 + 0.1) - 0.0997;
        x = g.hp(g.pk(g.c2(g.c1(x))));
        if (c) b = x; else a = x;
      }
      env = 1;
    } else {
      a = fl[0].run(a); b = fl[1].run(b);
      if (voice === 'acid') { a = Math.tanh(a * 2.5) * 0.7; b = a; }
      env = voice === 'saw' ? Math.min(1, t / 0.006) * (0.85 + 0.15 * Math.exp(-t / 0.1)) :
        voice === 'square' ? Math.min(1, t / 0.004) * 0.9 :
        voice === 'acid' ? Math.min(1, t / 0.003) * Math.exp(-t / 0.5) : Math.min(1, t / 0.002) * Math.exp(-t / 0.3);
    }
    L[s] = a * env; Rr[s] = b * env;
  }
  fadeEnd(L, R, 0.015); fadeEnd(Rr, R, 0.015);
  const g = { saw: 0.9, gtr: 0.8, square: 0.7, acid: 1, pluck: 1.1 }[voice];
  return { ch: [decim(L, g), decim(Rr, g)], sr: R / 2 };
}
// gang shout "hey!" — 7 buzzy voices through "eh" formants with an aspirated "h"
function renderHey() {
  const dur = 0.48, n = Math.floor(dur * R), L = new Float32Array(n), Rr = new Float32Array(n), rnd = RNG(4242);
  for (let i = 0; i < 7; i++) {
    const f0 = 140 * Math.pow(2, i * 0.11 + rnd() * 0.06), pan = (i / 6) * 1.6 - 0.8, gl = Math.cos((pan + 1) * Math.PI / 4), gr = Math.sin((pan + 1) * Math.PI / 4);
    const del = Math.floor(rnd() * 0.014 * R);
    const F = [[600 + rnd() * 60, 5, 1], [1750 + rnd() * 120, 9, 0.75], [2550 + rnd() * 150, 11, 0.4], [3400, 12, 0.18]].map(([fc, q, g]) => { const s = new SVF(); s.set(fc, q, R); return [s, g]; });
    let p = rnd();
    for (let s = 0; s + del < n; s++) {
      const t = s / R;
      const asp = t < 0.07 ? (rnd() * 2 - 1) * 0.6 * Math.min(1, t / 0.02) * (1 - t / 0.07) : 0;
      const vo = t < 0.035 ? 0 : Math.min(1, (t - 0.035) / 0.02) * (t < 0.24 ? 1 : Math.exp(-(t - 0.24) / 0.05));
      const f = f0 * (1 + 0.09 * Math.sin(clamp((t - 0.035) / 0.3, 0, 1) * Math.PI) - 0.12 * Math.max(0, t - 0.22) / 0.2);
      const dt = f / R; const saw = 2 * p - 1 - blep(p, dt); p += dt; if (p >= 1) p -= 1;
      const src = saw * vo * 0.8 + asp;
      let y = 0; for (const [sv, g] of F) { sv.run(src); y += sv.bp * g; }
      L[s + del] += y * gl; Rr[s + del] += y * gr;
    }
  }
  let pk = 0; for (let s = 0; s < n; s++) { L[s] = Math.tanh(L[s] * 0.9); Rr[s] = Math.tanh(Rr[s] * 0.9); pk = Math.max(pk, Math.abs(L[s]), Math.abs(Rr[s])); }
  const g = 0.9 / (pk || 1); for (let s = 0; s < n; s++) { L[s] *= g; Rr[s] *= g; }
  fadeEnd(L, R, 0.02); fadeEnd(Rr, R, 0.02);
  return { ch: [L, Rr], sr: R };
}
// drum kit: 'rock' (punk kit) or 'break' (lo-fi breakbeat kit)
function renderKit(kind) {
  const rnd = RNG(kind === 'rock' ? 101 : 202), brk = kind === 'break', K = {};
  const mono = (dur, fn) => { const n = Math.floor(dur * R), y = new Float32Array(n); for (let s = 0; s < n; s++) y[s] = fn(s / R, s); fadeEnd(y, R, 0.01); return { ch: [y], sr: R }; };
  { let ph = 0; const hp = BQ('hp', 2000, 0.7, 0, R);
    K.kick = mono(brk ? 0.42 : 0.38, t => { const f = (brk ? 48 : 52) + (brk ? 110 : 140) * Math.exp(-t / (brk ? 0.03 : 0.028)); ph += TAU * f / R;
      const body = Math.sin(ph) * Math.exp(-t / (brk ? 0.16 : 0.15)) * Math.min(1, t / 0.0005);
      const click = hp(rnd() * 2 - 1) * Math.exp(-t / 0.0018) * (brk ? 0.35 : 0.6);
      return Math.tanh((body + click) * (brk ? 2.2 : 1.7)) * 0.95; }); }
  { let p1 = 0, p2 = 0; const hp = BQ('hp', brk ? 1500 : 1100, 0.7, 0, R), lp = BQ('lp', brk ? 7000 : 10000, 0.7, 0, R); let hold = 0;
    K.snare = mono(brk ? 0.28 : 0.34, (t, s) => { p1 += TAU * (brk ? 215 : 185) / R; p2 += TAU * (brk ? 360 : 330) / R;
      const tone = Math.sin(p1) * Math.exp(-t / 0.055) * 0.7 + Math.sin(p2) * Math.exp(-t / 0.035) * 0.35;
      const nz = lp(hp(rnd() * 2 - 1)) * (Math.exp(-t / (brk ? 0.08 : 0.12)) * 0.9 + Math.exp(-t / 0.008) * 0.6);
      let y = Math.tanh((tone + nz * 1.3) * 1.8) * 0.9;
      if (brk) { if ((s & 1) === 0) hold = Math.round(y * 40) / 40; y = hold; }
      return y; }); }
  { const metal = [205.3, 304.4, 369.6, 522.7, 540, 800].map(f => ({ f: f * 1.7, p: rnd() }));
    const mk = (dur, tau, hpF) => { const hp = BQ('hp', hpF, 0.7, 0, R), bp = BQ('bp', 9500, 1.2, 0, R);
      return mono(dur, t => { let m = 0; for (const o of metal) { o.p += o.f / R; if (o.p >= 1) o.p -= 1; m += o.p < 0.5 ? 1 : -1; }
        return (hp(rnd() * 2 - 1) * 0.7 + bp(m * 0.12)) * Math.exp(-t / tau) * Math.min(1, t / 0.0006); }); };
    K.hat = mk(0.1, brk ? 0.025 : 0.032, 7000); K.ohat = mk(0.5, 0.22, 6500); }
  { const n = Math.floor(2.4 * R), chs = [];
    for (let c = 0; c < 2; c++) { const y = new Float32Array(n), hp = BQ('hp', 3200, 0.7, 0, R), lp = BQ('lp', 12000, 0.5, 0, R), pk = BQ('peak', 5200, 2, 5, R);
      const metal = [311, 487, 603, 829, 1103, 1471].map(f => ({ f: f * (1 + c * 0.013), p: rnd() }));
      for (let s = 0; s < n; s++) { const t = s / R; let m = 0; for (const o of metal) { o.p += o.f / R; if (o.p >= 1) o.p -= 1; m += o.p < 0.5 ? 1 : -1; }
        y[s] = pk(lp(hp((rnd() * 2 - 1) * 0.8 + m * 0.07))) * (0.75 * Math.exp(-t / 0.7) + 0.5 * Math.exp(-t / 0.05)) * Math.min(1, t / 0.001); }
      fadeEnd(y, R, 0.05); chs.push(y); }
    K.crash = { ch: chs, sr: R }; }
  [['t1', 220], ['t2', 160], ['t3', 112]].forEach(([k, f0]) => { let ph = 0; const lp = BQ('lp', 3000, 0.7, 0, R);
    K[k] = mono(0.5, t => { ph += TAU * f0 * (1 + 0.5 * Math.exp(-t / 0.03)) / R; return Math.tanh((Math.sin(ph) * Math.exp(-t / 0.22) + lp(rnd() * 2 - 1) * 0.25 * Math.exp(-t / 0.02)) * 1.6) * 0.85; }); });
  { const bp = BQ('bp', 1150, 1.4, 0, R), hp = BQ('hp', 600, 0.7, 0, R);
    K.clap = mono(0.35, t => { let e = 0; for (const ti of [0, 0.011, 0.022]) if (t >= ti) e += Math.exp(-(t - ti) / 0.006); if (t >= 0.03) e += 0.7 * Math.exp(-(t - 0.03) / 0.11);
      return Math.tanh(hp(bp(rnd() * 2 - 1)) * e * 3.5) * 0.9; }); }
  return K;
}
function renderBoom() { let ph = 0; const lp = BQ('lp', 400, 0.7, 0, R), rnd = RNG(9); const n = Math.floor(1.4 * R), y = new Float32Array(n);
  for (let s = 0; s < n; s++) { const t = s / R; ph += TAU * (34 + 45 * Math.exp(-t / 0.22)) / R; y[s] = Math.tanh((Math.sin(ph) * Math.exp(-t / 0.55) + lp(rnd() * 2 - 1) * Math.exp(-t / 0.05) * 0.8) * 1.4) * 0.9; }
  fadeEnd(y, R, 0.05); return { ch: [y], sr: R }; }
// DJ backspin: a chunk of "record" (chord + beat in the song's key) dragged backwards fast
function renderSpin(gtr, kit) {
  const cn = Math.floor(1.0 * R), chunk = new Float32Array(cn), gL = gtr.ch[0], gR = gtr.ch[1];
  for (let s = 0; s < cn; s++) chunk[s] = s < gL.length ? (gL[s] + gR[s]) * 0.35 : 0;
  const add = (b, at, g) => { const d = b.ch[0], o = Math.floor(at * R); for (let s = 0; s < d.length && s + o < cn; s++) chunk[s + o] += d[s] * g; };
  add(kit.kick, 0, 0.8); add(kit.snare, 0.25, 0.6); add(kit.kick, 0.5, 0.8); add(kit.snare, 0.75, 0.6);
  for (let k = 0; k < 8; k++) add(kit.hat, k * 0.125, 0.3);
  const dur = 0.62, n = Math.floor(dur * R), L = new Float32Array(n), Rr = new Float32Array(n), rnd = RNG(77), hp = BQ('hp', 2500, 0.7, 0, R);
  let pos = (cn - 2) / R;
  for (let s = 0; s < n; s++) {
    const t = s / R, v = -2.55 * Math.sin(Math.PI * t / dur); pos = Math.max(0, pos + v / R);
    const fi = pos * R, i0 = Math.floor(fi), fr = fi - i0, a = chunk[i0] || 0, b = chunk[i0 + 1] || 0;
    const sv = (a + (b - a) * fr) * (0.4 + 0.6 * Math.abs(v) / 2.55) + hp(rnd() * 2 - 1) * 0.05 * Math.abs(v) / 2.55;
    L[s] = sv; Rr[s] = sv * 0.95;
  }
  fadeEnd(L, R, 0.06); fadeEnd(Rr, R, 0.06);
  return { ch: [L, Rr], sr: R };
}
function renderIR(sr) { const n = Math.floor(1.9 * sr), rnd = RNG(55), chs = [];
  for (let c = 0; c < 2; c++) { const y = new Float32Array(n); let lpS = 0; const pd = Math.floor(0.012 * sr);
    for (let s = pd; s < n; s++) { const t = (s - pd) / sr, a = 0.25 + 0.7 * Math.min(1, t / 1.2); lpS += (rnd() * 2 - 1 - lpS) * (1 - a); y[s] = lpS * Math.exp(-t / 0.3); }
    chs.push(y); }
  return { ch: chs, sr }; }
function noiseData(sec) { const n = Math.floor(sec * R), rnd = RNG(3), a = new Float32Array(n), b = new Float32Array(n); for (let i = 0; i < n; i++) { a[i] = rnd() * 2 - 1; b[i] = rnd() * 2 - 1; } return { ch: [a, b], sr: R }; }

let rawRock = null;
function run(j) {
  switch (j[0]) {
    case 'g': return renderGtr(j[1], j[2] === 'm');
    case 'b': return renderBass(j[1], j[2]);
    case 'l': return renderLead(j[2], j[1]);
    case 'hey': return renderHey();
    case 'boom': return renderBoom();
    case 'noise': return noiseData(2);
    case 'ir': return renderIR(j[1]);
    case 'kit': { const k = renderKit(j[1]); if (j[1] === 'rock') rawRock = k; return { parts: k }; }
    case 'spin': return renderSpin(renderGtr(j[1], false), rawRock || (rawRock = renderKit('rock')));
  }
  return null;
}
return { run, clamp, mtof, RNG, renderGtr, renderBass, renderLead, renderHey, renderKit, renderBoom };
}
const D = DSP(), { clamp, mtof, RNG } = D;
const sm = (a, b, x) => { x = clamp((x - a) / (b - a), 0, 1); return x * x * (3 - 2 * x); };
const SC = { minor: [0, 2, 3, 5, 7, 8, 10], major: [0, 2, 4, 5, 7, 9, 11], dorian: [0, 2, 3, 5, 7, 9, 10], mixo: [0, 2, 4, 5, 7, 9, 10], phryg: [0, 1, 3, 5, 7, 8, 10] };

// ------------------------------------------------------------------ patterns
// drum lines: x=hit v=soft g=ghost O=open hat (on h line)
const DR = {
  none: {},
  hats: { h: 'x.v.x.v.x.v.x.vO' },
  intro: { k: 'x...x...x...x...', h: 'x.x.x.x.x.x.x.x.' },
  punk: { k: 'x.......x.x.....', s: '....x.......x...', h: 'x.v.x.v.x.v.x.v.' },
  punk2: { k: 'x.....x.x.....x.', s: '....x.......x...', h: 'x.v.x.v.x.v.x.v.' },
  skank: { k: 'x...x...x...x...', s: '..x...x...x...x.', c: 'v...v...v...v...' },
  dbeat: { k: 'x..x....x..x....', s: '....x.......x...', c: 'v.v.v.v.v.v.v.v.' },
  half: { k: 'x.....x...x.....', s: '........x.......', h: 'x.x.x.x.x.x.x.xO' },
  brkhalf: { k: 'x.....x...x.....', s: '........x.......', c: 'v.......v.......' },
  break: { k: 'x.........x.....x.x.......x..x..', s: '....x..g.g..x..g....x..g.g..x...', h: 'x.x.x.x.x.x.x.O.x.x.x.x.x.x.x.x.' },
  bigbeat: { k: 'x...x...x...x...', s: '....x.......x...', cl: '....x.......x...', h: '..O...O...O...O.' },
  electro: { k: 'x.....x...x.....', s: '....x.......x...', cl: '....x.......x..g', h: 'xvxvxvxvxvxvxvxv' },
};
const FILL = {
  snare: { from: 8, s: 'xxxxxxxx', k: 'x...x...' },
  toms: { from: 8, t1: 'xx......', t2: '..xx....', t3: '....xx..', s: '......xx', k: 'x...x.x.' },
  break: { from: 12, s: 'xxxx', k: 'x...' },
  roll16: { from: 0, s: 'x.x.x.x.xxxxxxxx', k: 'x.......x...x...' },
};
// guitar: X open chord, m palm mute, - hold, . rest
const GT = { none: '', chug8: 'm.m.m.m.m.m.m.m.', gallop: 'm.mmm.mmm.mmm.mm', chugX: 'X-m.m.m.X-m.m.m.', open8: 'X-X-X-X-X-X-X-X-', sustain: 'X---------------', push: 'X-----X-----X---', stab: 'X..X..X...X.X...', stab2: 'X.....X.X...X...', offb: '..X-..X-..X-..X-' };
// bass: r root, o octave, f fifth, - hold, . rest
const BS = { none: '', 8: 'r-r-r-r-r-r-r-r-', hold: 'r---------------', oct: 'r.o.r.o.r.o.r.o.', walk: 'r-r-f-r-o-f-r-f-', bb: 'r-..r-.rr-..r-o-', sub: 'r-------r-.-r---', gallop: 'r.rrr.rrr.rrr.rr' };
const ARP = [0, 1, 2, 3, 2, 1, 2, 3];
const VAR_DR = { punk: 'punk2', punk2: 'punk', skank: 'dbeat', dbeat: 'skank' }, VAR_GT = { chug8: 'chugX', stab: 'stab2', stab2: 'stab' }; // 2nd time round
const NIGHT_GT = { open8: 'push', gallop: 'chug8', stab: 'stab2', chugX: 'chug8' }, NIGHT_LV = { saw: 'pluck', square: 'pluck' };
const H2 = '................' + '........h...h...', H1 = '............h...';

// ------------------------------------------------------------------ the songs (all original)
const SONGS = [
  { id: 'menu', ids: ['menu'], title: 'Wax On, Drop In', artist: 'Grit Fracture', bpm: 128, key: 45, scale: 'dorian', kit: 'break', swing: 0.1, lead: 'saw', leadBase: 69, bass: 'reese', fill: 'break', kMin: 0.7,
    mel: { r: ['0.0.7.0.3.0.5.6.', '0.0.7.0.a.9.7.5.'], h: ['7---7-9-b---9-7-', '6---7---4-------', 'a---a-9-a---b---', '9---7---6---4---'] },
    sec: { intro: { bars: 4, prog: [0], dr: 'break', bs: 'bb', ld: 'r', lv: 'acid', lo: -12, riser: 1, nc: 1 },
      a: { bars: 8, prog: [0, 0, 3, 6], dr: 'break', gt: 'stab', bs: 'bb', ld: 'r', lv: 'acid', lo: -12, hey: H2 },
      b: { bars: 8, prog: [0, 0, 3, 6], dr: 'bigbeat', gt: 'push', bs: 'oct', ld: 'h', hey: H2 },
      brk: { bars: 4, prog: [0, 0, 6, 6], dr: 'hats', gt: 'sustain', bs: 'hold', ld: 'r', lv: 'acid', lo: -12, riser: 1, fill: 'roll16' } },
    order: ['intro', 'a', 'b', 'a', 'b', 'brk', 'b'], loop: 1 },
  { id: 'summit', ids: ['summit'], title: 'Thin Air Riot', artist: 'The Cornice Kids', bpm: 184, key: 40, scale: 'minor', kit: 'rock', lead: 'gtr', leadBase: 64, bass: 'pick', fill: 'snare',
    mel: { c: ['4.4.4.3.4---2-0.', '1---3---6---5-3-', '2.2.2.3.4---7---', '6---5---3---1---'] },
    sec: { intro: { bars: 4, prog: [0, 0, 5, 6], dr: 'intro', gt: 'sustain', bs: 'hold', fill: 'toms', nc: 1 },
      verse: { bars: 8, prog: [0, 0, 5, 5, 2, 2, 6, 6], dr: 'punk', gt: 'chug8', bs: 8 },
      pre: { bars: 4, prog: [3, 3, 5, 6], dr: 'punk2', gt: 'push', bs: 8, riser: 1 },
      chorus: { bars: 8, prog: [0, 6, 5, 6], dr: 'skank', gt: 'open8', bs: 8, ld: 'c', hey: H2 },
      brk: { bars: 4, prog: [0, 0, 5, 6], dr: 'half', gt: 'chugX', bs: 'hold', hey: 'h.......h.......' } },
    order: ['intro', 'verse', 'pre', 'chorus', 'verse', 'pre', 'chorus', 'brk', 'chorus'], loop: 1 },
  { id: 'bowl', ids: ['bowl', 'base'], title: 'Halfpipe Heart', artist: 'Lowtide Lifties', bpm: 172, key: 50, scale: 'major', kit: 'rock', lead: 'gtr', leadBase: 62, bass: 'pick', fill: 'toms',
    mel: { c: ['2-2-2-4-7---4-2-', '1---1-2-1---6.6.', '5-5-5-7-9---7-5-', '4---3---2---1---'] },
    sec: { intro: { bars: 4, prog: [0, 4, 5, 3], dr: 'intro', gt: 'open8', bs: 8, ld: 'c', nc: 1 },
      verse: { bars: 8, prog: [0, 0, 3, 3, 0, 0, 4, 4], dr: 'punk2', gt: 'chugX', bs: 8 },
      chorus: { bars: 8, prog: [0, 4, 5, 3], dr: 'skank', gt: 'open8', bs: 'walk', ld: 'c', hey: H2 },
      brk: { bars: 4, prog: [5, 3, 0, 4], dr: 'half', gt: 'sustain', bs: 'hold', riser: 1 } },
    order: ['intro', 'verse', 'chorus', 'verse', 'chorus', 'brk', 'chorus'], loop: 1 },
  { id: 'village', ids: ['village'], title: 'Alpenglow Static', artist: 'Lodge Arcade', bpm: 132, key: 43, scale: 'dorian', kit: 'break', swing: 0.06, lead: 'square', leadBase: 67, bass: 'reese', fill: 'snare',
    mel: { h: ['7-.7-.9-a---9-7-', '6-.6-.7-6---4---', '3-.3-.4-5---4-3-', '4---1---2---4---'] },
    sec: { intro: { bars: 4, prog: [0], dr: 'hats', arp: 1, riser: 1, nc: 1 },
      a: { bars: 8, prog: [0, 3, 6, 3], dr: 'electro', gt: 'offb', bs: 'oct', arp: 1 },
      b: { bars: 8, prog: [0, 6, 3, 4], dr: 'bigbeat', gt: 'push', bs: 'oct', ld: 'h', hey: '....h.......h...' + '................' },
      brk: { bars: 4, prog: [0, 0, 6, 6], dr: 'none', gt: 'sustain', arp: 1, riser: 1, fill: 'roll16' } },
    order: ['intro', 'a', 'b', 'a', 'b', 'brk', 'b'], loop: 1 },
  { id: 'forest', ids: ['forest', 'lake'], title: 'Pine Needle Breaks', artist: 'Spruce Bruise', bpm: 124, key: 45, scale: 'minor', kit: 'break', swing: 0.12, lead: 'saw', leadBase: 69, bass: 'reese', fill: 'break',
    mel: { r: ['0.0.7.0.3.0.5.6.', '0.0.7.0.a.9.7.5.'], h: ['7---9---b---a---', '9---7---5---4---', '7---9---b---c---', 'b---a---9---7---'] },
    sec: { intro: { bars: 4, prog: [0], dr: 'break', ld: 'r', lv: 'acid', lo: -12, nc: 1 },
      a: { bars: 8, prog: [0, 0, 5, 6], dr: 'break', gt: 'stab2', bs: 'sub', ld: 'r', lv: 'acid', lo: -12 },
      b: { bars: 8, prog: [0, 5, 2, 6], dr: 'bigbeat', gt: 'sustain', bs: 'oct', ld: 'h', hey: '........h.......' },
      brk: { bars: 4, prog: [0], dr: 'hats', ld: 'r', lv: 'acid', lo: -12, riser: 1, fill: 'roll16' } },
    order: ['intro', 'a', 'b', 'a', 'b', 'brk', 'b'], loop: 1 },
  { id: 'park', ids: ['park', 'suburb'], title: 'Sticker Bomb', artist: 'Rail Slide Rebellion', bpm: 178, key: 45, scale: 'major', kit: 'rock', lead: 'gtr', leadBase: 69, bass: 'pick', fill: 'snare',
    mel: { c: ['5-5-5-3-5---7---', '6-6-6-4-6---4---', '7---4---2---4---', '2---1---0-------', '5-5-5-3-5---7---', '6-6-6-4-6---4---', '5---7---9---7---', '6---4---1---6---'] },
    sec: { intro: { bars: 2, prog: [0], dr: 'none', gt: 'chug8', nc: 1 },
      verse: { bars: 8, prog: [0, 3, 0, 4, 0, 3, 4, 4], dr: 'punk', gt: 'chug8', bs: 8 },
      chorus: { bars: 8, prog: [3, 4, 0, 0, 3, 4, 5, 4], dr: 'skank', gt: 'open8', bs: 8, ld: 'c', hey: 'h...h...........' + '................' },
      brk: { bars: 4, prog: [5, 5, 3, 4], dr: 'half', gt: 'chugX', bs: 8, hey: H1, riser: 1 } },
    order: ['intro', 'verse', 'chorus', 'verse', 'chorus', 'brk', 'chorus'], loop: 1 },
  { id: 'canyon', ids: ['canyon', 'cliffs'], title: 'Gravity Debt', artist: 'Scree Machine', bpm: 160, key: 40, scale: 'phryg', kit: 'rock', lead: 'gtr', leadBase: 64, bass: 'pick', fill: 'toms',
    mel: { c: ['7---7-6-7---4---', '5---4---2---4---', '6---6-5-6---3---', '1-------2---1---'] },
    sec: { intro: { bars: 4, prog: [0, 1, 0, 1], dr: 'brkhalf', gt: 'sustain', bs: 'hold', riser: 1, nc: 1 },
      verse: { bars: 8, prog: [0, 0, 1, 0, 0, 0, 5, 6], dr: 'dbeat', gt: 'gallop', bs: 'gallop' },
      chorus: { bars: 8, prog: [0, 5, 6, 1], dr: 'punk', gt: 'open8', bs: 8, ld: 'c', hey: 'h.......h.......' + '................' },
      brk: { bars: 8, prog: [0, 0, 1, 1, 0, 0, 6, 1], dr: 'half', gt: 'chugX', bs: 'hold', hey: H1 } },
    order: ['intro', 'verse', 'chorus', 'verse', 'chorus', 'brk', 'chorus'], loop: 1 },
  { id: 'array', ids: ['array'], title: 'Signal Jammer', artist: 'Dish Array', bpm: 136, key: 42, scale: 'minor', kit: 'break', swing: 0, lead: 'saw', leadBase: 66, bass: 'reese', fill: 'snare',
    mel: { h: ['7-7-9-7-4---2---', '4---5---4---2---', '3-3-5-3-1---0---', '1---2---4-------'] },
    sec: { intro: { bars: 4, prog: [0, 0, 5, 5], dr: 'hats', arp: 1, riser: 1, nc: 1 },
      a: { bars: 8, prog: [0, 0, 5, 5, 3, 3, 4, 4], dr: 'electro', gt: 'stab', bs: 'oct', arp: 1 },
      b: { bars: 8, prog: [0, 5, 3, 4], dr: 'bigbeat', gt: 'push', bs: 'oct', ld: 'h', hey: '................' + 'h.h.............' },
      brk: { bars: 4, prog: [0, 0, 5, 5], dr: 'none', arp: 1, riser: 1, fill: 'roll16' } },
    order: ['intro', 'a', 'b', 'a', 'b', 'brk', 'b'], loop: 1 },
  { id: 'race', ids: ['race'], title: 'Redline Descent', artist: 'The Bail Outs', bpm: 190, key: 47, scale: 'minor', kit: 'rock', lead: 'gtr', leadBase: 71, bass: 'pick', fill: 'snare', kMin: 0.6,
    mel: { c: ['4.4.4.4.7---4---', '5.5.5.5.4---2---', '2.2.2.2.4---6---', '6---5---4---1---'] },
    sec: { intro: { bars: 2, prog: [0], dr: 'intro', gt: 'gallop', bs: 8, nc: 1 },
      verse: { bars: 8, prog: [0, 0, 2, 6, 0, 0, 5, 6], dr: 'dbeat', gt: 'chug8', bs: 8, hey: 'h...............' + '................' },
      chorus: { bars: 8, prog: [0, 5, 2, 6], dr: 'skank', gt: 'open8', bs: 8, ld: 'c', hey: H2 },
      brk: { bars: 2, prog: [0, 6], dr: 'half', gt: 'push', bs: 'hold', riser: 1 } },
    order: ['intro', 'verse', 'chorus', 'verse', 'chorus', 'brk', 'chorus'], loop: 1 },
  { id: 'results', ids: ['results'], title: 'Podium Poser', artist: 'Chairlift Chorus', bpm: 150, key: 48, scale: 'major', kit: 'rock', lead: 'gtr', leadBase: 72, bass: 'pick', fill: 'toms', kMin: 0.7,
    mel: { c: ['4---4-5-4---2---', '3---5---3---0---', '5---4---5---7---', '6---4---1---4---'] },
    sec: { intro: { bars: 4, prog: [0, 3, 4, 3], dr: 'intro', gt: 'push', bs: 'hold', nc: 1 },
      a: { bars: 8, prog: [0, 3, 5, 4], dr: 'punk', gt: 'open8', bs: 'walk', ld: 'c' },
      b: { bars: 8, prog: [0, 3, 5, 4], dr: 'half', gt: 'sustain', bs: 'hold', ld: 'c', hey: H1 } },
    order: ['intro', 'a', 'b', 'a', 'b'], loop: 1 },
];
const BYID = {}; for (const s of SONGS) for (const id of s.ids) BYID[id] = s;
const DISTRICT_SONGS = SONGS.filter(s => !s.kMin);
function songFor(id) {
  if (BYID[id]) return BYID[id];
  let h = 0; const str = String(id || ''); for (let i = 0; i < str.length; i++) h = (h * 31 + str.charCodeAt(i)) >>> 0;
  return DISTRICT_SONGS[h % DISTRICT_SONGS.length];
}
const scaleNote = (S, deg) => { const sc = SC[S.scale]; return sc[((deg % 7) + 7) % 7] + 12 * Math.floor(deg / 7); };
const gRoot = (S, deg) => { let m = S.key + scaleNote(S, deg); while (m >= 51) m -= 12; while (m < 39) m += 12; return m; };
const triad = (S, deg) => [0, 2, 4].map(o => scaleNote(S, deg + o) - scaleNote(S, deg));
const DEG = c => { const k = c.charCodeAt(0); return k >= 48 && k <= 57 ? k - 48 : k >= 97 && k <= 101 ? k - 87 : -1; };
const NOKIT = {};
const chordAt = (sec, bar, st) => { const e = sec.prog[bar % sec.prog.length]; return Array.isArray(e) ? e[st < 8 ? 0 : 1] : e; };

// mix levels
const LV = { kick: 1.25, snare: 0.8, hat: 0.2, ohat: 0.17, crash: 0.26, tom: 0.6, clap: 0.42, gtr: 1.1, mute: 1.15, bass: 0.7,
  lead: { gtr: 0.42, saw: 0.6, square: 0.45, acid: 0.55, pluck: 0.4 }, hey: 0.8, arp: 0.22, pad: 0.035, riser: 0.13, boom: 0.6 };

// ------------------------------------------------------------------ engine (works on AudioContext or OfflineAudioContext)
function Engine(ctx, offline, worker) {
  const E = { ctx, offline, night: false, k: 0.6, kApplied: -1, kT: -9, air: false, airT: 0, vol: 0.8, decks: [], cur: null, paused: false, lastSwitch: -99,
    lastId: null, lastTrick: -9, lastSlam: -9, clock: () => ctx.currentTime, res: new Map(), pend: new Map(), mainQ: [], bytes: 0, worker: worker || null, want: null };
  const LOOK = 0.3, c = ctx;
  const mkBuf = d => { const b = c.createBuffer(d.ch.length, d.ch[0].length, d.sr); d.ch.forEach((a, i) => b.getChannelData(i).set(a)); return b; };
  // master chain: mix -> nightLP -> glue -> trim -> limiter -> pause -> volume -> out
  const G = v => { const g = c.createGain(); g.gain.value = v; return g; };
  const comp = (thr, knee, ratio, att, rel) => { const k = c.createDynamicsCompressor(); k.threshold.value = thr; k.knee.value = knee; k.ratio.value = ratio; k.attack.value = att; k.release.value = rel; return k; };
  E.volume = G(0.64); E.volume.connect(c.destination);
  E.pz = G(1); E.pz.connect(E.volume);
  E.lim = comp(-4, 0, 20, 0.002, 0.08); E.lim.connect(E.pz);
  E.trim = G(0.5); E.trim.connect(E.lim);
  E.glue = comp(-14, 8, 2.5, 0.012, 0.22); E.glue.connect(E.trim);
  E.nightLP = c.createBiquadFilter(); E.nightLP.type = 'lowpass'; E.nightLP.frequency.value = 20000; E.nightLP.Q.value = 0.5; E.nightLP.connect(E.glue);
  E.mix = G(1); E.mix.connect(E.nightLP);
  E.rev = c.createConvolver(); E.revRet = G(0.5); E.rev.connect(E.revRet); E.revRet.connect(E.nightLP);
  E.revIn = G(1); E.revIn.connect(E.rev);
  E.sting = G(1); E.sting.connect(E.mix);
  // ---- sample store: rendered in a Web Worker when possible (no main-thread hitches), LRU-capped at ~24 MB
  const LRU = key => key[0] === 'g' || key[0] === 'b' || key[0] === 'l';
  function store(key, raw) {
    E.pend.delete(key); if (!raw || E.closed) return;
    let v;
    if (raw.parts) { v = {}; for (const n in raw.parts) v[n] = mkBuf(raw.parts[n]); }
    else { v = mkBuf(raw); v._bytes = raw.ch.length * raw.ch[0].length * 4; }
    E.res.set(key, v);
    if (key === 'ir') E.rev.buffer = v;
    if (LRU(key)) { E.bytes += v._bytes; for (const [k0, b0] of E.res) { if (E.bytes <= 24e6) break; if (LRU(k0) && k0 !== key) { E.res.delete(k0); E.bytes -= b0._bytes; } } }
  }
  E.get = (key, job) => {
    const v = E.res.get(key);
    if (v) { if (LRU(key)) { E.res.delete(key); E.res.set(key, v); } return v; }
    if (job && !E.pend.has(key)) {
      if (offline) { store(key, D.run(job)); return E.res.get(key) || null; }
      E.pend.set(key, job);
      if (E.worker) E.worker.post(key, job, store); else E.mainQ.push(key);
    }
    return null;
  };
  E.kit = k => E.get('kit:' + k, ['kit', k]) || NOKIT;
  E.inst = (type, midi, v) => E.get(type + v + midi, [type, midi, v]);
  E.spin = S => { const r = gRoot(S, 0); return E.get('spin' + r, ['spin', r]); };
  const HEY = () => E.get('hey', ['hey']), BOOM = () => E.get('boom', ['boom']);
  for (const [k, j] of [['kit:rock', ['kit', 'rock']], ['hey', ['hey']], ['noise', ['noise']], ['boom', ['boom']], ['ir', ['ir', c.sampleRate]]]) E.get(k, j);
  function needs(S) {
    if (S._needs) return S._needs;
    const ess = [], ext = [], seen = {};
    const add = (list, key, job) => { if (!seen[key]) { seen[key] = 1; list.push([key, job]); } };
    const inst = (list, type, midi, v) => add(list, type + v + midi, [type, midi, v]);
    add(ess, 'kit:' + (S.kit || 'rock'), ['kit', S.kit || 'rock']); add(ess, 'hey', ['hey']); add(ess, 'noise', ['noise']);
    for (const name in S.sec) {
      const sec = S.sec[name];
      for (const e of sec.prog) for (const deg of [].concat(e)) {
        const r = gRoot(S, deg);
        for (const gname of [sec.gt, NIGHT_GT[sec.gt], VAR_GT[sec.gt], NIGHT_GT[VAR_GT[sec.gt]]]) { const gp = GT[gname]; if (!gp) continue; if (gp.indexOf('m') >= 0) inst(ess, 'g', r, 'm'); if (gp.indexOf('X') >= 0) inst(ess, 'g', r, 'o'); }
        if (BS[sec.bs]) { inst(ess, 'b', r - 12, S.bass); if (BS[sec.bs].indexOf('o') >= 0) inst(ess, 'b', r, S.bass); if (BS[sec.bs].indexOf('f') >= 0) inst(ess, 'b', r - 5, S.bass); }
        if (sec.arp) { const tr = triad(S, deg); for (let o = 0; o < 4; o++) inst(ext, 'l', S.leadBase - 12 + scaleNote(S, deg) % 12 + (o === 3 ? 12 : tr[o]), 'pluck'); }
        for (const o of [0, 2, 4, 7]) inst(ext, 'l', S.leadBase + scaleNote(S, deg + o), S.lead);
        inst(ext, 'g', r, 'o');
      }
      const mel = sec.ld && S.mel[sec.ld];
      if (mel) { const lv = sec.lv || S.lead; for (const ch of mel.join('')) { const dg = DEG(ch); if (dg < 0) continue; const m = S.leadBase + scaleNote(S, dg) + (sec.lo || 0); inst(ext, 'l', m, lv); if (NIGHT_LV[lv]) inst(ext, 'l', m, NIGHT_LV[lv]); } }
    }
    const I = gRoot(S, 0);
    for (const o of [0, 5, 7, -1, -3]) { let m = I + o; if (m >= 51) m -= 12; inst(ext, 'g', clamp(m, 36, 52), 'o'); }
    for (const o of [0, 3, 4, 6, 7, 12]) inst(ext, 'l', S.leadBase + o, S.lead);
    inst(ext, 'l', S.leadBase + 12, 'square'); add(ext, 'boom', ['boom']); add(ext, 'spin' + I, ['spin', I]);
    return (S._needs = { ess, ext });
  }
  function note(buf, t, vol, dest, dur, rate) {
    if (!buf) return null;
    const s = c.createBufferSource(); s.buffer = buf; if (rate && rate !== 1) s.playbackRate.value = rate;
    const g = c.createGain();
    if (dur != null && dur < buf.duration / (rate || 1) - 0.03) { g.gain.setValueAtTime(vol, t); g.gain.setValueAtTime(vol, t + dur); g.gain.linearRampToValueAtTime(0, t + dur + 0.025); s.start(t); s.stop(t + dur + 0.04); }
    else { g.gain.value = vol; s.start(t); }
    s.connect(g); g.connect(dest);
    s.onended = () => { try { g.disconnect(); } catch (e) { /* */ } };
    return s;
  }
  function padNote(d, midi, t, dur) {
    const g = c.createGain(); g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(LV.pad, t + 0.3); g.gain.setValueAtTime(LV.pad, t + Math.max(0.31, dur - 0.05)); g.gain.linearRampToValueAtTime(0, t + dur + 0.45);
    let last;
    for (const det of [-9, 9]) { const o = c.createOscillator(); o.type = 'sawtooth'; o.frequency.value = mtof(midi); o.detune.value = det; o.connect(g); o.start(t); o.stop(t + dur + 0.5); last = o; }
    g.connect(d.bus.pad); last.onended = () => { try { g.disconnect(); } catch (e) { /* */ } };
  }
  function riser(dest, t, dur, vol) {
    const nb = E.get('noise', ['noise']); if (!nb) return;
    const s = c.createBufferSource(); s.buffer = nb; s.loop = true;
    const f = c.createBiquadFilter(); f.type = 'bandpass'; f.Q.value = 1.6; f.frequency.setValueAtTime(300, t); f.frequency.exponentialRampToValueAtTime(7500, t + dur);
    const g = c.createGain(); g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(vol, t + dur); g.gain.linearRampToValueAtTime(0, t + dur + 0.04);
    s.connect(f); f.connect(g); g.connect(dest); s.start(t); s.stop(t + dur + 0.06);
    s.onended = () => { try { g.disconnect(); f.disconnect(); } catch (e) { /* */ } };
  }

  // ---- decks (one per playing song; two during a transition)
  function makeDeck(S, t0, startIdx) {
    const d = { song: S, next: t0, sd: 60 / S.bpm / 4, oi: startIdx || 0, bar: 0, step: 0, abs: 0, stopAt: Infinity, hist: [], secCount: 0, rnd: RNG(S.bpm * 13 + 1), jump: -1, pass: 0, forceCrash: false, dead: false };
    d.out = G(1); d.out.connect(E.mix);
    d.hp = c.createBiquadFilter(); d.hp.type = 'highpass'; d.hp.frequency.value = 10; d.hp.connect(d.out);
    d.xf = c.createBiquadFilter(); d.xf.type = 'lowpass'; d.xf.frequency.value = 20000; d.xf.Q.value = 0.9; d.xf.connect(d.hp);
    d.lp = c.createBiquadFilter(); d.lp.type = 'lowpass'; d.lp.frequency.value = 20000; d.lp.Q.value = 0.8; d.lp.connect(d.xf);
    d.sum = G(1); d.sum.connect(d.lp);
    d.dcomp = comp(-16, 6, 3, 0.02, 0.12); d.dcomp.connect(d.sum);
    d.drAir = G(1); d.drAir.connect(d.dcomp);
    const bus = d.bus = {};
    for (const k of ['dr', 'sn', 'gt', 'bs', 'ld', 'ex', 'fx']) { bus[k] = G(1); bus[k].connect(k === 'dr' || k === 'sn' ? d.drAir : d.sum); }
    d.padLP = c.createBiquadFilter(); d.padLP.type = 'lowpass'; d.padLP.frequency.value = 1100; d.padLP.connect(d.sum); bus.pad = G(1); bus.pad.connect(d.padLP);
    d.sends = [['sn', 0.16], ['ld', 0.22], ['ex', 0.3], ['pad', 0.6], ['fx', 0.3]].map(([k, v]) => { const g = G(v); bus[k].connect(g); g.connect(E.revIn); return g; });
    applyLayers(d, t0, true);
    E.decks.push(d);
    return d;
  }
  function layerTargets(S) {
    const k = Math.max(E.k, S.kMin || 0);
    return { dr: 0.72 + 0.28 * sm(0, 0.3, k), sn: 0.72 + 0.28 * sm(0, 0.3, k), gt: 0.5 + 0.5 * sm(0.1, 0.45, k), bs: 0.85 + 0.15 * sm(0, 0.3, k), ld: sm(0.35, 0.65, k), ex: sm(0.6, 0.85, k), fx: 1, pad: 1 };
  }
  function applyLayers(d, t, now) {
    const L = layerTargets(d.song);
    for (const k in L) { const p = d.bus[k].gain; if (now) p.setValueAtTime(L[k], t); else p.setTargetAtTime(L[k], t, 0.25); }
  }
  // ---- one 16th step
  function sched(d, t) {
    const S = d.song, sec = S.sec[S.order[d.oi]], st = d.step, bar = d.bar, gstep = bar * 16 + st, lastBar = bar === sec.bars - 1, night = E.night, sd = d.sd;
    const pe = sec.prog[bar % sec.prog.length], split = Array.isArray(pe), ch = chordAt(sec, bar, st);
    if (st === 0 || (split && st === 8)) { d.hist.push([t, ch]); if (d.hist.length > 24) d.hist.shift(); }
    const kit = E.kit(S.kit || 'rock'), rnd = d.rnd;
    // drums
    let pat = DR[(d.pass & 1 && VAR_DR[sec.dr]) || sec.dr] || DR.none, idx = gstep;
    const fill = lastBar && sec.fill !== 0 ? FILL[sec.fill || S.fill || 'snare'] : null, inFill = fill && st >= fill.from;
    if (inFill) { pat = fill; idx = st - fill.from; }
    for (const key in pat) {
      if (key === 'from') continue;
      const line = pat[key], cc = line[idx % line.length];
      if (!cc || cc === '.') continue;
      let v = cc === 'g' ? 0.35 : cc === 'v' ? 0.6 : 1;
      if (inFill && key === 's') v = 0.45 + 0.6 * idx / (16 - fill.from);
      v *= 0.92 + 0.16 * rnd();
      switch (key) {
        case 'k': note(kit.kick, t, v * LV.kick, d.bus.dr); break;
        case 's': note(kit.snare, t, v * LV.snare, d.bus.sn); break;
        case 'cl': note(kit.clap, t, v * LV.clap, d.bus.sn); break;
        case 'h': { const hv = (night ? 0.55 : 1) * (S.kit === 'break' ? 1.4 : 1); if (cc === 'O') note(kit.ohat, t, LV.ohat * hv, d.bus.dr); else note(kit.hat, t, v * LV.hat * hv, d.bus.dr); break; }
        case 'c': note(kit.crash, t, v * LV.crash * (night ? 0.7 : 1), d.bus.dr); break;
        case 't1': case 't2': case 't3': note(kit[key], t, v * LV.tom, d.bus.sn); break;
      }
    }
    if (st === 0 && bar === 0 && ((!sec.nc && d.secCount > 0) || d.forceCrash)) { note(kit.crash, t, LV.crash * 1.3, d.bus.dr); if (d.forceCrash) note(kit.kick, t, LV.kick, d.bus.dr); d.forceCrash = false; }
    // rhythm guitar
    let gname = (d.pass & 1 && VAR_GT[sec.gt]) || sec.gt; if (night && NIGHT_GT[gname]) gname = NIGHT_GT[gname];
    const gp = GT[gname];
    if (gp) {
      let kc = gp[st]; if (kc === '-' && split && st === 8) kc = 'X';
      if (kc === 'X' || kc === 'm') {
        let len = 1; for (let j = st + 1; j < 16 && gp[j] === '-' && !(split && j === 8); j++) len++;
        const mute = kc === 'm';
        note(E.inst('g', gRoot(S, ch), mute ? 'm' : 'o'), t, (mute ? LV.mute : LV.gtr) * (0.95 + 0.1 * rnd()), d.bus.gt, mute ? Math.min(len, 1.2) * sd : len * sd - 0.004);
      }
    }
    // bass
    const bp = BS[sec.bs];
    if (bp) {
      const kc = bp[st];
      if (kc === 'r' || kc === 'o' || kc === 'f' || (kc === '-' && split && st === 8)) {
        let len = 1; for (let j = st + 1; j < 16 && bp[j] === '-' && !(split && j === 8); j++) len++;
        const m = gRoot(S, ch) - 12 + (kc === 'o' ? 12 : kc === 'f' ? 7 : 0);
        note(E.inst('b', m, S.bass), t, LV.bass * (S.bass === 'reese' ? 1.5 : 1), d.bus.bs, len * sd - 0.006);
      }
    }
    // lead melody
    const mel = sec.ld && S.mel[sec.ld];
    if (mel) {
      const mm = mel.join ? mel.join('') : mel, i = gstep % mm.length, deg = DEG(mm[i]);
      if (deg >= 0) {
        let len = 1; for (let j = i + 1; j < mm.length && mm[j] === '-'; j++) len++;
        let v = sec.lv || S.lead; if (night && NIGHT_LV[v]) v = NIGHT_LV[v];
        const midi = S.leadBase + scaleNote(S, deg) + (sec.lo || 0);
        note(E.inst('l', midi, v), t, LV.lead[v], d.bus.ld, len * sd * 0.95);
      }
    }
    // gang shouts
    if (sec.hey && sec.hey[gstep % sec.hey.length] === 'h') note(HEY(), t - 0.012, LV.hey * (night ? 0.6 : 1), d.bus.ex, null, 0.96 + 0.08 * rnd());
    // arpeggio
    if (sec.arp) { const tr = triad(S, ch), o = ARP[st % 8], m = S.leadBase - 12 + scaleNote(S, ch) % 12 + (o === 3 ? 12 : tr[o]); note(E.inst('l', m, 'pluck'), t, LV.arp * (st % 4 === 0 ? 1.15 : 0.85), d.bus.gt, sd * 0.9); }
    // riser into the next section
    if (sec.riser && st === 0 && bar === Math.max(0, sec.bars - 2)) riser(d.bus.fx, t, (sec.bars - bar) * 16 * sd, LV.riser);
    // night pad
    if (night && (st === 0 || (split && st === 8))) { const tr = triad(S, ch), base = S.leadBase - 12 + (scaleNote(S, ch) % 12); const dur = (split ? 8 : 16) * sd; for (const o of tr) padNote(d, base + o, t, dur); }
  }
  function advance(d) {
    d.next += d.sd; d.abs++; d.step++;
    if (d.step >= 16) {
      d.step = 0; d.bar++;
      const S = d.song;
      if (d.jump >= 0) { d.oi = d.jump; d.jump = -1; d.bar = 0; d.secCount++; d.forceCrash = true; }
      else if (d.bar >= S.sec[S.order[d.oi]].bars) { d.bar = 0; d.oi++; d.secCount++; if (d.oi >= S.order.length) { d.oi = S.loop; d.pass++; } }
    }
  }
  E.tick = () => {
    const now = E.clock();
    if (E.paused) return;
    if (E.kApplied < 0 || (Math.abs(E.k - E.kApplied) > 0.02 && now - E.kT > 0.15)) { E.kApplied = E.k; E.kT = now; for (const d of E.decks) applyLayers(d, now, false); }
    for (const d of E.decks) {
      if (d.next < now - 0.12 && d.stopAt === Infinity) d.next = now + 0.04; // timer stalled (background / hitch): resync, don't burst
      while (d.next < now + LOOK && d.next < d.stopAt) { sched(d, d.next + (d.step & 1 ? (d.song.swing || 0) * d.sd : 0)); advance(d); }
    }
    for (let i = E.decks.length - 1; i >= 0; i--) { const d = E.decks[i]; if (d.stopAt + 3 < now) { if (!offline) try { d.out.disconnect(); } catch (e) { /* */ } d.dead = true; E.decks.splice(i, 1); } }
    // worker health: if it errors or never answers, fall back to rendering on the main thread (one sample per tick)
    const W = E.worker;
    if (W && (W.dead || (!W.ok && W.sentAt && performance.now() - W.sentAt > 3000))) { E.worker = null; for (const k of W.cbs.keys()) if (E.pend.has(k)) E.mainQ.push(k); W.cbs.clear(); }
    if (!E.worker && E.mainQ.length) { const k = E.mainQ.shift(), j = E.pend.get(k); if (j) { let r = null; try { r = D.run(j); } catch (e) { /* */ } store(k, r); } }
    E.tryStart();
  };
  function grid(d, tmin, n) { let k = d.abs + Math.ceil((tmin - d.next) / d.sd - 1e-6); k = Math.ceil(k / n) * n; return d.next + (k - d.abs) * d.sd; }
  function chordNow(d, t) { let ch = d.hist.length ? d.hist[0][1] : 0; for (const [ht, hc] of d.hist) if (ht <= t + 1e-4) ch = hc; return ch; }

  function switchTo(S, style) {
    const now = E.clock(), old = E.cur;
    E.lastSwitch = now;
    if (!old) { const d = makeDeck(S, now + 0.06, 0); d.out.gain.setValueAtTime(0, now); d.out.gain.linearRampToValueAtTime(1, now + 0.1); E.cur = d; announce(S); return; }
    // keep at most 2 decks: hard-fade anything older than the current one
    for (const d of E.decks) if (d !== old && d.stopAt === Infinity) { d.stopAt = now; }
    for (const d of E.decks) if (d !== old && d.stopAt > now - 3) { d.out.gain.cancelScheduledValues(now); d.out.gain.setTargetAtTime(0, now, 0.03); d.stopAt = Math.min(d.stopAt, now); }
    let nd;
    if (style === 'spin') {
      const tq = grid(old, now + 0.02, 2);
      note(E.spin(old.song), tq, 0.9, E.mix);
      old.out.gain.setTargetAtTime(0, tq, 0.04); old.xf.frequency.setTargetAtTime(500, tq, 0.06); old.stopAt = tq;
      nd = makeDeck(S, tq + 0.5, S.loop); nd.forceCrash = true;
    } else {
      const tq = now + 0.05, dur = 3.2;
      nd = makeDeck(S, tq, 0);
      nd.xf.frequency.setValueAtTime(250, tq); nd.xf.frequency.exponentialRampToValueAtTime(20000, tq + dur);
      nd.out.gain.setValueAtTime(0.0, tq); nd.out.gain.linearRampToValueAtTime(1, tq + dur * 0.45);
      old.hp.frequency.cancelScheduledValues(tq); old.hp.frequency.setValueAtTime(20, tq); old.hp.frequency.exponentialRampToValueAtTime(1200, tq + dur);
      old.out.gain.setTargetAtTime(0, tq + dur * 0.35, dur * 0.2); old.stopAt = tq + dur + 0.3;
    }
    if (E.air) { nd.lp.frequency.setValueAtTime(700, nd.next); nd.drAir.gain.setValueAtTime(0, nd.next); }
    E.cur = nd; announce(S);
  }
  function announce(S) { E.onAnnounce && E.onAnnounce(S); }
  E.play = id => {
    const S = songFor(id), prev = E.lastId; E.lastId = id;
    if (E.cur && E.cur.song === S) { E.want = null; return; }
    if (E.want && E.want.song === S) return;
    const special = x => x === 'race' || x === 'results' || x === 'menu';
    const style = !E.cur ? 'cut' : (special(id) || special(prev)) ? 'spin' : 'filter';
    E.want = { song: S, style, t: E.clock() };
    const N = needs(S); for (const [k, j] of N.ess) E.get(k, j); for (const [k, j] of N.ext) E.get(k, j);
    E.tryStart();
  };
  // start the wanted song once its samples exist (or after 4 s regardless); district changes are rate-limited
  E.tryStart = () => {
    const w = E.want; if (!w || E.paused) return; const now = E.clock();
    if (E.cur && E.cur.song === w.song) { E.want = null; return; }
    if (E.cur && w.style === 'filter' && now - E.lastSwitch < 3.5) return;
    if (now - w.t < 4 && !needs(w.song).ess.every(([k]) => E.res.has(k))) return;
    E.want = null; switchTo(w.song, w.style);
  };
  E.setIntensity = k => { E.k = clamp(+k || 0, 0, 1); };
  E.setAir = on => {
    on = !!on; if (on === E.air) return; E.air = on; const now = E.clock();
    for (const d of E.decks) {
      if (d.stopAt !== Infinity) continue;
      d.lp.frequency.cancelScheduledValues(now); d.lp.Q.cancelScheduledValues(now); d.drAir.gain.cancelScheduledValues(now);
      if (on) { d.lp.frequency.setTargetAtTime(650, now, 0.12); d.lp.Q.setTargetAtTime(2.5, now, 0.1); d.drAir.gain.setTargetAtTime(0, now, 0.06); }
      else {
        const tq = grid(d, now + 0.01, 1), long = now - E.airT > 0.6;
        d.lp.frequency.setTargetAtTime(20000, tq, 0.015); d.lp.Q.setTargetAtTime(0.8, tq, 0.02); d.drAir.gain.setTargetAtTime(1, tq, 0.004);
        if (long && d === E.cur) { const kit = E.kit(d.song.kit || 'rock'); note(kit.crash, tq, LV.crash * 1.4, E.sting); note(kit.kick, tq, LV.kick * 0.9, E.sting); E.lastSlam = now; }
      }
    }
    E.airT = now;
  };
  E.setNight = on => {
    on = !!on; if (on === E.night) return; E.night = on; const now = E.clock();
    E.nightLP.frequency.setTargetAtTime(on ? 5200 : 20000, now, 0.6); E.revIn.gain.setTargetAtTime(on ? 1.9 : 1, now, 0.6);
  };
  E.setVolume = v => { v = clamp(+v, 0, 1); if (!(v === v)) return; if (v === E.vol) return; E.vol = v; E.volume.gain.setTargetAtTime(v * v, E.clock(), 0.05); };
  E.setVolume(0.8); E.volume.gain.value = 0.64;
  E.pause = () => { if (E.paused) return; E.paused = true; E.pausedAt = E.clock(); E.pz.gain.setTargetAtTime(0, E.pausedAt, 0.06); };
  E.resume = () => { if (!E.paused) return; const now = E.clock(), dt = now - E.pausedAt + 0.05; E.paused = false;
    for (const d of E.decks) { d.next += dt; if (d.stopAt !== Infinity) d.stopAt += dt; for (const h of d.hist) h[0] += dt; }
    E.lastSwitch += dt; E.pz.gain.cancelScheduledValues(now); E.pz.gain.setTargetAtTime(1, now + 0.04, 0.05); };
  E.stop = () => { const now = E.clock(); for (const d of E.decks) { d.out.gain.setTargetAtTime(0, now, 0.05); d.stopAt = Math.min(d.stopAt, now); } E.cur = null; E.want = null; };

  // ---- stingers, in key and on the grid of the current song
  E.hit = (kind, amt) => {
    amt = amt == null ? 1 : clamp(+amt || 1, 0.2, 3);
    const now = E.clock(); let d = E.cur;
    const S = d ? d.song : SONGS[1], sd = d ? d.sd : 60 / 150 / 4;
    const q = n => d ? grid(d, now + 0.012, n) : now + 0.02;
    const ch = d ? chordNow(d, q(1)) : 0, root = gRoot(S, ch), kit = E.kit(S.kit || 'rock'), out = E.sting;
    const lv = S.lead, lvl = LV.lead[lv];
    const chordTone = (o, oct) => S.leadBase + scaleNote(S, ch + o) + 12 * (oct || 0);
    switch (kind) {
      case 'trick': {
        if (now - E.lastTrick < 0.2) return; E.lastTrick = now; const t = q(1);
        [0, 2, 4, 7].slice(0, amt >= 2 ? 4 : 3).forEach((o, i) => note(E.inst('l', chordTone(o), lv), t + i * sd, lvl * 0.9, out, sd * (i === 2 ? 2.5 : 0.9)));
        note(kit.ohat, t, LV.ohat, out); if (amt >= 2) note(HEY(), t + sd * 2, LV.hey * 0.8, out);
        break; }
      case 'land': {
        if (now - E.lastSlam < 0.25) return; const t = q(1); E.lastSlam = now;
        note(kit.kick, t, LV.kick * 1.1, out); note(kit.crash, t, LV.crash * Math.min(1.5, amt), out); note(BOOM(), t, LV.boom * 0.6 * Math.min(1.5, amt), out);
        note(E.inst('g', root, 'o'), t, LV.gtr * 0.8, out, sd * 4);
        break; }
      case 'boost': { const t = q(1); note(HEY(), t, LV.hey, out); riser(out, t, sd * 4, LV.riser * 1.4); note(kit.crash, t + sd * 4, LV.crash, out); break; }
      case 'win': {
        const t = q(2); const I = gRoot(S, 0); const seq = [[I, 0, 2], [I + 5, 2, 2], [I + 7, 4, 2], [I, 6, 10]];
        for (const [m, at, len] of seq) { const r = m >= 51 ? m - 12 : m; note(E.inst('g', r, 'o'), t + at * sd, LV.gtr, out, len * sd); note(kit.kick, t + at * sd, LV.kick, out); }
        note(kit.crash, t, LV.crash * 1.3, out); note(kit.crash, t + 6 * sd, LV.crash * 1.5, out); note(HEY(), t + 6 * sd, LV.hey, out); note(BOOM(), t + 6 * sd, LV.boom * 0.5, out);
        [0, 4, 7, 12].forEach((o, i) => note(E.inst('l', S.leadBase + o, lv), t + (6 + i) * sd, lvl, out, i === 3 ? 8 * sd : sd));
        break; }
      case 'lose': {
        const t = q(2);
        [[0, 0, 4], [-1, 4, 4], [-3, 8, 10]].forEach(([o, at, len]) => note(E.inst('g', clamp(root + o, 36, 52), 'o'), t + at * sd, LV.gtr * 0.85, out, len * sd));
        [7, 6, 3].forEach((o, i) => note(E.inst('l', S.leadBase + o, lv), t + i * 4 * sd, lvl * 0.9, out, (i === 2 ? 10 : 4) * sd));
        note(kit.snare, t + 8 * sd, LV.snare, out); note(BOOM(), t + 8 * sd, LV.boom * 0.5, out);
        if (d) { d.xf.frequency.cancelScheduledValues(now); d.xf.frequency.setTargetAtTime(600, now, 0.3); d.xf.frequency.setTargetAtTime(20000, now + 2.6, 0.4); }
        break; }
      case 'countdown': { const t = q(1); note(kit.snare, t, LV.snare * 0.8, out); note(kit.hat, t, LV.hat * 1.5, out); note(E.inst('l', S.leadBase + 12, 'square'), t, LV.lead.square, out, sd * 2); break; }
      case 'go': {
        const t = q(1); note(kit.crash, t, LV.crash * 1.5, out); note(kit.kick, t, LV.kick * 1.1, out); note(BOOM(), t, LV.boom * 0.6, out);
        note(E.inst('g', root, 'o'), t, LV.gtr, out, sd * 6); note(HEY(), t, LV.hey, out);
        note(E.inst('l', S.leadBase + 12, 'square'), t, LV.lead.square, out, sd * 4);
        if (d && d.song.order[d.oi] === 'intro') d.jump = d.song.loop;
        break; }
    }
  };
  return E;
}

// ------------------------------------------------------------------ public API (realtime)
function makeWorker() {
  if (typeof Worker === 'undefined' || typeof Blob === 'undefined' || typeof URL === 'undefined' || !URL.createObjectURL) return null;
  try {
    const src = 'const D=(' + DSP.toString() + ')();onmessage=function(e){var m=e.data,r=null,tr=[];try{r=D.run(m.job);}catch(err){postMessage({key:m.key,err:String(err)});return;}' +
      'var col=function(x){x.ch.forEach(function(a){tr.push(a.buffer);});};if(r){if(r.parts){for(var k in r.parts)col(r.parts[k]);}else col(r);}postMessage({key:m.key,r:r},tr);};';
    const w = new Worker(URL.createObjectURL(new Blob([src], { type: 'text/javascript' })));
    const W = { w, cbs: new Map(), ok: false, dead: false, sentAt: 0 };
    w.onmessage = e => { W.ok = true; const m = e.data, cb = W.cbs.get(m.key); W.cbs.delete(m.key); if (m.err) MUSIC.lastError = 'worker: ' + m.err; if (cb) cb(m.key, m.r || null); };
    w.onerror = () => { W.dead = true; };
    W.post = (key, job, cb) => { W.cbs.set(key, cb); if (!W.sentAt) W.sentAt = performance.now(); try { w.postMessage({ key, job }); } catch (e) { W.dead = true; } };
    return W;
  } catch (e) { return null; }
}
let E = null, AC = null, wantId = null, wantVol = 0.8, wantK = 0.6, wantNight = false, timer = 0, userPaused = false;
const tracks = SONGS.map(s => ({ id: s.id, title: s.title, artist: s.artist, bpm: s.bpm, ids: s.ids.slice() }));
const info = S => ({ id: S.id, title: S.title, artist: S.artist, bpm: S.bpm });
const safe = fn => function () { try { return fn.apply(null, arguments); } catch (e) { MUSIC.lastError = String(e && e.message || e); } };
function tryResume() { if (AC && AC.state !== 'running' && AC.state !== 'closed') { const p = AC.resume(); if (p && p.catch) p.catch(() => {}); } }
function unlock() { // iOS: a silent buffer played inside the gesture opens the audio route
  try { const b = AC.createBuffer(1, 1, 22050), s = AC.createBufferSource(); s.buffer = b; s.connect(AC.destination); s.start(0); } catch (e) { /* */ }
}
const MUSIC = {
  tracks, lastError: '', onTrack: null,
  get ctx() { return AC; }, get output() { return E ? E.volume : null; },
  get current() { return E && E.cur ? info(E.cur.song) : null; },
  get state() { return AC ? AC.state : 'none'; },
  get usingWorker() { return !!(E && E.worker && E.worker.ok); },
  trackFor: id => info(songFor(id)),
  init: safe(existing => {
    if (!AC) {
      const C = window.AudioContext || window.webkitAudioContext; if (!C) return null;
      AC = existing && existing.createGain ? existing : new C();
      E = Engine(AC, false, makeWorker());
      E.onAnnounce = S => { const i = info(S); try { if (MUSIC.onTrack) MUSIC.onTrack(i); window.dispatchEvent(new CustomEvent('music-track', { detail: i })); } catch (e) { /* */ } };
      E.setVolume(wantVol); E.setIntensity(wantK); E.setNight(wantNight);
      timer = setInterval(safe(() => E.tick()), 40);
      const kick = () => { if (!userPaused) tryResume(); };
      ['touchend', 'pointerdown', 'mousedown', 'keydown'].forEach(ev => document.addEventListener(ev, kick, { capture: true, passive: true }));
      document.addEventListener('visibilitychange', () => { if (document.hidden) { if (AC.state === 'running') AC.suspend().catch(() => {}); } else if (!userPaused) tryResume(); });
      AC.addEventListener('statechange', () => { if (AC.state !== 'running' && !document.hidden && !userPaused) setTimeout(tryResume, 300); }); // iOS 'interrupted' (calls, Siri) / 'suspended'
      unlock();
      if (wantId) E.play(wantId);
    }
    tryResume(); unlock();
    return AC;
  }),
  play: safe(id => { wantId = id; if (E) E.play(id); }),
  setIntensity: safe(k => { wantK = clamp(+k || 0, 0, 1); if (E) E.setIntensity(wantK); }),
  setAir: safe(on => { if (E) E.setAir(on); }),
  hit: safe((kind, amt) => { if (E && AC.state === 'running') E.hit(kind, amt); }),
  setNight: safe(on => { wantNight = !!on; if (E) E.setNight(wantNight); }),
  setVolume: safe(v => { wantVol = clamp(+v, 0, 1); if (E) E.setVolume(wantVol); }),
  pause: safe(() => { userPaused = true; if (E) E.pause(); }),
  resume: safe(() => { userPaused = false; if (E) { E.resume(); tryResume(); } }),
  stop: safe(() => { wantId = null; if (E) E.stop(); }),
  // test helper: render a track offline. opts: {intensity, night, volume, sampleRate, events:[{t, fn:'setAir'|'hit'|'play'|..., args:[]}]}
  _renderOffline(trackId, seconds, opts) {
    opts = opts || {}; const sr = opts.sampleRate || 44100, OAC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
    const oc = new OAC(2, Math.ceil(sr * seconds), sr), e = Engine(oc, true); let vnow = 0; e.clock = () => vnow;
    e.setVolume(opts.volume == null ? 0.8 : opts.volume); e.volume.gain.value = e.vol * e.vol;
    e.setIntensity(opts.intensity == null ? 0.7 : opts.intensity); if (opts.night) e.setNight(true);
    if (opts.bypass) { e.nightLP.disconnect(); e.trim.disconnect(); e.nightLP.connect(e.trim); e.trim.connect(e.pz); }
    if (trackId) e.play(trackId);
    const evs = (opts.events || []).slice().sort((a, b) => a.t - b.t); let ei = 0;
    for (vnow = 0; vnow < seconds; vnow += 0.02) {
      while (ei < evs.length && evs[ei].t <= vnow) { const ev = evs[ei++]; e[ev.fn].apply(null, ev.args || []); }
      e.tick();
      if (opts.solo) for (const d of e.decks) for (const k in d.bus) if (!d.bus[k]._solo) { d.bus[k]._solo = 1; if (opts.solo.indexOf(k) < 0) { d.bus[k].disconnect(); } }
    }
    return oc.startRendering();
  },
  _songs: SONGS,
  _dsp: D, _DSP: DSP,
};
window.MUSIC = MUSIC;
})();
