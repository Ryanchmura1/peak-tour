// music.js — Peak Tour soundtrack (v8). Streams real instrumental tracks from music/*.mp3 (original, generated for the game)
// and runs them through a small WebAudio "DJ" rig: two decks with crossfades and filter sweeps, an echo bus for trick
// throws, an air low-pass, intensity/night EQ and short synthesised stingers.
// window.MUSIC: init(existingCtx?), ctx, play(id), setIntensity(k), setAir(on), hit(kind, amt), setNight(on), setVolume(v),
//               pause(), resume(), stop(), tracks, current, onTrack, trackFor(id), lastError, state, base
// Memory: tracks are fetched as compressed mp3 blobs (~2 MB each, at most 4 cached) and played by <audio> elements, which
// decode as they stream; nothing is decoded to PCM up front.
(() => {
'use strict';
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;

// ------------------------------------------------------------------ the tracks
// bpm measured from the audio (onset autocorrelation); used for echo throws.
const TRACKS = [
  { id: 'menu', file: 'menu', title: 'Chairlift Strut', artist: 'Velvet Snowcat', bpm: 105, style: 'big-beat breakbeat groove', loop: true },
  { id: 'results', file: 'results', title: 'Podium Funk', artist: 'The Après Kings', bpm: 110, style: 'funk-rock victory groove', loop: true },
  { id: 'punk1', file: 'punk1', title: 'First Chair Riot', artist: 'Frostbite Fever', bpm: 197.6, style: 'skate punk' },
  { id: 'punk2', file: 'punk2', title: 'Downhill or Die', artist: 'Black Ice Brigade', bpm: 209.7, style: 'hardcore skate punk' },
  { id: 'poppunk', file: 'poppunk', title: 'Bluebird Day', artist: 'The Goggle Tans', bpm: 172.2, style: 'pop-punk anthem' },
  { id: 'bigbeat', file: 'bigbeat', title: 'Kicker Science', artist: 'Sector Snowblind', bpm: 128.5, style: 'big beat / electro-rock' },
  { id: 'electro', file: 'electro', title: 'Signal Ridge', artist: 'Static Avalanche', bpm: 126, style: 'electro-rock dance-punk' },
  { id: 'funkrock', file: 'funkrock', title: 'Slush Gulch Shakedown', artist: 'Mudflap Royale', bpm: 99.7, style: 'heavy funk rock' },
  { id: 'hiphop', file: 'hiphop', title: 'Cold Cuts', artist: 'DJ Snowdrift & the Rail Kids', bpm: 92.2, style: 'boom-bap hip-hop with scratches' },
  { id: 'dnb', file: 'dnb', title: 'Glacier Velocity', artist: 'Serac Unit', bpm: 172.9, style: 'breakbeat drum & bass with guitars' },
  { id: 'night1', file: 'night1', title: 'Floodlights', artist: 'The Midnight Groomers', bpm: 117.6, style: 'dark electronic rock', night: true },
  { id: 'night2', file: 'night2', title: 'Lantern Woods', artist: 'Pale Ember', bpm: 139.7, style: 'darkwave post-punk', night: true },
];
const BY = {}; TRACKS.forEach(t => { BY[t.id] = t; });
const DAY = {
  menu: 'menu', title: 'menu', results: 'results', win: 'results', lose: 'results', race: 'punk2',
  summit: 'punk1', forest: 'punk1', cloudnine: 'bigbeat', cloud: 'bigbeat', park: 'bigbeat', village: 'poppunk', lake: 'poppunk',
  glacier: 'dnb', bowl: 'dnb', canyon: 'funkrock', quarry: 'funkrock', array: 'electro', turbines: 'electro', turbine: 'electro',
  cliffs: 'punk2', suburb: 'hiphop', base: 'hiphop',
};
const NIGHT = {
  summit: 'night1', canyon: 'night1', suburb: 'night1', base: 'night1', forest: 'night2', lake: 'night2', village: 'night2',
  park: 'electro', cloudnine: 'electro', cloud: 'electro', array: 'electro', turbines: 'electro', turbine: 'electro', quarry: 'electro',
  glacier: 'dnb', bowl: 'dnb', cliffs: 'dnb',
};
const DAY_POOL = ['punk1', 'poppunk', 'bigbeat', 'funkrock', 'hiphop', 'dnb', 'electro', 'punk2'];
const NIGHT_POOL = ['night1', 'night2', 'electro', 'dnb'];
const EVENT_IDS = { menu: 1, title: 1, results: 1, win: 1, lose: 1, race: 1 };
const DWELL_O = { v: 40 }; // s a roaming song plays before a district change may replace it
const XF = 2.2;        // s crossfade
const hash = s => { let h = 7; for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) >>> 0; return h; };

let AC = null, G = null, decks = [], cur = null, timer = 0, wantId = null, wantVol = 0.8, wantK = 0.6, wantNight = false;
let userPaused = false, hidden = false, air = false, cdT = 0, recent = [], pendingDistrict = null, needGesture = false, base = 'music/';
const blobs = new Map(); // file -> {url, p, used}

function info(t) { return t ? { id: t.id, title: t.title, artist: t.artist, bpm: Math.round(t.bpm), style: t.style } : null; }
function trackFor(id) {
  id = String(id == null ? 'menu' : id);
  if (BY[id]) return BY[id];
  if (wantNight && NIGHT[id]) return BY[NIGHT[id]];
  if (DAY[id]) return BY[DAY[id]];
  const pool = wantNight ? NIGHT_POOL : DAY_POOL;
  return BY[pool[hash(id) % pool.length]];
}
const isRoam = t => t && t.id !== 'menu' && t.id !== 'results';

// ------------------------------------------------------------------ loading (mp3 -> Blob URL, small LRU)
function load(t) {
  let b = blobs.get(t.file);
  if (b) { b.used = performance.now(); return b.p; }
  b = { url: null, used: performance.now(), p: null };
  const direct = base + t.file + '.mp3';
  b.p = (typeof fetch === 'function' ? fetch(direct) : Promise.reject(new Error('no fetch')))
    .then(r => { if (!r.ok) throw new Error('HTTP ' + r.status); return r.blob(); })
    .then(bl => { b.url = URL.createObjectURL(bl.type ? bl : new Blob([bl], { type: 'audio/mpeg' })); return b.url; })
    .catch(e => { MUSIC.lastError = 'fetch ' + t.file + ': ' + (e && e.message || e); b.url = direct; return direct; }); // element streams it itself
  blobs.set(t.file, b);
  if (blobs.size > 4) { // drop the least recently used blob that no deck is playing
    const busy = new Set(decks.map(d => d.file));
    const old = [...blobs.entries()].filter(([f]) => !busy.has(f) && f !== t.file).sort((a, c) => a[1].used - c[1].used)[0];
    if (old) { blobs.delete(old[0]); if (old[1].url && old[1].url.startsWith('blob:')) URL.revokeObjectURL(old[1].url); }
  }
  return b.p;
}

// ------------------------------------------------------------------ audio graph
const SILENT = (() => { // 0.05 s of silence as a WAV data URI (unlocks <audio> elements inside the first tap)
  const n = 1102, buf = new Uint8Array(44 + n), dv = new DataView(buf.buffer), s = (o, str) => { for (let i = 0; i < str.length; i++) buf[o + i] = str.charCodeAt(i); };
  s(0, 'RIFF'); dv.setUint32(4, 36 + n, true); s(8, 'WAVEfmt '); dv.setUint32(16, 16, true); dv.setUint16(20, 1, true); dv.setUint16(22, 1, true);
  dv.setUint32(24, 22050, true); dv.setUint32(28, 22050, true); dv.setUint16(32, 1, true); dv.setUint16(34, 8, true); s(36, 'data'); dv.setUint32(40, n, true);
  buf.fill(128, 44); let bin = ''; for (let i = 0; i < buf.length; i++) bin += String.fromCharCode(buf[i]);
  return 'data:audio/wav;base64,' + btoa(bin);
})();

function biquad(type, f, q, g) { const b = AC.createBiquadFilter(); b.type = type; b.frequency.value = f; if (q != null) b.Q.value = q; if (g != null) b.gain.value = g; return b; }
function buildGraph() {
  const g = {};
  g.bus = AC.createGain();                                     // decks + echoes sum here
  g.punch = biquad('lowshelf', 110, null, 0);                  // landing bump
  g.iLow = biquad('lowshelf', 180, null, 0);                   // intensity
  g.iHigh = biquad('highshelf', 3500, null, 0);
  g.nLow = biquad('lowshelf', 220, null, 0);                   // night
  g.nHigh = biquad('highshelf', 2800, null, 0);
  g.nLP = biquad('lowpass', 20000, 0.5);
  g.air = biquad('lowpass', 20000, 0.7);                       // airborne sweep / countdown
  g.duck = AC.createGain();                                    // air / countdown duck, intensity level
  g.vol = AC.createGain(); g.vol.gain.value = wantVol * wantVol;
  g.bus.connect(g.punch); g.punch.connect(g.iLow); g.iLow.connect(g.iHigh); g.iHigh.connect(g.nLow); g.nLow.connect(g.nHigh);
  g.nHigh.connect(g.nLP); g.nLP.connect(g.air); g.air.connect(g.duck); g.duck.connect(g.vol); g.vol.connect(AC.destination);
  // echo bus (dotted-eighth delay, filtered, with feedback)
  g.dIn = AC.createGain(); g.delay = AC.createDelay(2); g.delay.delayTime.value = 0.35; g.fb = AC.createGain(); g.fb.gain.value = 0.38;
  g.dHP = biquad('highpass', 350, 0.7); g.dLP = biquad('lowpass', 5000, 0.7); g.dOut = AC.createGain(); g.dOut.gain.value = 0.8;
  g.dIn.connect(g.delay); g.delay.connect(g.dHP); g.dHP.connect(g.dLP); g.dLP.connect(g.fb); g.fb.connect(g.delay); g.dLP.connect(g.dOut); g.dOut.connect(g.bus);
  // stingers go after the air filter so they stay crisp
  g.fx = AC.createGain(); g.fx.gain.value = 1; g.fx.connect(g.vol);
  const n = AC.sampleRate * 1.5; g.noise = AC.createBuffer(1, n, AC.sampleRate); const d = g.noise.getChannelData(0); for (let i = 0; i < n; i++) d[i] = Math.random() * 2 - 1;
  return g;
}
function makeDeck(i, plain) {
  const el = new Audio(); el.preload = 'auto'; el.crossOrigin = 'anonymous'; el.setAttribute('playsinline', ''); el.loop = false;
  const d = { i, el, file: null, t: null, src: null, gain: null, hp: null, lp: null, send: null, startedAt: 0, token: 0, fadingOut: false, tape: 0, fallbackVol: 0, fallbackTarget: 0 };
  if (G && !plain) {
    try {
      d.src = AC.createMediaElementSource(el);
      d.hp = biquad('highpass', 10, 0.7); d.lp = biquad('lowpass', 20000, 0.7); d.gain = AC.createGain(); d.gain.gain.value = 0; d.send = AC.createGain(); d.send.gain.value = 0;
      d.src.connect(d.hp); d.hp.connect(d.lp); d.lp.connect(d.gain); d.gain.connect(G.bus); d.lp.connect(d.send); d.send.connect(G.dIn);
    } catch (e) { MUSIC.lastError = 'mediaElementSource: ' + (e && e.message || e); d.src = null; }
  }
  el.addEventListener('ended', () => { if (cur === d) advance(true); });
  el.addEventListener('error', () => { if (cur === d && d.file) { MUSIC.lastError = 'audio error ' + d.file + ' ' + (el.error && el.error.code); advance(true); } });
  return d;
}
const graphed = d => !!(d.src && d.gain);
function ramp(p, v, t0, dur) { p.cancelScheduledValues(t0); p.setValueAtTime(p.value, t0); p.linearRampToValueAtTime(v, t0 + Math.max(0.01, dur)); }
function expRamp(p, v, t0, dur) { p.cancelScheduledValues(t0); p.setValueAtTime(Math.max(1, p.value), t0); p.exponentialRampToValueAtTime(Math.max(1, v), t0 + Math.max(0.01, dur)); }
function curve(p, from, to, t0, dur) { // equal-power fade
  const N = 24, c = new Float32Array(N);
  for (let i = 0; i < N; i++) { const x = i / (N - 1); c[i] = to < from ? to + (from - to) * Math.cos(x * Math.PI / 2) : from + (to - from) * Math.sin(x * Math.PI / 2); }
  c[N - 1] = to;
  p.cancelScheduledValues(t0); p.setValueAtTime(from, t0);
  try { p.setValueCurveAtTime(c, t0 + 0.005, dur); } catch (e) { p.linearRampToValueAtTime(to, t0 + dur); }
}
function playEl(d) {
  const p = d.el.play();
  if (p && p.catch) p.catch(e => { if (e && e.name === 'NotAllowedError') needGesture = true; else if (e && e.name !== 'AbortError') MUSIC.lastError = 'play: ' + (e.message || e); });
}

// ------------------------------------------------------------------ transport
function start(t, opts) {
  opts = opts || {};
  if (!AC || !t) return;
  if (cur && cur.t === t && !opts.restart) return;
  // a deck that is still loading is simply re-targeted; otherwise use the idle deck
  const d = cur && cur.file && !cur.loaded ? cur : (decks[0] === cur ? decks[1] : decks[0]);
  const token = ++d.token;
  d.t = t; d.file = t.file; d.fadingOut = false; d.loaded = false;
  pendingDistrict = null;
  if (recent[recent.length - 1] !== t.id) { recent.push(t.id); if (recent.length > 4) recent.shift(); }
  const xf = opts.xf || XF;
  cur = d;
  load(t).then(url => {
    if (d.token !== token) return;
    resetDeck(d);
    d.el.src = url; d.el.currentTime = 0; d.el.playbackRate = 1;
    const go = () => {
      if (d.token !== token || d.loaded) return; d.loaded = true;
      d.startedAt = AC.currentTime;
      const now = AC.currentTime;
      if (graphed(d)) {
        curve(d.gain.gain, 0, 1, now, xf);
        d.lp.frequency.cancelScheduledValues(now); d.lp.frequency.setValueAtTime(opts.cut ? 20000 : 380, now);
        if (!opts.cut) d.lp.frequency.exponentialRampToValueAtTime(20000, now + xf * 0.9);
        d.hp.frequency.setValueAtTime(10, now);
        G.delay.delayTime.setTargetAtTime(clamp(0.75 * 60 / t.bpm, 0.12, 1.5), now, 0.05);
      } else { d.fallbackTarget = 1; }
      for (const o of decks) if (o !== d && o.loaded && !o.fadingOut) fadeOut(o, xf, opts.out || 'sweep');
      announce(t);
    };
    d.el.addEventListener('playing', go, { once: true });
    setTimeout(() => { if (d.token === token && !d.loaded && !d.el.paused) go(); }, 2500);
    if (!userPaused && !hidden) playEl(d);
  });
}
function resetDeck(d) {
  if (graphed(d)) { const now = AC.currentTime; d.gain.gain.cancelScheduledValues(now); d.gain.gain.setValueAtTime(0, now); d.send.gain.cancelScheduledValues(now); d.send.gain.setValueAtTime(0, now); }
  else { d.fallbackVol = 0; d.fallbackTarget = 0; try { d.el.volume = 0; } catch (e) { /* */ } }
  if (d.tape) { clearInterval(d.tape); d.tape = 0; }
  try { d.el.pause(); } catch (e) { /* */ }
}
function fadeOut(d, xf, style) {
  d.fadingOut = true; const token = d.token;
  if (graphed(d)) {
    const now = AC.currentTime;
    curve(d.gain.gain, d.gain.gain.value, 0, now, xf);
    if (style === 'sweep') expRamp(d.hp.frequency, 900, now, xf * 0.85);
    if (style !== 'cut') { ramp(d.send.gain, 0.45, now, xf * 0.4); d.send.gain.linearRampToValueAtTime(0, now + xf); } // echo-out tail
  } else d.fallbackTarget = 0;
  setTimeout(() => { if (d.token === token && d !== cur) { try { d.el.pause(); } catch (e) { /* */ } } }, (xf + 0.4) * 1000);
}
function tapeStop(d, dur) { // vinyl/tape stop on a deck (for 'lose')
  if (!d || d.tape) return;
  try { d.el.preservesPitch = false; d.el.webkitPreservesPitch = false; d.el.mozPreservesPitch = false; } catch (e) { /* */ }
  const t0 = performance.now();
  d.tape = setInterval(() => {
    const k = (performance.now() - t0) / (dur * 1000);
    if (k >= 1) { clearInterval(d.tape); d.tape = 0; try { d.el.pause(); d.el.playbackRate = 1; } catch (e) { /* */ } return; }
    try { d.el.playbackRate = Math.max(0.25, 1 - 0.8 * k * k); } catch (e) { /* */ }
  }, 40);
  if (graphed(d)) ramp(d.gain.gain, 0, AC.currentTime + dur * 0.5, dur * 0.5);
}
function nextFor(t) {
  if (t && t.loop) return t;
  const pool = wantNight ? NIGHT_POOL : DAY_POOL;
  const options = pool.filter(id => id !== (t && t.id) && recent.indexOf(id) < 0);
  const list = options.length ? options : pool.filter(id => id !== (t && t.id));
  return BY[list[Math.floor(Math.random() * list.length)]];
}
function advance(now) { if (!cur || !cur.t) return; start(nextFor(cur.t), { restart: true, xf: now ? 0.6 : XF }); }
function announce(t) {
  const i = info(t);
  try { if (typeof MUSIC.onTrack === 'function') MUSIC.onTrack(i); } catch (e) { /* */ }
  try { window.dispatchEvent(new CustomEvent('music-track', { detail: i })); } catch (e) { /* */ }
}
function tick() {
  if (!AC || !cur) return;
  if (!graphed(cur)) for (const d of decks) { // fallback fades with element volume (iOS ignores it: hard switches there)
    d.fallbackVol += clamp(d.fallbackTarget - d.fallbackVol, -0.05, 0.05); try { d.el.volume = clamp(d.fallbackVol * wantVol, 0, 1); } catch (e) { /* */ }
  }
  if (userPaused || hidden) return;
  if (cdT > 0 && performance.now() > cdT) { cdT = 0; release(0.2); }
  const el = cur.el, dur = el.duration;
  if (cur.loaded && !el.paused && isFinite(dur) && dur > 10) {
    const left = dur - el.currentTime;
    if (left < 25) { const n = nextFor(cur.t); if (n) load(n); }   // prefetch the next song's mp3
    if (left < XF + 0.4) advance(false);
  }
  if (pendingDistrict && cur.loaded && AC.currentTime - cur.startedAt >= DWELL_O.v) { const t = pendingDistrict; pendingDistrict = null; start(t); }
}

// ------------------------------------------------------------------ effects
function release(tc) { // back to normal after air / countdown
  if (!G) return; const now = AC.currentTime;
  G.air.frequency.cancelScheduledValues(now); G.air.frequency.setTargetAtTime(20000, now, tc);
  G.air.Q.cancelScheduledValues(now); G.air.Q.setTargetAtTime(0.7, now, tc);
  G.duck.gain.cancelScheduledValues(now); G.duck.gain.setTargetAtTime(levelK(), now, tc);
}
const levelK = () => 0.86 + 0.14 * wantK;
function applyIntensity() {
  if (!G) return; const now = AC.currentTime, k = wantK;
  G.iHigh.gain.setTargetAtTime(-5 * (1 - k), now, 0.4);
  G.iLow.gain.setTargetAtTime(-1.5 + 3 * k, now, 0.4);
  if (!air && !cdT) G.duck.gain.setTargetAtTime(levelK(), now, 0.4);
}
function applyNight() {
  if (!G) return; const now = AC.currentTime, n = wantNight;
  G.nLow.gain.setTargetAtTime(n ? 2.5 : 0, now, 0.8);
  G.nHigh.gain.setTargetAtTime(n ? -4.5 : 0, now, 0.8);
  G.nLP.frequency.setTargetAtTime(n ? 8000 : 20000, now, 0.8);
}
function noiseHit(t0, dur, type, f0, f1, q) {
  const s = AC.createBufferSource(); s.buffer = G.noise;
  const f = biquad(type, f0, q || 1); const g = AC.createGain();
  if (f1 && f1 !== f0) f.frequency.exponentialRampToValueAtTime(f1, t0 + dur);
  g.gain.setValueAtTime(0.0001, t0);
  s.connect(f); f.connect(g); g.connect(G.fx);
  return { g, go() { s.start(t0, Math.random() * 0.1); s.stop(t0 + dur + 0.05); } };
}
function crash(amt) { const t0 = AC.currentTime + 0.005, h = noiseHit(t0, 1.4, 'highpass', 5000, 5000, 0.5); h.g.gain.linearRampToValueAtTime(0.09 * amt, t0 + 0.006); h.g.gain.exponentialRampToValueAtTime(0.0005, t0 + 1.4); h.go(); }
function riser(amt, dur) { const t0 = AC.currentTime + 0.005, h = noiseHit(t0, dur, 'bandpass', 600, 7000, 2.5); h.g.gain.exponentialRampToValueAtTime(0.06 * amt + 0.0001, t0 + dur * 0.9); h.g.gain.linearRampToValueAtTime(0, t0 + dur); h.go(); }
function echoThrow(amt, beats) {
  if (!cur || !graphed(cur)) return; const now = AC.currentTime, beat = 60 / (cur.t ? cur.t.bpm : 120);
  const s = cur.send.gain; s.cancelScheduledValues(now); s.setValueAtTime(s.value, now); s.linearRampToValueAtTime(0.25 + 0.35 * amt, now + 0.02); s.setValueAtTime(0.25 + 0.35 * amt, now + beat * (beats || 0.5)); s.linearRampToValueAtTime(0, now + beat * (beats || 0.5) + 0.05);
}
function slam(amt) {
  const now = AC.currentTime, p = G.punch.gain; p.cancelScheduledValues(now); p.setValueAtTime(0, now); p.linearRampToValueAtTime(3 + 3 * amt, now + 0.02); p.setTargetAtTime(0, now + 0.05, 0.12);
}
function hit(kind, amt) {
  if (!G || AC.state !== 'running' || userPaused) return;
  amt = clamp(amt == null || isNaN(+amt) ? 0.6 : +amt, 0, 1);
  const now = AC.currentTime;
  switch (kind) {
    case 'trick': echoThrow(amt, amt > 0.7 ? 1 : 0.5); if (amt > 0.75) crash(0.6 * amt); break;
    case 'land': slam(amt); break;
    case 'boost': riser(0.8, 0.55); echoThrow(0.5, 0.5); break;
    case 'countdown':
      cdT = performance.now() + 1600;
      G.air.frequency.cancelScheduledValues(now); G.air.frequency.setTargetAtTime(1400, now, 0.06);
      G.duck.gain.cancelScheduledValues(now); G.duck.gain.setTargetAtTime(0.6, now, 0.06); break;
    case 'go': cdT = 0; release(0.02); slam(1); crash(1); break;
    case 'win': crash(1); break;
    case 'lose': { // tape-stop whatever song is still audible (play('results') usually comes just before this)
      const old = decks.find(d => d !== cur && d.loaded && d.file && !d.el.paused) || (cur && cur.t && !cur.t.loop && cur.loaded ? cur : null);
      if (old) tapeStop(old, 0.9); break; }
    default: echoThrow(amt * 0.6, 0.5);
  }
}

// ------------------------------------------------------------------ lifecycle
function tryResume() { if (AC && AC.state !== 'running' && AC.state !== 'closed' && !hidden) { const p = AC.resume(); if (p && p.catch) p.catch(() => { }); } }
function unlockEls() { // inside a user gesture: play() each idle element once so iOS lets us start it later from code
  for (const d of decks) {
    if (d === cur && d.file) { if (d.loaded && !userPaused && !hidden && d.el.paused) playEl(d); continue; }
    if (d.file) continue;
    try { d.el.src = SILENT; const p = d.el.play(); if (p && p.then) p.then(() => { if (!d.file) d.el.pause(); }).catch(() => { }); } catch (e) { /* */ }
  }
  needGesture = false;
}
function onGesture() {
  if (userPaused) return;
  tryResume();
  if (needGesture) { unlockEls(); for (const d of decks) if (d.file && !d.fadingOut && d.el.paused && d === cur) playEl(d); }
}
function pauseAll() { for (const d of decks) { if (d.tape) { clearInterval(d.tape); d.tape = 0; } try { d.el.pause(); } catch (e) { /* */ } } }
function resumeAll() { tryResume(); if (cur && cur.file && !cur.fadingOut) playEl(cur); }

const safe = fn => function () { try { return fn.apply(null, arguments); } catch (e) { MUSIC.lastError = String(e && e.message || e); } };
const MUSIC = {
  tracks: TRACKS.map(t => ({ id: t.id, title: t.title, artist: t.artist, bpm: Math.round(t.bpm), style: t.style, file: 'music/' + t.file + '.mp3' })),
  lastError: '', onTrack: null,
  get ctx() { return AC; },
  get current() { return cur && cur.t ? info(cur.t) : null; },
  get state() { return AC ? AC.state : 'none'; },
  get base() { return base; }, set base(v) { base = String(v || ''); },
  trackFor: id => info(trackFor(id)),
  init: safe(existing => {
    if (!AC) {
      const C = window.AudioContext || window.webkitAudioContext;
      if (existing && typeof existing.createGain === 'function') AC = existing;
      else if (C) { try { AC = new C({ latencyHint: 'playback' }); } catch (e) { AC = new C(); } }
      if (!AC) return null;
      try { G = buildGraph(); } catch (e) { G = null; MUSIC.lastError = 'graph: ' + (e && e.message || e); }
      decks = [makeDeck(0), makeDeck(1)];
      if (!decks.every(graphed)) decks = [makeDeck(0, true), makeDeck(1, true)]; // no WebAudio routing: play the elements directly
      applyIntensity(); applyNight();
      timer = setInterval(safe(tick), 100);
      ['touchend', 'pointerup', 'click', 'keydown'].forEach(ev => document.addEventListener(ev, safe(onGesture), { capture: true, passive: true }));
      document.addEventListener('visibilitychange', safe(() => {
        hidden = document.hidden;
        if (hidden) { pauseAll(); if (AC.state === 'running' && AC.suspend) AC.suspend().catch(() => { }); }
        else if (!userPaused) resumeAll();
      }));
      window.addEventListener('pagehide', () => { try { pauseAll(); } catch (e) { /* */ } });
      AC.addEventListener && AC.addEventListener('statechange', () => { if (AC.state !== 'running' && !hidden && !userPaused) setTimeout(tryResume, 300); }); // iOS 'interrupted'
      try { const b = AC.createBuffer(1, 1, 22050), s = AC.createBufferSource(); s.buffer = b; s.connect(AC.destination); s.start(0); } catch (e) { /* */ }
      unlockEls();
      if (wantId) start(trackFor(wantId));
      else load(BY.menu);
    } else { unlockEls(); }
    tryResume();
    return AC;
  }),
  play: safe(id => {
    wantId = id == null ? 'menu' : id;
    const t = trackFor(wantId);
    if (!AC) { load(t); return info(t); }
    if (cur && cur.t === t) { pendingDistrict = null; if (cur.loaded && cur.el.paused && !userPaused && !hidden) playEl(cur); return info(t); }
    // roaming between districts: let the current song breathe before swapping
    if (!EVENT_IDS[wantId] && cur && cur.t && isRoam(cur.t) && cur.loaded && AC.currentTime - cur.startedAt < DWELL_O.v) { pendingDistrict = t; load(t); return info(t); }
    const ev = EVENT_IDS[wantId];
    start(t, { xf: ev ? 1.3 : XF, out: wantId === 'results' ? 'echo' : 'sweep' });
    return info(t);
  }),
  setIntensity: safe(k => { wantK = clamp(+k || 0, 0, 1); applyIntensity(); }),
  setAir: safe(on => {
    on = !!on; if (!G || on === air) { air = on; return; } air = on; const now = AC.currentTime;
    if (on) {
      G.air.frequency.cancelScheduledValues(now); G.air.frequency.setValueAtTime(G.air.frequency.value, now); G.air.frequency.exponentialRampToValueAtTime(650, now + 0.7);
      G.air.Q.setTargetAtTime(3.5, now, 0.2); G.duck.gain.setTargetAtTime(levelK() * 0.8, now, 0.25);
    } else { release(0.015); slam(0.6); }
  }),
  hit: safe(hit),
  setNight: safe(on => {
    on = !!on; const changed = on !== wantNight; wantNight = on; applyNight();
    if (changed && AC && cur && cur.t && isRoam(cur.t) && wantId !== 'race') { // swap to a night (or day) song
      const t = wantId && !EVENT_IDS[wantId] ? trackFor(wantId) : nextFor(cur.t);
      if (t && t !== cur.t) start(t);
    }
  }),
  setVolume: safe(v => { wantVol = clamp(+v, 0, 1); if (G) G.vol.gain.setTargetAtTime(wantVol * wantVol, AC.currentTime, 0.05); }),
  pause: safe(() => { userPaused = true; pauseAll(); }),
  resume: safe(() => { userPaused = false; resumeAll(); }),
  stop: safe(() => { wantId = null; pendingDistrict = null; for (const d of decks) { d.token++; d.file = null; d.t = null; resetDeck(d); } cur = null; }),
  get _debug() { return { decks: decks.map(d => ({ file: d.file, paused: d.el.paused, time: d.el.currentTime, dur: d.el.duration, gain: d.gain ? d.gain.gain.value : d.fallbackVol, fadingOut: d.fadingOut, loaded: d.loaded, rate: d.el.playbackRate })), cur: cur && cur.file, pending: pendingDistrict && pendingDistrict.id, blobs: [...blobs.keys()], air: G && G.air.frequency.value, needGesture, graphed: decks.every(graphed) }; },
  get _els() { return decks.map(d => d.el); }, // test hook
  get _out() { return G ? G.vol : null; }, // test hook: the music master node
  _set(o) { if (o && o.dwell != null) DWELL_O.v = +o.dwell; }, // test hook
};
window.MUSIC = MUSIC;
})();
