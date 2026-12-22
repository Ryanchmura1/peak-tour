// music.js — Peak Tour radio (v9). Four original radio stations stream real songs from music/<station>/<n>.mp3
// (original tracks generated for the game). Songs play through to the end, then the station's next song (shuffled, no
// repeats until the whole station has played). Changing station or skipping plays a radio-tuning effect: a burst of
// static, a band-passed "AM" sweep with a tuning whistle, then the new song comes into focus.
// window.MUSIC: init(existingCtx?), ctx, stations, station, setStation(id), next(), play(id), setIntensity(k), setAir(on),
//               hit(kind, amt), setNight(on), setVolume(v), pause(), resume(), stop(), tracks, current, onTrack,
//               trackFor(id), lastError, state, base
// play(id) never changes the song: districts/race are ignored, 'results' ducks a little, 'menu' restores.
// Memory: songs are fetched as compressed mp3 blobs (~2–2.5 MB each, at most 3 cached) and played by <audio> elements
// routed through WebAudio; nothing is decoded to PCM up front.
(() => {
'use strict';
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;

// ------------------------------------------------------------------ the stations
// Station/artist/song names are original and fictional. A station with no songs is left out of MUSIC.stations.
const ALL_STATIONS = [
  { id: 'rock', name: 'KRSH 98.1 Rock', freq: '98.1 FM', tag: 'Loud riffs for steep lines', songs: [
    { file: 'rock/1', title: 'Double Black Diamond', artist: 'The Frostbite Kids', bpm: 200, style: 'melodic skate punk' },
    { file: 'rock/2', title: 'Chairlift Swagger', artist: 'Rusty Lugnut Revival', bpm: 132, style: 'garage alt-rock' },
    { file: 'rock/3', title: 'Bluebird Forever', artist: 'Summit Season', bpm: 168, style: 'pop-punk anthem' },
    { file: 'rock/4', title: 'Downhill or Die', artist: 'Black Ice Brigade', bpm: 210, style: 'hardcore skate punk' },
    { file: 'rock/5', title: 'Slush Gulch Shakedown', artist: 'Mudflap Royale', bpm: 100, style: 'heavy funk rock' },
  ] },
  { id: 'house', name: 'Deep Freeze 104.5', freq: '104.5 FM', tag: 'House music all night on the mountain', songs: [
    { file: 'house/1', title: 'Floodlights', artist: 'The Midnight Groomers', bpm: 118, style: 'dark electro house' },
    { file: 'house/2', title: 'Signal Ridge', artist: 'Static Avalanche', bpm: 126, style: 'electro / dance-punk' },
    { file: 'house/3', title: 'Après Filtre', artist: 'Duo Glacé', bpm: 124, style: 'French-touch filter house' },
    { file: 'house/4', title: 'Sunny Side Lodge', artist: 'Marisol & the Mittens', bpm: 122, style: 'piano disco house' },
    { file: 'house/5', title: 'Kicker Science', artist: 'Sector Snowblind', bpm: 128, style: 'big beat / electro' },
  ] },
  { id: 'rap', name: 'The Lift Line 91.7', freq: '91.7 FM', tag: 'Beats and breaks from the base lodge', songs: [
    { file: 'rap/1', title: 'Cold Cuts', artist: 'DJ Snowdrift & the Rail Kids', bpm: 92, style: 'boom-bap instrumental' },
    { file: 'rap/2', title: 'Chairlift Strut', artist: 'Velvet Snowcat', bpm: 105, style: 'breakbeat / turntablism' },
  ] },
  { id: 'country', name: 'Timberline Country 101.3', freq: '101.3 FM', tag: 'Twang from the high country', songs: [] },
];
ALL_STATIONS.forEach(s => s.songs.forEach((t, i) => { t.id = t.file; t.station = s.id; t.n = i; }));
const STATIONS = ALL_STATIONS.filter(s => s.songs.length);
const ST = {}; STATIONS.forEach(s => { ST[s.id] = s; });
const SONGS = []; STATIONS.forEach(s => s.songs.forEach(t => SONGS.push(t)));
const BY = {}; SONGS.forEach(t => { BY[t.id] = t; });
const DEFAULT_STATION = 'house';

let AC = null, G = null, decks = [], cur = null, timer = 0, wantVol = 0.8, wantK = 0.6, wantNight = false, wantId = null;
let userPaused = false, hidden = false, air = false, cdT = 0, needGesture = false, base = 'music/', started = false;
let station = DEFAULT_STATION, upNext = null, tuning = null, results = false;
const bags = {}, lastPlayed = {};             // shuffled play order per station
const blobs = new Map();                       // file -> {url, p, used}

// ------------------------------------------------------------------ shuffle (no repeats until the station has played everything)
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); const x = a[i]; a[i] = a[j]; a[j] = x; } return a; }
function peekNext(sid) {
  const s = ST[sid]; if (!s) return null;
  let bag = bags[sid];
  if (!bag || !bag.length) {
    bag = bags[sid] = shuffle(s.songs.slice());
    if (bag.length > 1 && bag[0] === lastPlayed[sid]) bag.push(bag.shift()); // never the same song twice in a row
  }
  return bag[0];
}
function takeNext(sid) { const t = peekNext(sid); if (t) { bags[sid].shift(); lastPlayed[sid] = t; } return t; }

function info(t) {
  if (!t) return null; const s = ST[t.station];
  return { id: t.id, title: t.title, artist: t.artist, bpm: t.bpm, style: t.style, station: t.station, stationName: s ? s.name : '', freq: s ? s.freq : '', file: 'music/' + t.file + '.mp3' };
}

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
  while (blobs.size > 3) { // drop the least recently used blob that no deck is using
    const busy = new Set(decks.map(d => d.file));
    const old = [...blobs.entries()].filter(([f]) => !busy.has(f) && f !== t.file).sort((a, c) => a[1].used - c[1].used)[0];
    if (!old) break;
    blobs.delete(old[0]); if (old[1].url && old[1].url.startsWith('blob:')) URL.revokeObjectURL(old[1].url);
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
  // radio tuner: dry path, plus a band-passed, slightly crushed "AM" path that is faded in while tuning
  g.tDry = AC.createGain(); g.tWet = AC.createGain(); g.tWet.gain.value = 0;
  g.tBP = biquad('bandpass', 1200, 2.2); g.tHP = biquad('highpass', 300, 0.7);
  g.tSh = AC.createWaveShaper(); { const n = 1024, c = new Float32Array(n); for (let i = 0; i < n; i++) { const x = i / (n - 1) * 2 - 1; c[i] = Math.tanh(2.6 * x) / Math.tanh(2.6); } g.tSh.curve = c; }
  g.tSum = AC.createGain();
  g.bus.connect(g.tDry); g.tDry.connect(g.tSum);
  g.bus.connect(g.tHP); g.tHP.connect(g.tBP); g.tBP.connect(g.tSh); g.tSh.connect(g.tWet); g.tWet.connect(g.tSum);
  g.punch = biquad('lowshelf', 110, null, 0);                  // landing bump
  g.iLow = biquad('lowshelf', 180, null, 0);                   // intensity
  g.iHigh = biquad('highshelf', 3500, null, 0);
  g.nLow = biquad('lowshelf', 220, null, 0);                   // night
  g.nHigh = biquad('highshelf', 2800, null, 0);
  g.nLP = biquad('lowpass', 20000, 0.5);
  g.air = biquad('lowpass', 20000, 0.7);                       // airborne sweep / countdown
  g.duck = AC.createGain();                                    // air / countdown duck, intensity level
  g.scene = AC.createGain();                                   // results duck
  g.vol = AC.createGain(); g.vol.gain.value = wantVol * wantVol;
  g.tSum.connect(g.punch); g.punch.connect(g.iLow); g.iLow.connect(g.iHigh); g.iHigh.connect(g.nLow); g.nLow.connect(g.nHigh);
  g.nHigh.connect(g.nLP); g.nLP.connect(g.air); g.air.connect(g.duck); g.duck.connect(g.scene); g.scene.connect(g.vol); g.vol.connect(AC.destination);
  // echo bus (dotted-eighth delay, filtered, with feedback)
  g.dIn = AC.createGain(); g.delay = AC.createDelay(2); g.delay.delayTime.value = 0.35; g.fb = AC.createGain(); g.fb.gain.value = 0.38;
  g.dHP = biquad('highpass', 350, 0.7); g.dLP = biquad('lowpass', 5000, 0.7); g.dOut = AC.createGain(); g.dOut.gain.value = 0.8;
  g.dIn.connect(g.delay); g.delay.connect(g.dHP); g.dHP.connect(g.dLP); g.dLP.connect(g.fb); g.fb.connect(g.delay); g.dLP.connect(g.dOut); g.dOut.connect(g.bus);
  // stingers + radio static go after the air filter so they stay crisp
  g.fx = AC.createGain(); g.fx.gain.value = 1; g.fx.connect(g.vol);
  const sr = AC.sampleRate, n = sr * 1.5; g.noise = AC.createBuffer(1, n, sr); const d = g.noise.getChannelData(0); for (let i = 0; i < n; i++) d[i] = Math.random() * 2 - 1;
  // radio static: hiss with a wobbling level plus sparse crackles and pops (2 s, looped)
  const m = sr * 2; g.static = AC.createBuffer(1, m, sr); const sd = g.static.getChannelData(0);
  let lvl = 0.5, lp = 0;
  for (let i = 0; i < m; i++) {
    if (i % 256 === 0) lvl = clamp(lvl + (Math.random() - 0.5) * 0.35, 0.18, 1);
    const w = Math.random() * 2 - 1; lp += (w - lp) * 0.55;
    let v = lp * lvl * 0.55;
    if (Math.random() < 0.0009) v += (Math.random() < 0.5 ? -1 : 1) * (0.6 + Math.random() * 0.4); // crackle
    sd[i] = clamp(v, -1, 1);
  }
  for (let i = 0; i < 64; i++) { const k = i / 64; sd[i] *= k; sd[m - 1 - i] *= k; } // seamless loop
  return g;
}
function makeDeck(i, plain) {
  const el = new Audio(); el.preload = 'auto'; el.crossOrigin = 'anonymous'; el.setAttribute('playsinline', ''); el.loop = false;
  const d = { i, el, file: null, t: null, src: null, gain: null, hp: null, lp: null, send: null, startedAt: 0, token: 0, fadingOut: false, wobble: 0, fallbackVol: 0, fallbackTarget: 0, loaded: false };
  if (G && !plain) {
    try {
      d.src = AC.createMediaElementSource(el);
      d.hp = biquad('highpass', 10, 0.7); d.lp = biquad('lowpass', 20000, 0.7); d.gain = AC.createGain(); d.gain.gain.value = 0; d.send = AC.createGain(); d.send.gain.value = 0;
      d.src.connect(d.hp); d.hp.connect(d.lp); d.lp.connect(d.gain); d.gain.connect(G.bus); d.lp.connect(d.send); d.send.connect(G.dIn);
    } catch (e) { MUSIC.lastError = 'mediaElementSource: ' + (e && e.message || e); d.src = null; }
  }
  el.addEventListener('ended', () => { if (cur === d && !tuning) advance(); });
  el.addEventListener('error', () => { if (cur === d && d.file && !tuning) { MUSIC.lastError = 'audio error ' + d.file + ' ' + (el.error && el.error.code); advance(); } });
  return d;
}
const graphed = d => !!(d.src && d.gain);
function ramp(p, v, t0, dur) { p.cancelScheduledValues(t0); p.setValueAtTime(p.value, t0); p.linearRampToValueAtTime(v, t0 + Math.max(0.01, dur)); }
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
// start(t, {xf, onLive}) plays song t on the idle deck and fades the other deck out.
function start(t, opts) {
  opts = opts || {};
  if (!AC || !t) return;
  const d = cur && cur.file && !cur.loaded ? cur : (decks[0] === cur ? decks[1] : decks[0]); // re-target a deck still loading
  const token = ++d.token;
  d.t = t; d.file = t.file; d.fadingOut = false; d.loaded = false;
  const xf = opts.xf != null ? opts.xf : 0.4;
  const prev = cur; cur = d; started = true;
  if (opts.fadePrev && prev && prev !== d && prev.loaded && !prev.fadingOut) fadeOut(prev, opts.fadePrev);
  load(t).then(url => {
    if (d.token !== token) return;
    resetDeck(d);
    d.el.src = url; d.el.currentTime = 0; d.el.playbackRate = 1;
    const go = () => {
      if (d.token !== token || d.loaded) return; d.loaded = true;
      const now = AC.currentTime; d.startedAt = now;
      if (graphed(d)) {
        curve(d.gain.gain, 0, 1, now, xf);
        d.lp.frequency.cancelScheduledValues(now); d.lp.frequency.setValueAtTime(20000, now);
        d.hp.frequency.cancelScheduledValues(now); d.hp.frequency.setValueAtTime(10, now);
        G.delay.delayTime.setTargetAtTime(clamp(0.75 * 60 / (t.bpm || 120), 0.12, 1.5), now, 0.05);
      } else { d.fallbackTarget = 1; }
      for (const o of decks) if (o !== d && o.loaded && !o.fadingOut) fadeOut(o, xf);
      if (opts.onLive) opts.onLive(d);
      announce(t);
    };
    d.el.addEventListener('playing', go, { once: true });
    setTimeout(() => { if (d.token === token && !d.loaded && !d.el.paused) go(); }, 2500);
    if (!userPaused && !hidden) playEl(d);
  });
  upNext = peekNext(t.station) === t ? null : peekNext(t.station);
}
function resetDeck(d) {
  if (graphed(d)) { const now = AC.currentTime; d.gain.gain.cancelScheduledValues(now); d.gain.gain.setValueAtTime(0, now); d.send.gain.cancelScheduledValues(now); d.send.gain.setValueAtTime(0, now); }
  else { d.fallbackVol = 0; d.fallbackTarget = 0; try { d.el.volume = 0; } catch (e) { /* */ } }
  if (d.wobble) { clearInterval(d.wobble); d.wobble = 0; try { d.el.playbackRate = 1; } catch (e) { /* */ } }
  try { d.el.pause(); } catch (e) { /* */ }
}
function fadeOut(d, xf) {
  d.fadingOut = true; const token = d.token;
  if (graphed(d)) { const now = AC.currentTime; curve(d.gain.gain, d.gain.gain.value, 0, now, xf); }
  else d.fallbackTarget = 0;
  setTimeout(() => { if (d.token === token && d !== cur) { try { d.el.pause(); } catch (e) { /* */ } } }, (xf + 0.4) * 1000);
}
function advance() { // the song ended: next one on the same station, back to back like a real radio
  if (!AC) return;
  start(takeNext(station), { xf: 0.25 });
}
function announce(t) {
  const i = info(t);
  try { if (typeof MUSIC.onTrack === 'function') MUSIC.onTrack(i); } catch (e) { /* */ }
  try { window.dispatchEvent(new CustomEvent('music-track', { detail: i })); } catch (e) { /* */ }
}

// ------------------------------------------------------------------ radio tuning effect
// Old song squeezes into an AM band-pass and drowns in static with a heterodyne whistle; the new song is found
// in the noise (still band-passed), then the filter opens up and the static clears.
function tune(sid, t, short) {
  if (!AC || !t) return;
  const now = AC.currentTime, tok = {};
  if (tuning) endTuneNodes(tuning, now, 0.08);
  tuning = tok;
  const dur = short ? 0.45 : 0.85;                         // minimum static time before the new song may appear
  if (G) {
    // band-pass sweep on the music bus
    ramp(G.tDry.gain, 0, now, 0.12); ramp(G.tWet.gain, 1.5, now, 0.1);
    const f = G.tBP.frequency; f.cancelScheduledValues(now); f.setValueAtTime(f.value, now);
    f.exponentialRampToValueAtTime(short ? 2600 : 3400, now + dur * 0.45); f.exponentialRampToValueAtTime(700, now + dur);
    G.tBP.Q.cancelScheduledValues(now); G.tBP.Q.setValueAtTime(3.2, now);
    // static
    const s = AC.createBufferSource(); s.buffer = G.static; s.loop = true;
    const sBP = biquad('bandpass', 2400, 0.6), sG = AC.createGain(); sG.gain.value = 0;
    s.connect(sBP); sBP.connect(sG); sG.connect(G.fx);
    sG.gain.setValueAtTime(0, now); sG.gain.linearRampToValueAtTime(short ? 0.32 : 0.42, now + 0.05);
    sBP.frequency.setValueAtTime(1500, now); sBP.frequency.exponentialRampToValueAtTime(4200, now + dur * 0.5); sBP.frequency.exponentialRampToValueAtTime(1800, now + dur);
    s.start(now, Math.random() * 1.5);
    // tuning whistle (heterodyne) gliding past the station
    const o = AC.createOscillator(), oG = AC.createGain(); o.type = 'sine';
    o.frequency.setValueAtTime(short ? 2200 : 3200, now); o.frequency.exponentialRampToValueAtTime(380, now + dur);
    oG.gain.setValueAtTime(0, now); oG.gain.linearRampToValueAtTime(0.035, now + 0.08); oG.gain.linearRampToValueAtTime(0.012, now + dur);
    o.connect(oG); oG.connect(G.fx); o.start(now);
    tok.nodes = { s, sG, o, oG };
  }
  // old song goes away under the static
  for (const d of decks) if (d.loaded && !d.fadingOut) fadeOut(d, short ? 0.3 : 0.5);
  station = sid;
  tok.t0 = performance.now();
  const t1 = performance.now() + dur * 1000;
  start(t, {
    xf: 0.35, onLive: d => {
      const wait = Math.max(0, t1 - performance.now());
      if (graphed(d) && wait > 0) { const n = AC.currentTime; d.gain.gain.cancelScheduledValues(n); d.gain.gain.setValueAtTime(0, n); curve(d.gain.gain, 0, 1, n + wait / 1000, 0.35); }
      setTimeout(() => { if (tuning === tok) clearTune(tok); }, wait);
    },
  });
  // a slow network: keep the static going, but never forever
  setTimeout(() => { if (tuning === tok) clearTune(tok); }, 6000);
  try { window.dispatchEvent(new CustomEvent('music-station', { detail: stationInfo(ST[sid]) })); } catch (e) { /* */ }
}
function endTuneNodes(tok, now, rel) {
  const n = tok.nodes; if (!n) return; tok.nodes = null;
  for (const g of [n.sG, n.oG]) { g.gain.cancelScheduledValues(now); g.gain.setValueAtTime(g.gain.value, now); g.gain.linearRampToValueAtTime(0, now + rel); }
  try { n.s.stop(now + rel + 0.05); n.o.stop(now + rel + 0.05); } catch (e) { /* */ }
}
function clearTune(tok) {
  if (tuning !== tok) return; tuning = null;
  if (!G) return; const now = AC.currentTime;
  endTuneNodes(tok, now, 0.5);
  // song comes into focus: band-pass opens up, dry path returns
  const f = G.tBP.frequency; f.cancelScheduledValues(now); f.setValueAtTime(f.value, now); f.exponentialRampToValueAtTime(1400, now + 0.5);
  G.tWet.gain.cancelScheduledValues(now); G.tWet.gain.setValueAtTime(G.tWet.gain.value, now); G.tWet.gain.linearRampToValueAtTime(0, now + 0.7);
  G.tDry.gain.cancelScheduledValues(now); G.tDry.gain.setValueAtTime(G.tDry.gain.value, now); G.tDry.gain.setValueAtTime(0, now + 0.1); G.tDry.gain.linearRampToValueAtTime(1, now + 0.8);
}
function stationInfo(s) { return s ? { id: s.id, name: s.name, freq: s.freq, tag: s.tag, songs: s.songs.map(info) } : null; }

function tick() {
  if (!AC || !cur) return;
  if (!graphed(cur)) for (const d of decks) { // fallback fades with element volume (iOS ignores it: hard switches there)
    d.fallbackVol += clamp(d.fallbackTarget - d.fallbackVol, -0.08, 0.08); try { d.el.volume = clamp(d.fallbackVol * wantVol * (results ? 0.75 : 1), 0, 1); } catch (e) { /* */ }
  }
  if (userPaused || hidden) return;
  if (cdT > 0 && performance.now() > cdT) { cdT = 0; release(0.2); }
  const el = cur.el, dur = el.duration;
  if (cur.loaded && !el.paused && isFinite(dur) && dur > 10 && !tuning) {
    const left = dur - el.currentTime;
    if (left < 30) { const n = peekNext(station); if (n && n !== cur.t) load(n); }   // prefetch the next song's mp3
    if (left < 0.3) advance();
  }
  // also warm the cache for a station change: the next song of the following station
  if (cur.loaded && !tuning && AC.currentTime - cur.startedAt > 8 && !tick.warm) {
    tick.warm = true; const s = STATIONS[(STATIONS.indexOf(ST[station]) + 1) % STATIONS.length]; if (s && s.id !== station) load(peekNext(s.id));
  }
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
  G.iHigh.gain.setTargetAtTime(-4 * (1 - k), now, 0.4);
  G.iLow.gain.setTargetAtTime(-1.5 + 3 * k, now, 0.4);
  if (!air && !cdT) G.duck.gain.setTargetAtTime(levelK(), now, 0.4);
}
function applyNight() { // night is EQ only now: warmer, a touch darker
  if (!G) return; const now = AC.currentTime, n = wantNight;
  G.nLow.gain.setTargetAtTime(n ? 2 : 0, now, 0.8);
  G.nHigh.gain.setTargetAtTime(n ? -3.5 : 0, now, 0.8);
  G.nLP.frequency.setTargetAtTime(n ? 10000 : 20000, now, 0.8);
}
function applyScene() { if (G) G.scene.gain.setTargetAtTime(results ? 0.72 : 1, AC.currentTime, 0.4); }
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
function wobble(d, dur) { // 'lose': the song sags like a stretched tape, then recovers (the radio keeps playing)
  if (!d || d.wobble) return;
  try { d.el.preservesPitch = false; d.el.webkitPreservesPitch = false; d.el.mozPreservesPitch = false; } catch (e) { /* */ }
  const t0 = performance.now();
  d.wobble = setInterval(() => {
    const k = (performance.now() - t0) / (dur * 1000);
    if (k >= 1) { clearInterval(d.wobble); d.wobble = 0; try { d.el.playbackRate = 1; } catch (e) { /* */ } return; }
    try { d.el.playbackRate = 1 - 0.35 * Math.sin(Math.PI * k); } catch (e) { /* */ }
  }, 40);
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
    case 'win': crash(1); echoThrow(0.8, 1); break;
    case 'lose': if (cur && cur.loaded) wobble(cur, 1.4); break;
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
  if (needGesture) { unlockEls(); if (cur && cur.file && !cur.fadingOut && cur.el.paused) playEl(cur); }
}
function pauseAll() { for (const d of decks) { if (d.wobble) { clearInterval(d.wobble); d.wobble = 0; } try { d.el.pause(); } catch (e) { /* */ } } }
function resumeAll() { tryResume(); if (!started) { if (AC) start(takeNext(station), { xf: 1.2 }); return; } if (cur && cur.file && !cur.fadingOut) playEl(cur); }
function startRadio() { if (AC && !started && !userPaused) start(takeNext(station), { xf: 1.2 }); }

const safe = fn => function () { try { return fn.apply(null, arguments); } catch (e) { MUSIC.lastError = String(e && e.message || e); } };
const MUSIC = {
  stations: STATIONS.map(s => ({ id: s.id, name: s.name, freq: s.freq, tag: s.tag, songs: s.songs.map(t => ({ id: t.id, title: t.title, artist: t.artist, style: t.style, file: 'music/' + t.file + '.mp3' })) })),
  tracks: SONGS.map(info),
  lastError: '', onTrack: null,
  get ctx() { return AC; },
  get station() { return station; },
  set station(id) { MUSIC.setStation(id); },
  get stationInfo() { return stationInfo(ST[station]); },
  get current() { return cur && cur.t ? info(cur.t) : null; },
  get upNext() { return info(peekNext(station)); },
  get state() { return AC ? AC.state : 'none'; },
  get base() { return base; }, set base(v) { base = String(v || ''); },
  trackFor: () => info(cur && cur.t ? cur.t : peekNext(station)),
  init: safe(existing => {
    if (!AC) {
      const C = window.AudioContext || window.webkitAudioContext;
      if (existing && typeof existing.createGain === 'function') AC = existing;
      else if (C) { try { AC = new C({ latencyHint: 'playback' }); } catch (e) { AC = new C(); } }
      if (!AC) return null;
      try { G = buildGraph(); } catch (e) { G = null; MUSIC.lastError = 'graph: ' + (e && e.message || e); }
      decks = [makeDeck(0), makeDeck(1)];
      if (!decks.every(graphed)) decks = [makeDeck(0, true), makeDeck(1, true)]; // no WebAudio routing: play the elements directly
      applyIntensity(); applyNight(); applyScene();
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
      startRadio();
    } else { unlockEls(); }
    tryResume();
    return AC;
  }),
  // The radio never changes song for districts/race. 'results'/'win'/'lose' duck a little; anything else restores.
  play: safe(id => {
    wantId = id == null ? 'menu' : String(id);
    const r = wantId === 'results' || wantId === 'win' || wantId === 'lose';
    if (r !== results) { results = r; applyScene(); }
    if (!AC) { load(peekNext(station)); return info(peekNext(station)); }
    if (!started) startRadio();
    else if (cur && cur.loaded && cur.el.paused && !userPaused && !hidden && !tuning) playEl(cur);
    return info(cur && cur.t ? cur.t : peekNext(station));
  }),
  setStation: safe(id => {
    id = String(id || '');
    if (!ST[id]) { MUSIC.lastError = 'no such station: ' + id; return false; }
    if (!AC || !started) { station = id; if (!AC) load(peekNext(id)); else startRadio(); return true; }
    if (id === station && !tuning) return true;
    tune(id, takeNext(id), false);
    return true;
  }),
  nextStation: safe(dir => { const i = STATIONS.indexOf(ST[station]), s = STATIONS[(i + (dir < 0 ? -1 : 1) + STATIONS.length) % STATIONS.length]; MUSIC.setStation(s.id); return s.id; }),
  next: safe(() => {
    if (!AC || !started) return null;
    const t = takeNext(station); tune(station, t, true); return info(t);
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
  setNight: safe(on => { wantNight = !!on; applyNight(); }),
  setVolume: safe(v => { wantVol = clamp(+v, 0, 1); if (G) G.vol.gain.setTargetAtTime(wantVol * wantVol, AC.currentTime, 0.05); }),
  pause: safe(() => { userPaused = true; pauseAll(); }),
  resume: safe(() => { userPaused = false; resumeAll(); }),
  stop: safe(() => { for (const d of decks) { d.token++; d.file = null; d.t = null; d.loaded = false; resetDeck(d); } cur = null; started = false; }),
  get _debug() { return { station, tuning: !!tuning, started, decks: decks.map(d => ({ file: d.file, paused: d.el.paused, time: d.el.currentTime, dur: d.el.duration, gain: d.gain ? d.gain.gain.value : d.fallbackVol, fadingOut: d.fadingOut, loaded: d.loaded, rate: d.el.playbackRate })), cur: cur && cur.file, bag: (bags[station] || []).map(t => t.file), blobs: [...blobs.keys()], tWet: G && G.tWet.gain.value, tDry: G && G.tDry.gain.value, needGesture, graphed: decks.every(graphed) }; },
  get _els() { return decks.map(d => d.el); }, // test hook
  get _out() { return G ? G.vol : null; },     // test hook: the music master node
};
window.MUSIC = MUSIC;
})();
