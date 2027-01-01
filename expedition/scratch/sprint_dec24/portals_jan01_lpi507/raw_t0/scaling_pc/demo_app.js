/* The page: one live network, four chapters. All numbers on screen come from engine.js. */
import * as THREE from 'three';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js';
import { UnrealBloomPass } from 'three/addons/postprocessing/UnrealBloomPass.js';
import { OutputPass } from 'three/addons/postprocessing/OutputPass.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js';

const PC = window.PC, N = PC.N, $ = (id) => document.getElementById(id), clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const CFG = await (await fetch('nets.json')).json();                        // depths, weights, momentum band
const DEPTHS = CFG.depths, reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
const C = { green: '#52BD52', red: '#ED6159', orange: '#E8A15B', blue: '#6CB0DA', purple: '#B08FD8', grey: '#A09F9B', chalk: '#EDEBE5' };      // site and paper palette
const fix = { prec: true, mom: true, lmin: CFG.lmin };

/* ---------- chapters ---------- */
const CH = [
  { id: 'pc', name: 'PC-EP', metric: 'energy', f32: false, beta: CFG.beta,
    runs: [{ n: 'PC-EP, uniform precisions', c: C.grey, o: {} }, { n: '+ equilibrated precisions', c: C.orange, o: { prec: true } }, { n: '+ heavy ball', c: C.blue, o: fix }],
    steps: [
      { t: 'A predictive coding network', cam: 'all', run: 0, b: 'It sees a digit and should draw the next one. Each vertex holds a <b class="t">value node</b>, predicted from the vertex below, and an <b class="r">error node</b>, the gap between value and prediction. In the free phase every value matches its prediction: all errors vanish and the network sits at its forward pass.' },
      { t: 'The nudged phase', cam: 'out', run: 0, play: 1, speed: 0, restart: 1, b: 'A weak spring of strength β pulls the output towards the <b class="v">label</b>. That creates <b class="r">errors</b>, and every value node descends the energy F = E + βC. At the bottom, the precision-weighted errors are the backpropagated errors, scaled by β.' },
      { t: 'Deep vertices wait', cam: 'all', run: 0, play: 1, speed: 1, restart: 1, b: 'The error travels down one vertex per step. Each <b class="r">bar</b> is the energy a vertex holds, each white mark where it must settle. With uniform precisions the landscape is a long, flat valley: the condition number grows with the gains between vertices, so early vertices barely move. Try 24 vertices.' },
      { t: 'Fix 1: equilibrated precisions', cam: 'all', run: 1, play: 1, speed: 1, restart: 1, b: 'The precisions do not change the update at equilibrium, so they are free to set. Each vertex measures the gain of its incoming edge and takes its scale from the cumulative gain from the input. Every vertex is then measured on its own scale, and the condition number is bounded by the squared depth.' },
      { t: 'Fix 2: heavy ball', cam: 'all', run: 2, play: 1, speed: 1, restart: 1, b: 'Equilibration also fixes the spectral band of the energy, so heavy-ball momentum can be tuned to it once. Like a rolling ball, each value node keeps a memory of its last move, and the number of relaxation steps grows at most linearly with depth.' },
      { t: 'Depth is what makes it matter', cam: 'all', run: 0, L: DEPTHS[2], play: 1, speed: 2, restart: 1, b: 'With 4 vertices every method gets there. With 24, PC-EP with uniform precisions is still descending after thousands of steps, while the two fixes together need about ten. Compare the three depths, then click any value node to look inside.' },
    ] },
  { id: 'tanpc', name: 'TanPC', metric: 'match', f32: true, beta: CFG.beta,
    runs: [{ n: 'Heavy ball, fp64', c: C.blue, o: fix }, { n: 'Heavy ball, fp32', c: C.red, o: { ...fix, f32: true } }, { n: 'TanPC, fp32', c: C.green, o: { ...fix, form: 'tan', f32: true } }],
    steps: [
      { t: 'Displacements rounded away', cam: 'first', run: 1, play: 1, speed: 1, restart: 1, cell: 1, b: 'Equilibration makes early vertices respond to the nudge by orders of magnitude less than the output. Stored as x* + Δx in single precision, any displacement below about 6·10⁻⁸ of the state is <b class="v">rounded away</b>, and the error is replaced by noise. Lost value nodes turn grey.' },
      { t: 'Fix 3: TanPC', cam: 'first', run: 2, play: 1, speed: 1, restart: 1, cell: 1, b: 'Tangent PC keeps the free state x* <b class="v">frozen</b> and stores the displacement Δx as its own variable. Errors are computed on the linearised model, with every Jacobian taken at x*: ε = Δx − J(x*)Δx. A tiny displacement kept on its own loses no digits.' },
      { t: 'The exact gradient', cam: 'all', run: 2, play: 1, speed: 1, b: 'TanPC solves the linear system exactly, so Δx is linear in β and β cancels in the update: it is the backpropagation gradient, with no bias and no second phase. Drag <b class="v">Nudge β</b> and TanPC does not change.' },
    ] },
  { id: 'deltapc', name: 'ΔPC', metric: 'match', f32: true, beta: CFG.beta,
    runs: [{ n: 'TanPC, free state', c: C.green, o: { ...fix, form: 'tan', f32: true } }, { n: 'ΔPC, live state', c: C.purple, o: { ...fix, form: 'live', f32: true } }],
    steps: [
      { t: 'TanPC keeps a frozen copy', cam: 'mid', run: 0, play: 1, speed: 1, restart: 1, b: 'The <b class="v">rings</b> are the frozen free state each vertex must retain while it relaxes. TanPC is local in space but not in time, and physical hardware has its derivatives only at the current state, not a past one.' },
      { t: 'Fix 4: ΔPC', cam: 'mid', run: 1, play: 1, speed: 1, restart: 1, b: 'Each vertex holds its value x, starting at x*, and its displacement Δx, starting at zero. Every relaxation step is added to both. The Jacobians are taken at the <b class="t">live</b> state: ε = Δx − J(x)Δx. Nothing is frozen, and the rings are gone.' },
      { t: 'A small bias', cam: 'all', run: 1, play: 1, speed: 1, restart: 1, b: 'ΔPC descends the nudged energy up to O(β²), so its update carries the O(β) bias of equilibrium propagation, and it becomes TanPC as β → 0. Drag <b class="v">Nudge β</b>: with a gentle pull the two agree, with a strong one ΔPC bends away.' },
      { t: 'At scale', cam: 'all', run: 1, play: 1, speed: 1, b: 'In single precision, both methods pretrain Qwen3-0.6B on 1B tokens of FineWeb-Edu to a perplexity of 26.49 (TanPC) and 26.69 (ΔPC), against 26.38 for backpropagation. They train a ViT-Ti/16 on ImageNet-1k to 62.71% and 62.64% top-1, against 62.48%: the largest transformers trained with predictive coding to date.' },
    ] },
  { id: 'train', name: 'Training', metric: 'loss', f32: true, beta: CFG.beta,
    runs: [{ n: 'Backprop twin', c: C.chalk, o: null }, { n: 'Heavy ball, fp32', c: C.red, o: { ...fix, f32: true } }, { n: 'TanPC, fp32', c: C.green, o: { ...fix, form: 'tan', f32: true } }, { n: 'ΔPC, fp32', c: C.purple, o: { ...fix, form: 'live', f32: true } }],
    steps: [
      { t: 'Learning from scratch', cam: 'all', run: 2, retrain: 1, play: 1, b: 'So far the weights were fixed. Here they start random, so the network <b class="v">draws</b> noise. Each training step runs the free and nudged phases on all ten digits, adds up each vertex\'s update Δθ ∝ (∂x̂/∂θ)ᵀΠε, and takes one Adam step. The strip shows what the network now draws for every digit.' },
      { t: 'Against a backprop twin', cam: 'all', run: 1, play: 1, b: 'Four copies of the same network, with the same initialisation and data: one trained by backpropagation, three by PC-EP in single precision, all with equilibrated precisions and heavy ball. <b class="t">TanPC</b> and <b class="t">ΔPC</b> follow the twin. Heavy ball, storing x* + Δx as one fp32 number, loses the early vertices\' errors to rounding and falls behind: the paper\'s Figure 3b, in miniature.' },
      { t: 'Depth opens the gap', cam: 'all', run: 1, L: DEPTHS[1], retrain: 1, play: 1, b: 'With 12 vertices the scales span few decades, rounding loses little, and all four train alike. The gap comes from depth. Switch between 4, 12 and 24 vertices to retrain from the same start.' },
    ] },
];
const isTrain = () => chapter().metric === 'loss';

/* ---------- state ---------- */
const S = { ch: 0, step: 0, L: DEPTHS[1], digit: CFG.digit, beta: CFG.beta, run: 0, speed: 1, playing: false, sims: [], cell: null, dirty: true };
const netOf = (L) => { const q = CFG.nets[L], n = PC.makeNet({ L, ...CFG.family }); for (let i = 1; i <= L; i++) { n.W[i].set(q.W[i - 1]); n.b[i].set(q.b[i - 1]); } return n; };
const NETS = Object.fromEntries(DEPTHS.map((L) => [L, netOf(L)]));
const chapter = () => CH[S.ch], shown = () => S.sims[isTrain() ? 0 : S.run], netNow = () => (isTrain() ? TR.nets[S.run] : NETS[S.L]);

function restart() {
  const net = netNow(), x0 = PC.digit(S.digit), y = PC.digit(S.digit + 1);
  if (isTrain()) {                                          // one relaxation of the selected copy on the current digit, already settled
    const r = chapter().runs[S.run], sim = new PC.Relax(net, x0, y, { ...(r.o || { ...fix, form: 'tan' }), beta: S.beta, lmax: 4 }), F0 = sim.energy(), B = PC.bottom(net, x0, y, { pi: sim.pi, beta: S.beta, form: 'tan' });
    const rest = sim.delta.map((d, i) => (i ? 0.5 * S.beta ** 2 * PC.norm(d) ** 2 / sim.pi[i] : 0)), q = { sim, F0, Fs: B.F, rest, hist: [], at: null };
    record(q); S.sims = [q]; S.E0 = S.beta * 0.5 * PC.norm(sim.delta[S.L]) ** 2; buildNet(); advance(Math.max(30, 3 * S.L)); return;
  }
  S.sims = chapter().runs.map((r) => {
    const sim = new PC.Relax(net, x0, y, { ...r.o, beta: S.beta }), F0 = sim.energy(), B = PC.bottom(net, x0, y, { pi: sim.pi, beta: S.beta, form: sim.form });
    const rest = sim.delta.map((d, i) => { if (!i) return 0; if (B.x) { const p = PC.predict(net, i, B.x[i - 1], new Float64Array(N)); let s = 0; for (let k = 0; k < N; k++) s += (B.x[i][k] - p[k]) ** 2; return 0.5 * sim.pi[i] * s; } return 0.5 * S.beta ** 2 * PC.norm(d) ** 2 / sim.pi[i]; });
    const q = { sim, F0, Fs: B.F, rest, hist: [], at: null }; record(q); return q;
  });
  S.E0 = S.beta * 0.5 * PC.norm(S.sims[0].sim.delta[S.L]) ** 2; S.dirty = true; buildNet();
}
function record(q) {
  q.sim.errors(); q.left = clamp((q.sim.energy() - q.Fs) / (q.F0 - q.Fs), 1e-6, 2); q.cos = q.sim.t ? q.sim.cosine() : 0; q.miss = clamp(1 - q.cos, 1e-7, 2);
  const v = chapter().metric === 'energy' ? q.left : q.miss; q.hist.push(v); if (q.at === null && v < 0.01) q.at = q.sim.t;
}
const CAP = 4000;

/* ---------- training: one worker per method, stepped together ---------- */
const TR = { ws: [], k: 0, max: 240, wait: 0, on: false, hist: [], loss: [], draws: [], nets: [] }, TDELAY = [500, 120, 0], TSEED = 7;
function trainStop() { TR.ws.forEach((w) => w.terminate()); TR.ws = []; TR.on = false; TR.wait = 0; }
function trainInit() {
  trainStop(); TR.k = 0; const runs = chapter().runs; TR.hist = runs.map(() => []); TR.loss = runs.map(() => NaN); TR.draws = runs.map(() => null);
  TR.nets = runs.map(() => PC.makeNet({ L: S.L, ...CFG.family, seed: TSEED })); TR.wait = runs.length;
  TR.ws = runs.map((r, j) => {
    const w = new Worker('train.js'); w.onmessage = (e) => trained(j, e.data); w.onerror = () => { trainStop(); play(false); $('say').textContent = 'Training could not start in this browser.'; };
    w.postMessage({ init: { L: S.L, family: CFG.family, seed: TSEED, lr: 3e-3, o: r.o && { ...r.o, beta: S.beta, lmax: 4, steps: Math.max(30, 3 * S.L) } } }); return w;
  });
}
function trained(j, m) {
  const n = TR.nets[j]; m.W.forEach((w, i) => n.W[i + 1].set(w)); m.b.forEach((v, i) => n.b[i + 1].set(v));
  TR.loss[j] = m.loss; TR.hist[j][m.k] = m.loss; TR.draws[j] = m.draws;
  if (--TR.wait) return;
  TR.k = m.k; S.digit = TR.k % 10; showTrained();
  if (TR.k >= TR.max) play(false); else if (TR.on) setTimeout(trainStep, TDELAY[S.speed]);
}
function trainStep() { if (TR.wait || !TR.ws.length || TR.k >= TR.max) return; TR.wait = TR.ws.length; TR.ws.forEach((w) => w.postMessage({ step: 1 })); }
function showTrained() { if (!isTrain()) return; restart(); labels(); wire(); strip(); drawWires(); S.dirty = true; }
function strip() {
  const el = $('strip'), d = TR.draws[S.run]; if (!d) return;
  if (el.children.length !== 20) { el.innerHTML = Array.from({ length: 20 }, () => '<canvas width="3" height="5"></canvas>').join(''); for (let q = 0; q < 10; q++) mini(el.children[q], PC.digit(q + 1)); }
  for (let q = 0; q < 10; q++) mini(el.children[10 + q], d[q]);
}
function advance(n) { for (const q of S.sims) { for (let k = 0; k < n && q.sim.t < CAP; k++) { q.sim.step(); record(q); } } S.dirty = true; if (!isTrain() && S.sims[0].sim.t >= CAP) play(false); }

/* ---------- scene ---------- */
const stage = $('stage'), renderer = new THREE.WebGLRenderer({ antialias: false, powerPreference: 'high-performance' });
stage.appendChild(renderer.domElement); renderer.setClearColor(new THREE.Color('#080707').convertSRGBToLinear()); renderer.toneMapping = THREE.NeutralToneMapping; renderer.toneMappingExposure = 1.12;
renderer.domElement.setAttribute('aria-label', 'The network in 3D. Drag to turn, scroll to zoom, click a value node to look inside.');
const scene = new THREE.Scene(), camera = new THREE.PerspectiveCamera(36, 1, 0.1, 400), ctl = new OrbitControls(camera, renderer.domElement);
scene.fog = new THREE.FogExp2('#040303', 0.006); ctl.enableDamping = true; ctl.dampingFactor = 0.08; ctl.minDistance = 3; ctl.maxDistance = 120; ctl.maxPolarAngle = Math.PI * 0.62;
scene.add(new THREE.HemisphereLight('#FFFFFF', '#2A3A2A', 1.5)); const key = new THREE.DirectionalLight('#FFFFFF', 1.9); key.position.set(-8, 14, 12); scene.add(key);
const rim = new THREE.DirectionalLight('#8FE39A', 0.8); rim.position.set(10, 6, -14); scene.add(rim);                  // green edge light from behind
{ const pm = new THREE.PMREMGenerator(renderer); scene.environment = pm.fromScene(new RoomEnvironment(), 0.04).texture; scene.environmentIntensity = 0.32; pm.dispose(); }
scene.background = (() => { const c = document.createElement('canvas'); c.width = 4; c.height = 256; const g = c.getContext('2d'), l = g.createLinearGradient(0, 0, 0, 256); l.addColorStop(0, '#0C1A0F'); l.addColorStop(0.55, '#060807'); l.addColorStop(1, '#030202'); g.fillStyle = l; g.fillRect(0, 0, 4, 256); const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t; })();
const composer = new EffectComposer(renderer, new THREE.WebGLRenderTarget(4, 4, { type: THREE.HalfFloatType, samples: 4 }));
composer.addPass(new RenderPass(scene, camera)); const bloom = new UnrealBloomPass(new THREE.Vector2(256, 256), 0.5, 0.45, 0.86); composer.addPass(bloom); composer.addPass(new OutputPass());

const soft = (() => { const c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'), r = g.createRadialGradient(64, 64, 8, 64, 64, 64); r.addColorStop(0, 'rgba(255,255,255,1)'); r.addColorStop(0.35, 'rgba(255,255,255,.55)'); r.addColorStop(0.7, 'rgba(255,255,255,.12)'); r.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = r; g.fillRect(0, 0, 128, 128); return new THREE.CanvasTexture(c); })();
// drifting dust: soft round motes in chalk and green, fading with distance
const dust = (() => { const n = 1400, p = new Float32Array(n * 3), col = new Float32Array(n * 3), r = (k) => { const s = Math.sin(k * 127.1) * 43758.5; return s - Math.floor(s); }, a = new THREE.Color(C.chalk), b = new THREE.Color(C.green), t = new THREE.Color();
  for (let i = 0; i < n; i++) { p[i * 3] = (r(i) - 0.5) * 200; p[i * 3 + 1] = r(i + 900) * 80 - 20; p[i * 3 + 2] = 20 - r(i + 1800) * 120; t.copy(a).lerp(b, r(i + 2700)).multiplyScalar(0.35 + 0.65 * r(i + 3600)); col.set([t.r, t.g, t.b], i * 3); }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(p, 3)); g.setAttribute('color', new THREE.BufferAttribute(col, 3));
  const m = new THREE.Points(g, new THREE.PointsMaterial({ map: soft, vertexColors: true, size: 0.45, sizeAttenuation: true, transparent: true, opacity: 0.35, blending: THREE.AdditiveBlending, depthWrite: false })); scene.add(m); return m; })();
// lets a lit material also glow in its own instance colour, so bright neurons and big errors bloom
const glowing = (mat, k) => { mat.onBeforeCompile = (sh) => { sh.fragmentShader = sh.fragmentShader.replace('#include <emissivemap_fragment>', `#include <emissivemap_fragment>\n#if defined(USE_COLOR) || defined(USE_INSTANCING_COLOR)\n totalEmissiveRadiance += vColor.rgb * ${k.toFixed(3)};\n#endif`); }; mat.customProgramCacheKey = () => `glow${k}`; return mat; };
const group = new THREE.Group(); scene.add(group); let G = null;
const PITCH = 0.8, TOP = 7 * PITCH, BASE = -TOP - 0.9, BARH = 2.8, gapOf = (L) => clamp(36 / L, 2, 5.5);
const M = new THREE.Matrix4(), Q = new THREE.Quaternion(), V = new THREE.Vector3(), V2 = new THREE.Vector3(), K = new THREE.Color(), K2 = new THREE.Color();
const at = (i, k, o = V) => o.set((i - G.L / 2 - 0.4) * G.gap + (i > G.L ? 1.1 : 0), TOP - k * PITCH, 0);      // layer i, neuron k: one column per layer
const inst = (geo, mat, n) => { const m = new THREE.InstancedMesh(geo, mat, n); m.frustumCulled = false; group.add(m); return m; };
const set = (m, j, p, sx, sy, sz, col, q = Q) => { m.setMatrixAt(j, M.compose(p, q, V2.set(sx, sy, sz))); if (col) m.setColorAt(j, col); };
function buildNet() {
  if (G && G.L === S.L) return;
  group.traverse((o) => { if (o.geometry) o.geometry.dispose(); if (o.material) o.material.dispose(); }); group.clear();
  const L = S.L; G = { L, gap: gapOf(L) }; const n = (L + 1) * N;
  // the stage: a faint grid floor, a pool of green light under the network and a haze behind it
  const fy = BASE - BARH - 0.02, span = (L + 4) * G.gap + 12;
  const grid = new THREE.GridHelper(Math.max(80, span * 1.8), 64, '#2F5A35', '#18231A'); grid.material.transparent = true; grid.material.opacity = 0.5; grid.material.depthWrite = false; grid.position.y = fy; group.add(grid);
  const pool = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial({ map: soft, color: '#3FA24A', transparent: true, opacity: 0.12, blending: THREE.AdditiveBlending, depthWrite: false }));
  pool.rotation.x = -Math.PI / 2; pool.scale.set(span * 1.25, 24, 1); pool.position.set(0, fy + 0.01, 0); group.add(pool);
  const haze = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial({ map: soft, color: '#2C6B36', transparent: true, opacity: 0.08, blending: THREE.AdditiveBlending, depthWrite: false }));
  haze.scale.set(span * 1.3, 26, 1); haze.position.set(0, 0, -9); group.add(haze);
  G.cells = inst(new THREE.SphereGeometry(0.27, 40, 28), glowing(new THREE.MeshPhysicalMaterial({ roughness: 0.26, metalness: 0.05, clearcoat: 0.9, clearcoatRoughness: 0.18, sheen: 0.4, sheenColor: '#CFFFD2' }), 0.06), n);
  G.err = inst(new THREE.SphereGeometry(0.24, 32, 22), glowing(new THREE.MeshPhysicalMaterial({ roughness: 0.3, clearcoat: 0.7, clearcoatRoughness: 0.2 }), 0.3), n);
  G.halo = inst(new THREE.PlaneGeometry(1.35, 1.35), new THREE.MeshBasicMaterial({ map: soft, transparent: true, opacity: 0.6, blending: THREE.AdditiveBlending, depthWrite: false }), n);
  const tor = new THREE.TorusGeometry(0.36, 0.026, 12, 56); G.ring = inst(tor, new THREE.MeshBasicMaterial({ color: C.chalk }), n);
  G.goal = inst(new RoundedBoxGeometry(0.52, 0.52, 0.52, 4, 0.09), new THREE.MeshPhysicalMaterial({ roughness: 0.25, clearcoat: 1, clearcoatRoughness: 0.15 }), N);
  const box = new THREE.BoxGeometry(1, 1, 1); box.translate(0, 0.5, 0);
  // bars take their red from a per-bar colour that pulses while the network settles (see sparks)
  G.bars = inst(box, glowing(new THREE.MeshPhysicalMaterial({ color: '#FFFFFF', roughness: 0.3, clearcoat: 0.6 }), 0.55), L);
  for (let i = 0; i < L; i++) G.bars.setColorAt(i, RED);
  G.slots = inst(box.clone(), new THREE.MeshBasicMaterial({ color: '#A09F9B', transparent: true, opacity: 0.1, depthWrite: false }), L);
  G.marks = inst(new THREE.BoxGeometry(1, 0.07, 1), new THREE.MeshBasicMaterial({ color: '#E6E4DE' }), L);
  G.syn = new THREE.LineSegments(new THREE.BufferGeometry(), new THREE.LineBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.2, blending: THREE.AdditiveBlending, depthWrite: false })); G.syn.frustumCulled = false; group.add(G.syn); wire();
  const a = new THREE.Vector3(), b = new THREE.Vector3();
  // the nudge: springs from the output to the right answer
  const sp = []; for (let k = 0; k < N; k++) { at(L, k, a); at(L + 1, k, b); for (let j = 0; j < 40; j++) for (const h of [j, j + 1]) sp.push(a.x + 0.3 + (b.x - a.x - 0.42) * h / 40, a.y + 0.07 * Math.sin(h * 1.4), a.z + 0.07 * Math.cos(h * 1.4)); }
  const sg = new THREE.BufferGeometry(); sg.setAttribute('position', new THREE.Float32BufferAttribute(sp, 3)); G.spring = new THREE.LineSegments(sg, new THREE.LineBasicMaterial({ color: C.chalk, transparent: true, opacity: 0.6 })); group.add(G.spring);
  // sparks: errors travelling back
  G.ns = L > 14 ? 16 : 26; G.spark = inst(new THREE.SphereGeometry(0.065, 12, 8), new THREE.MeshBasicMaterial({ color: '#FFFFFF' }), (L - 1) * G.ns);
  G.pick = new THREE.Mesh(new THREE.TorusGeometry(0.42, 0.035, 12, 64), new THREE.MeshBasicMaterial({ color: '#FFFFFF' })); G.pick.visible = false; group.add(G.pick);
  G.wires = new THREE.LineSegments(new THREE.BufferGeometry(), new THREE.LineBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.95 })); G.wires.frustumCulled = false; group.add(G.wires);
  labels(); if (S.cell && S.cell.i > L) closeCell(); else drawWires();
}

/* synapses: the strongest 60% of each layer's weights, redrawn as the network learns */
function wire() {
  const net = netNow(), L = G.L, ps = [], cs = [], a = new THREE.Vector3(), b = new THREE.Vector3();
  for (let i = 1; i <= L; i++) { const w = net.W[i], cut = Float64Array.from(w, Math.abs).sort()[Math.floor(N * N * 0.4)]; for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) { const v = w[r * N + c]; if (Math.abs(v) < cut) continue; at(i - 1, c, a); at(i, r, b); ps.push(a.x, a.y, a.z, b.x, b.y, b.z); K.set(v > 0 ? '#A6B8A2' : '#8A8780').multiplyScalar(clamp(Math.abs(v) / cut / 3, 0.2, 1)); cs.push(K.r, K.g, K.b, K.r, K.g, K.b); } }
  const g = G.syn.geometry; g.setAttribute('position', new THREE.Float32BufferAttribute(ps, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(cs, 3)); g.computeBoundingSphere();
}

/* share of its final learning signal that layer i has received so far */
function share(q, i) { const s = q.sim; let a = 0, b = 0; for (let k = 0; k < N; k++) { const g = -S.beta * s.delta[i][k]; a += s.pi[i] * s.e[i][k] * g; b += g * g; } return b ? a / b : 0; }
const lost = (s, i, k) => s.form === 'pc' && s.f32 && s.t > 2 * s.net.L && Math.abs(s.x[i][k] - s.free[i][k] - s.d[i][k]) > 0.2 * Math.abs(s.d[i][k]);
const POS = new THREE.Color('#A6E8A0'), NEG = new THREE.Color('#1F6B2A'), LOST = new THREE.Color('#77756F'), RED = new THREE.Color(C.red), VE = new THREE.Vector3();
const barH = (E) => BARH * clamp((Math.log10(Math.max(E, 1e-300) / S.E0 / S.beta * 1e-3) + 12) / 10, 0, 1.1);      // log scale, ten powers of ten
let glow = [];
function paint() {
  const q = shown(), s = q.sim, L = G.L, out = s.x;
  const zoomed = S.cell && S.cell.zoom; G.syn.material.opacity = zoomed ? 0.06 : 0.42;
  const red = s.form === 'pc' && s.f32; let nLost = 0; glow = [0];
  for (let i = 0; i <= L; i++) {
    const far = zoomed && Math.abs(i - S.cell.i) > 1, sh = i ? clamp(share(q, i), 0, 1.3) : 0; glow[i] = sh; let top = 0; if (i) for (const v of s.delta[i]) top = Math.max(top, Math.abs(v));
    for (let k = 0; k < N; k++) {
      const j = i * N + k, v = out[i][k], m = clamp(Math.abs(v), 0, 1); at(i, k); K.copy(NEG).lerp(POS, clamp(v * 0.5 + 0.5, 0, 1)); if (i === 0) K.set('#4A4945').lerp(K2.set(C.chalk), clamp(v * 0.5 + 0.5, 0, 1));
      const gone = red && i && lost(s, i, k); if (gone) { K.copy(LOST); nLost++; } if (far) K.multiplyScalar(0.12);
      set(G.cells, j, V, 0.72 + 0.4 * m, 0.72 + 0.4 * m, 0.72 + 0.4 * m, K);
      const g = i && !gone && top ? clamp(Math.abs(s.pi[i] * s.e[i][k]) / (S.beta * top), 0, 1) * Math.min(1, sh * 1.5) : 0;
      const hs = far ? 0.0001 : 0.8 + 0.4 * g; VE.copy(V); VE.x -= 0.3; VE.z -= 0.3; set(G.halo, j, VE, hs, hs, hs, K2.copy(RED).multiplyScalar(g), camera.quaternion);
      const es = i ? 0.5 + 0.75 * g : 0.0001; set(G.err, j, VE, es, es, es, K2.copy(RED).multiplyScalar((0.3 + 0.7 * g) * (far ? 0.12 : 1)));
      const rs = i && !far && s.form === 'tan' ? 1 : 0.0001; set(G.ring, j, V, rs, rs, rs);
    }
    if (i) {
      const w = Math.min(1.1, G.gap * 0.5), p = V.set((i - L / 2 - 0.4) * G.gap, BASE - BARH, 0), E = 0.5 * s.pi[i] * s.e[i].reduce((a, b) => a + b * b, 0);
      set(G.bars, i - 1, p, w, Math.max(0.001, barH(E)), w); set(G.slots, i - 1, p, w, BARH, w); p.y += barH(q.rest[i]); set(G.marks, i - 1, p, w * 1.45, 1, w * 1.45);
    }
  }
  const y = PC.digit(S.digit + 1); for (let k = 0; k < N; k++) { at(L + 1, k); set(G.goal, k, V, 1, 1, 1, K.set(y[k] > 0 ? C.chalk : '#2A2926')); }
  for (const m of [G.cells, G.err, G.halo, G.ring, G.goal, G.bars, G.slots, G.marks]) { m.instanceMatrix.needsUpdate = true; if (m.instanceColor) m.instanceColor.needsUpdate = true; }
  G.cells.boundingSphere = null; S.lost = nLost; const pc = LAB[1] && LAB[1].el.querySelector('canvas'); if (pc) mini(pc, out[L]);
}
function sparks(t) {
  const n = G.ns; let j = 0; const a = V, L = G.L, q0 = shown(), live = S.playing && q0 && q0.at === null, sp = live ? 0.95 : 0.45;
  // the energy bars: while the network is still settling, a pulse runs through them from the output back to the input
  for (let i = 1; i <= L; i++) {
    const w = Math.sin(t * 6.5 + (L - i) * -0.55), act = live ? Math.min(1, 0.35 + (glow[i] || 0)) : 0.12;
    K.copy(RED).multiplyScalar(0.8 + 0.75 * act * (0.5 + 0.5 * w)); G.bars.setColorAt(i - 1, K);
  }
  if (G.bars.instanceColor) G.bars.instanceColor.needsUpdate = true;
  for (let i = 2; i <= L; i++) for (let z = 0; z < n; z++, j++) {
    const r1 = (z * 7 + i * 3) % N, r2 = (z * 4 + i * 5) % N, f = (t * sp + z / n + i * 0.37) % 1, g = S.cell && S.cell.zoom && (i < S.cell.i || i > S.cell.i + 1) ? 0 : Math.min(1, glow[i] || 0);
    at(i, r1, a); const x = a.x, y0 = a.y, z0 = a.z; at(i - 1, r2, a); a.set(x + (a.x - x) * f, y0 + (a.y - y0) * f, z0 + (a.z - z0) * f);
    const flick = live ? 0.75 + 0.25 * Math.sin(t * 23 + z * 1.7 + i) : 1;
    const q = 0.0001 + g * flick * (0.55 + 0.85 * Math.sin(Math.PI * f)); set(G.spark, j, a, q, q, q, K.copy(RED).lerp(K2.set('#FFD9C2'), 0.3 * Math.sin(Math.PI * f)).multiplyScalar(0.9 + 1.1 * g * flick));
  }
  G.spark.instanceMatrix.needsUpdate = true; if (G.spark.instanceColor) G.spark.instanceColor.needsUpdate = true;
}

/* ---------- labels, camera ---------- */
function mini(c, x) { const g = c.getContext('2d'), im = g.createImageData(3, 5); for (let k = 0; k < N; k++) { const t = clamp(x[k] / 1.8 + 0.5, 0, 1); im.data.set([26 + 157 * t, 30 + 190 * t, 26 + 154 * t, 255], k * 4); } g.putImageData(im, 0, 0); }
function nextDigit() { S.digit = (S.digit + 1) % 10; const on = S.playing; restart(); labels(); play(on); }
const LAB = []; function labels() {
  LAB.forEach((l) => l.el.remove()); LAB.length = 0;
  const pic = (v) => { const c = document.createElement('canvas'); c.width = 3; c.height = 5; mini(c, v); return c; };
  const add = (html, i, y, f, v) => { const el = document.createElement('div'); el.className = 'lab'; el.innerHTML = html; if (v) { el.classList.add('pic'); el.prepend(pic(v)); } document.body.appendChild(el); LAB.push({ el, i, y, f }); };
  add('<b>Sees</b>', 0, TOP + 1.9, 0, PC.digit(S.digit)); add('<b>Draws</b>', S.L, TOP + 1.9, 0, shown().sim.x[S.L]); add('<b>Label</b>', S.L + 1, TOP + 1.9, 0, PC.digit(S.digit + 1)); LAB[2].dx = 1.1;
  LAB[0].el.title = 'Change the digit'; LAB[0].el.style.pointerEvents = 'auto'; LAB[0].el.style.cursor = 'pointer'; LAB[0].el.onclick = nextDigit; add('Vertex 1', 1, BASE - BARH - 0.45, 1); add(`Vertex ${S.L}`, S.L, BASE - BARH - 0.45, 1); add('Energy of each vertex, log scale', S.L / 2 + 0.4, BASE - BARH - 1.15, 1);
}
let W = 1, H = 1, fly = null, wide = true;
function placeLabels() {
  const r = stage.getBoundingClientRect();
  for (const l of LAB) { V.set((l.i - G.L / 2 - 0.4) * G.gap + (l.dx || 0), l.y, 0).project(camera); const on = V.z < 1 && Math.abs(V.x) < 1 && Math.abs(V.y) < 0.98 && !(wide && (0.5 - V.y * 0.5) * H < 76); l.el.style.display = on ? '' : 'none'; if (on) l.el.style.transform = `translate(${clamp(r.left + (V.x * 0.5 + 0.5) * W, 24, innerWidth - 24)}px,${r.top + (0.5 - V.y * 0.5) * H}px) translate(-50%,-50%)`; }
}
function resize() {
  wide = innerWidth > 900; W = stage.clientWidth; H = stage.clientHeight; const d = Math.min(devicePixelRatio || 1, 2);
  renderer.setPixelRatio(d); renderer.setSize(W, H, false); composer.setPixelRatio(d); composer.setSize(W, H);
  if (wide) { const px = Math.min(374, W * 0.35), py = 90, FW = W + px, FH = H + py; camera.aspect = FW / FH; camera.setViewOffset(FW, FH, px, py, W, H); } else { camera.aspect = W / H; camera.clearViewOffset(); }
  camera.updateProjectionMatrix(); S.dirty = true;
}
function pose(name) {
  const span = (G.L + 2.6) * G.gap + 1.6, x = (i) => (i - G.L / 2 - 0.4) * G.gap, vf = Math.tan(camera.fov * Math.PI / 360), fw = wide ? (W - 374) / H : W / H;
  const dist = (w, h) => Math.max(w / (2 * vf * fw), h / (2 * vf));
  if (name === 'all') { const D = dist(span * 1.12, 27) + 1; return [V.set(x(G.L * 0.5) - D * 0.22, D * 0.12 - 1, D * 0.96).clone(), new THREE.Vector3(x(G.L * 0.5 + 0.35), -1.7, 0)]; }
  const c = { out: G.L - 0.9, first: 0.4, mid: G.L * 0.55 }[name], D = dist(name === 'mid' ? 13 : 11, name === 'out' ? 27 : 19.5) + 1; return [new THREE.Vector3(x(c) - D * 0.38, 2.6, D * 0.9), new THREE.Vector3(x(c), name === 'out' ? 0.6 : -0.6, 0)];
}
function go([p, t], ms = 1300) { if (reduced) { camera.position.copy(p); ctl.target.copy(t); return; } fly = { p0: camera.position.clone(), t0: ctl.target.clone(), p, t, s: performance.now(), ms }; }
ctl.addEventListener('start', () => { fly = null; }); ctl.addEventListener('change', () => { S.dirty = true; });

/* ---------- zoom into one neuron ---------- */
const ray = new THREE.Raycaster(); let down = null;
renderer.domElement.addEventListener('pointerdown', (e) => { down = [e.clientX, e.clientY]; });
renderer.domElement.addEventListener('pointerup', (e) => {
  if (!down || Math.hypot(e.clientX - down[0], e.clientY - down[1]) > 6) return; const r = renderer.domElement.getBoundingClientRect();
  ray.setFromCamera(new THREE.Vector2((e.clientX - r.left) / r.width * 2 - 1, 1 - (e.clientY - r.top) / r.height * 2), camera); const h = ray.intersectObject(G.cells)[0];
  if (!h) return; if (h.instanceId < N) nextDigit(); else openCell(Math.floor(h.instanceId / N), h.instanceId % N, true); });
function openCell(i, k, zoom) {
  if (!i) return; S.cell = { i, k, zoom }; $('cell').hidden = false; drawWires(); at(i, k); G.pick.position.copy(V);
  if (zoom) { const p = V.clone(); go([p.clone().add(new THREE.Vector3(-2.6, 1.2, 9.5)), p.clone().add(new THREE.Vector3(0, 0, 0))]); } S.dirty = true;
}
function closeCell() { S.cell = null; $('cell').hidden = true; if (G) { G.pick.visible = false; G.wires.visible = false; } }
$('cx').onclick = () => { closeCell(); go(pose(chapter().steps[S.step].cam)); };
function drawWires() {
  if (!S.cell) { G.wires.visible = G.pick.visible = false; return; } const { i, k } = S.cell, net = netNow(), p = [], c = [], a = new THREE.Vector3(), b = new THREE.Vector3(); let m = 0; for (let j = 0; j < N; j++) m = Math.max(m, Math.abs(net.W[i][k * N + j]));
  at(i, k, b); G.pick.position.copy(b); for (let j = 0; j < N; j++) { const w = net.W[i][k * N + j] / m; at(i - 1, j, a); p.push(a.x, a.y, a.z, b.x, b.y, b.z); K.set(C.green).multiplyScalar(0.15 + 0.85 * Math.abs(w)); c.push(K.r, K.g, K.b, K.r, K.g, K.b); }
  if (i < S.L) { m = 0; for (let j = 0; j < N; j++) m = Math.max(m, Math.abs(net.W[i + 1][j * N + k])); for (let j = 0; j < N; j++) { const w = net.W[i + 1][j * N + k] / m; at(i + 1, j, a); p.push(b.x, b.y, b.z, a.x, a.y, a.z); K.copy(RED).multiplyScalar(0.1 + 0.8 * Math.abs(w)); c.push(K.r, K.g, K.b, K.r, K.g, K.b); } }
  G.wires.geometry.setAttribute('position', new THREE.Float32BufferAttribute(p, 3)); G.wires.geometry.setAttribute('color', new THREE.Float32BufferAttribute(c, 3)); G.wires.visible = G.pick.visible = true;
}
const sci = (v) => { if (!v) return '0'; const a = Math.abs(v); if (a >= 0.001 && a < 1000) return v.toFixed(5); const [m, e] = v.toExponential(2).split('e'); return `${m}·10${String(+e).replace(/[-\d]/g, (c) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c] ?? '⁻')}`; };
function cellCard() {
  if (!S.cell) return; const { i, k } = S.cell, s = shown().sim, gone = lost(s, i, k); $('ch').textContent = `Value node ${k + 1} of vertex ${i}`;
  const d = s.d[i][k], bits = s.f32 ? 8 : 16, x = s.x[i][k], real = s.form === 'pc' ? s.x[i][k] - s.free[i][k] : d, rows = [];
  if (s.form === 'tan') rows.push(['Frozen free state x*', s.free[i][k].toFixed(bits)], ['Displacement Δx, stored separately', sci(d)]);
  else if (s.form === 'live') rows.push(['Live state x', x.toFixed(bits)], ['Displacement Δx, stored separately', sci(d)]);
  else if (s.f32) rows.push(['State x* + Δx', x.toFixed(bits)], ['Displacement it needs', sci(S.sims[0].sim.d[i][k])], ['Smallest it can store', sci(2 ** (Math.floor(Math.log2(Math.abs(x))) - 23))], ['Displacement it made', gone ? `<s>${sci(real)}</s>` : sci(real)]);
  else rows.push(['State x* + Δx', x.toFixed(bits)], ['Displacement Δx', sci(real)]);
  rows.push(['Error ε', sci(s.e[i][k])], ['Precision Π of its vertex', sci(s.pi[i])], ['Learning signal received', ((v) => (gone || v < -0.1 || v > 1.3 ? 'noise' : `${Math.round(100 * v)}%`))(share(shown(), i))]);
  $('cd').innerHTML = rows.map(([a, b]) => `<dt>${a}</dt><dd>${b}</dd>`).join('');
  $('cn').textContent = gone ? 'The displacement it needs is finer than the last digit of its state, so what remains is rounding noise.' : s.form === 'tan' ? 'Δx is stored apart from the frozen free state, so no digit is lost.' : s.form === 'live' ? 'The error is built from Δx, never from the state, so no digit is lost.' : 'Green wires bring its prediction, red wires carry back the errors it causes.';
}

/* ---------- panel ---------- */
const cv = $('chart');
function chart() {
  const d = Math.min(2, devicePixelRatio || 1), w = cv.clientWidth, h = cv.clientHeight; if (!w) return; if (cv.width !== Math.round(w * d)) { cv.width = Math.round(w * d); cv.height = Math.round(h * d); }
  const c = cv.getContext('2d'); c.setTransform(d, 0, 0, d, 0, 0); c.clearRect(0, 0, w, h); c.font = '13px Inter,sans-serif'; c.lineJoin = 'round';
  const tr = isTrain(), series = tr ? TR.hist : S.sims.map((q) => q.hist), n = tr ? Math.max(40, Math.ceil(TR.k / 40) * 40) : Math.max(60, Math.ceil(series[0].length / 50) * 50);
  const lo = tr ? -4 : chapter().metric === 'energy' ? -3 : -6, hi = tr ? 1.1 : 0.1, l = 46, b = 22, X = (x) => l + (w - l - 6) * x / n, Y = (v) => 8 + (h - b - 8) * (1 - clamp((Math.log10(v) - lo) / (hi - lo), 0, 1));
  const ticks = tr ? [[10, '10'], [1, '1'], [0.1, '0.1'], [0.01, '0.01'], [0.001, '0.001'], [1e-4, '10⁻⁴']] : lo === -3 ? [[1, '100%'], [0.1, '10%'], [0.01, '1%'], [0.001, '0.1%']] : [[1, '100%'], [0.01, '1%'], [1e-4, '0.01%'], [1e-6, '10⁻⁴ %']];
  c.strokeStyle = 'rgba(160,159,155,.22)'; c.fillStyle = '#A09F9B'; c.lineWidth = 1; for (const [v, t] of ticks) { c.beginPath(); c.moveTo(l, Y(v)); c.lineTo(w, Y(v)); c.stroke(); c.textAlign = 'right'; c.fillText(t, l - 6, Y(v) + 4); }
  c.textAlign = 'left'; c.fillText('0', l, h - 4); c.textAlign = 'right'; c.fillText(`${n} ${tr ? 'training steps' : 'steps'}`, w - 6, h - 4);
  series.forEach((s, j) => { c.strokeStyle = chapter().runs[j].c; c.lineWidth = j === S.run ? 3 : 1.8; c.globalAlpha = j === S.run ? 1 : 0.8; c.beginPath(); const st = Math.max(1, Math.floor(s.length / 400)); for (let i = 0; i < s.length; i += st) { if (isFinite(s[i])) c.lineTo(X(i), Y(s[i])); } c.stroke(); }); c.globalAlpha = 1;
}
function panel() {
  const m = chapter().metric; $('strip').hidden = $('scap').hidden = m !== 'loss';
  if (m === 'loss') {
    $('ctitle').textContent = 'Training loss, mean over the ten digits';
    document.querySelectorAll('#runs button').forEach((b, j) => { b.setAttribute('aria-pressed', j === S.run); const v = TR.loss[j]; b.querySelector('em').textContent = isFinite(v) ? (v >= 0.01 ? v.toFixed(2) : v.toExponential(0)) : ''; });
    $('scap').textContent = `For each input 0 to 9: the label (top) and what ${chapter().runs[S.run].n.split(',')[0]} draws (bottom)`;
    $('say').textContent = !TR.ws.length ? 'Training is not running.' : !TR.k ? 'Random weights: the network draws noise. Press Play to train.' : TR.k >= TR.max ? `Done: ${TR.max} training steps. Restart to train again from the same start.` : `Training step ${TR.k} of ${TR.max}.`;
    return;
  }
  $('ctitle').textContent = m === 'energy' ? 'Energy left to descend' : 'Misalignment with backprop, 1 − cos';
  document.querySelectorAll('#runs button').forEach((b, j) => { b.setAttribute('aria-pressed', j === S.run); const em = b.querySelector('em');
    const q = S.sims[j], v = m === 'energy' ? q.left : q.miss; em.textContent = q.sim.t ? (v >= 0.001 ? `${(100 * v).toFixed(v < 0.1 ? 1 : 0)}%` : '<0.1%') : ''; });
  const q = shown(), r = chapter().runs[S.run].n;
  if (!q.sim.t) $('say').textContent = 'Free phase: every prediction is right. Press Play to start the nudged phase.';
  else if (q.at !== null) $('say').textContent = `${r}: below 1% after ${q.at} steps.`;
  else if (chapter().f32 && S.lost) $('say').textContent = `${S.lost} of ${S.L * N} value nodes have lost their displacement to rounding.`;
  else $('say').textContent = `${r}: step ${q.sim.t}, not below 1% yet.`;
}
const seg = (el, items, get, act) => { el.innerHTML = items.map((t) => `<button>${t}</button>`).join(''); const up = () => [...el.children].forEach((b, j) => b.setAttribute('aria-pressed', j === get())); [...el.children].forEach((b, j) => { b.onclick = () => { act(j); up(); }; }); up(); return up; };
const SPEED = [6, 40, 600]; let acc = 0;
const upDepth = seg($('depth'), DEPTHS, () => DEPTHS.indexOf(S.L), (j) => { S.L = DEPTHS[j]; if (isTrain()) trainInit(); restart(); go(pose(chapter().steps[S.step].cam)); play(true); });
const upSpeed = seg($('speed'), ['Slow', 'Normal', 'Fast'], () => S.speed, (j) => { S.speed = j; });
function play(on) { if (on && isTrain() && TR.k >= TR.max && TR.ws.length && !TR.wait) on = false; S.playing = on; $('play').textContent = on ? 'Pause' : 'Play'; if (isTrain()) { TR.on = on; if (on) trainStep(); } }
$('play').onclick = () => { if (isTrain()) { if (TR.k >= TR.max) trainInit(); } else if (S.sims[0].sim.t >= CAP) restart(); play(!S.playing); };
$('one').onclick = () => { play(false); if (isTrain()) trainStep(); else advance(1); }; $('again').onclick = () => { if (isTrain()) trainInit(); restart(); play(true); };
$('beta').oninput = (e) => { S.beta = 10 ** +e.target.value; $('bval').textContent = S.beta.toPrecision(1); play(false); restart(); advance(200); };
function runsUI() { const el = $('runs'); el.innerHTML = chapter().runs.map((r) => `<button><i style="background:${r.c}"></i><span>${r.n}</span><em></em></button>`).join(''); [...el.children].forEach((b, j) => { b.onclick = () => { S.run = j; if (isTrain()) showTrained(); S.dirty = true; }; }); }

/* ---------- the guide ---------- */
function goStep(k) {
  const c = chapter(); S.step = clamp(k, 0, c.steps.length - 1); const s = c.steps[S.step]; $('gt').textContent = s.t; $('gb').innerHTML = `<p>${s.b}</p>`; S.run = s.run;
  $('dots').innerHTML = c.steps.map((q, j) => `<button aria-label="Step ${j + 1}: ${q.t}"${j === S.step ? ' aria-current="step"' : ''}><i></i></button>`).join(''); [...$('dots').children].forEach((b, j) => { b.onclick = () => goStep(j); });
  if (s.L) { S.L = s.L; upDepth(); } if (s.retrain || (isTrain() && s.L)) trainInit(); if (s.restart || s.L || k === 0) restart(); else if (isTrain()) showTrained(); if (s.speed !== undefined) { S.speed = s.speed; upSpeed(); } play(!!s.play);
  if (s.cell) openCell(1, 7, false); else closeCell(); go(pose(s.cam)); $('back').disabled = !S.ch && !S.step;
  const last = S.step === c.steps.length - 1; $('next').textContent = last ? (S.ch < CH.length - 1 ? `Next: ${CH[S.ch + 1].name}` : 'Start over') : 'Next'; S.dirty = true;
}
function goChapter(j, step = 0) { trainStop(); S.ch = j; S.run = 0; S.beta = chapter().beta; $('beta').value = Math.log10(S.beta); $('bval').textContent = S.beta.toPrecision(1); $('brow').hidden = !j || isTrain(); S.L = DEPTHS[j ? 2 : 1]; upDepth(); runsUI(); if (isTrain()) trainInit(); restart(); [...$('chap').children].forEach((b, k) => b.setAttribute('aria-selected', k === j)); goStep(step); try { if (location.hash.slice(1) !== CH[j].id) history.replaceState(null, '', `#${CH[j].id}`); } catch (e) { /* hash is a convenience */ } }
$('next').onclick = () => { if (S.step < chapter().steps.length - 1) goStep(S.step + 1); else goChapter((S.ch + 1) % CH.length); };
$('back').onclick = () => { if (S.step) goStep(S.step - 1); else if (S.ch) goChapter(S.ch - 1, CH[S.ch - 1].steps.length - 1); };
$('chap').innerHTML = CH.map((c) => `<button role="tab">${c.name}</button>`).join(''); [...$('chap').children].forEach((b, j) => { b.onclick = () => goChapter(j); });
addEventListener('hashchange', () => { const j = CH.findIndex((c) => c.id === location.hash.slice(1)); if (j >= 0 && j !== S.ch) goChapter(j); });
addEventListener('keydown', (e) => { if (e.target.matches('input,button')) return; if (e.key === ' ') { e.preventDefault(); $('play').click(); } else if (e.key === 'ArrowRight') $('next').click(); else if (e.key === 'ArrowLeft') $('back').click(); else if (e.key === 'Escape') closeCell(); });

/* ---------- loop ---------- */
let last = performance.now(), slow = 0, lastUI = 0;
function frame(now) {
  requestAnimationFrame(frame); const dt = Math.min(0.1, (now - last) / 1000); last = now;
  if (S.playing && !isTrain()) { acc += dt * SPEED[S.speed]; const n = Math.min(60, Math.floor(acc)); if (n) { acc = Math.min(acc - n, 1); advance(n); } }
  if (S.dirty) { paint(); cellCard(); if (now - lastUI > 60 || !S.playing) { panel(); chart(); lastUI = now; S.dirty = false; } }
  if (!reduced || S.playing || S.dirty) sparks(reduced ? 0 : now / 1000);
  if (!reduced) { dust.rotation.y = Math.sin(now / 40000) * 0.08; dust.position.y = Math.sin(now / 9000) * 0.6; }
  if (fly) { const u = clamp((now - fly.s) / fly.ms, 0, 1), e = u * u * (3 - 2 * u); camera.position.lerpVectors(fly.p0, fly.p, e); ctl.target.lerpVectors(fly.t0, fly.t, e); if (u >= 1) fly = null; }
  ctl.update(); placeLabels(); slow = slow * 0.95 + (dt > 0.045 ? 0.05 : 0); if (slow > 0.6 && bloom.enabled) bloom.enabled = false; composer.render(dt);
}
new ResizeObserver(() => { resize(); if (G && !S.cell) { const [p, t] = pose(chapter().steps[S.step].cam); camera.position.copy(p); ctl.target.copy(t); fly = null; } }).observe(stage);
restart(); resize(); { const [p, t] = pose('all'); camera.position.copy(p).multiplyScalar(1.5); ctl.target.copy(t); }
goChapter(Math.max(0, CH.findIndex((c) => c.id === location.hash.slice(1)))); $('load').remove(); requestAnimationFrame(frame);
window.__demo = { S, CH, PC, NETS, TR, goStep, goChapter, advance, restart, openCell, play }; window.__ready = true;
