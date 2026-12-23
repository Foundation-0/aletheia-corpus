// The weight cloud: WebGL2 marks, a 2D overlay for lasso, badges and labels, and the touch state machine.
export const KIND = { attn_head: 0, mlp_neuron: 1, resid_channel: 2, delta_mode: 3 };
const RAMP = [[47, 158, 143], [74, 134, 232], [164, 109, 232]];
export const layerColor = (t) => { const x = Math.min(0.9999, Math.max(0, t)) * 2, i = Math.floor(x); return RAMP[i].map((a, k) => (a + (RAMP[i + 1][k] - a) * (x - i)) / 255); };
export const inside = (x, y, poly) => { let c = false; for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) { const [a, b] = poly[i], [d, e] = poly[j]; if (b > y !== e > y && x < ((d - a) * (y - b)) / (e - b) + a) c = !c; } return c; };
const VS = `#version 300 es
in vec2 q; in vec3 p; in vec4 c; in vec4 s; uniform mat3 R; uniform vec4 V; uniform vec3 T; uniform float dpr; out vec2 v; out vec4 vc; flat out vec4 vs;
void main(){ vec3 w=R*(p-T); float d=V.x-w.z; if(s.w<.5||d<.1){gl_Position=vec4(2.,2.,2.,1.);return;}
float r=(s.x*(1.+s.y*.9)+(s.z>0.?5.:s.z<0.?6.-3.*s.z:0.))*dpr*clamp(3.2/d,.6,3.); v=q*1.9; vc=c; vs=s; gl_Position=vec4(w.x*V.y/d+q.x*r*1.9/V.z,w.y*V.y*V.z/V.w/d+q.y*r*1.9/V.w,clamp((d-.1)/20.,0.,1.)*2.-1.,1.);}`;
const FS = `#version 300 es
precision highp float; in vec2 v; in vec4 vc; flat in vec4 vs; out vec4 o;
void main(){ if(vs.z<0.){float q=length(v),A=vc.a*max(smoothstep(.22,.08,abs(q-1.5)),.22*smoothstep(1.5,.3,q)); if(A<.02)discard; o=vec4(vc.rgb,A); return;} float k=vc.a,d=k<.5?abs(v.x)+abs(v.y):k<1.5?length(v):k<2.5?abs(length(v)-.75)*3.:max(abs(v.x),abs(v.y))*1.2; float a=smoothstep(1.,.85,d);
vec3 c=vc.rgb*(k<.5?(v.x+v.y>0.?1.15:.75)+(v.x>0.?.12:0.):1.1-.35*length(v)); c=mix(c,vec3(1.,.97,.9),vs.y*.65); float g=vs.y*.5*exp(-2.5*dot(v,v)); float ring=vs.z>0.?smoothstep(.16,.04,abs(length(v)-1.5)):0.;
vec3 rc=vs.z>1.5?vec3(1.,.62,.25):vec3(1.); float A=max(a*(.72+.28*vs.y),max(g,ring)); if(A<.02)discard; o=vec4(mix(c,rc,ring*(1.-a)),A);}`;
export class CloudView {
  constructor(gl, over) {
    this.canvas = gl; this.over = over; this.c = over.getContext('2d'); this.gl = gl.getContext('webgl2', { antialias: true, preserveDrawingBuffer: true });
    this.nodes = []; this.selected = new Set(); this.hooked = new Map(); this.mode = 'orbit'; this.modifier = 'replace'; this.brush = 40; this.kind = 'all'; this.range = [0, 99]; this.layered = false; this.traj = { s: [], b: [] }; this.frames = 0; this.pointers = new Map(); this.glow = new Float32Array(0); this.onSelect = () => {}; this.running = false; this.landmarks = []; this.marks = 0;
    this.reset(); if (this.gl) this.init();
    new ResizeObserver(() => { this.dirty = true; }).observe(over.parentElement);
    for (const [e, f] of [['pointerdown', 'down'], ['pointermove', 'move'], ['pointerup', 'up'], ['pointercancel', 'cancel']]) over.addEventListener(e, (x) => { x.preventDefault(); this[f](x); });
    over.addEventListener('contextmenu', (e) => e.preventDefault());
    over.addEventListener('wheel', (e) => { e.preventDefault(); this.zoom(Math.exp(-e.deltaY * 0.0012)); }, { passive: false });
    over.addEventListener('keydown', (e) => { const k = { ArrowLeft: [-20, 0], ArrowRight: [20, 0], ArrowUp: [0, -20], ArrowDown: [0, 20] }[e.key]; if (k) { e.preventDefault(); this.rotate(...k); } else if (e.key === '+' || e.key === '=') this.zoom(1.1); else if (e.key === '-') this.zoom(0.9); });
  }
  init() {
    const g = this.gl, sh = (t, s) => { const x = g.createShader(t); g.shaderSource(x, s); g.compileShader(x); if (!g.getShaderParameter(x, g.COMPILE_STATUS)) throw new Error(g.getShaderInfoLog(x)); return x; };
    const P = this.P = g.createProgram(); g.attachShader(P, sh(g.VERTEX_SHADER, VS)); g.attachShader(P, sh(g.FRAGMENT_SHADER, FS)); g.linkProgram(P); g.useProgram(P);
    this.buf = {}; const at = (n, size, div) => { const l = g.getAttribLocation(P, n), b = this.buf[n] = g.createBuffer(); g.bindBuffer(g.ARRAY_BUFFER, b); g.enableVertexAttribArray(l); g.vertexAttribPointer(l, size, g.FLOAT, false, 0, 0); g.vertexAttribDivisor(l, div); };
    const quad = () => { at('q', 2, 0); g.bufferData(g.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), g.STATIC_DRAW); };
    this.ringVao = g.createVertexArray(); g.bindVertexArray(this.ringVao); quad(); at('p', 3, 1); at('c', 4, 1); at('s', 4, 1); this.ringBuf = this.buf; this.buf = {}; // landmark rings: a second, usually tiny, instanced draw
    this.cloudVao = g.createVertexArray(); g.bindVertexArray(this.cloudVao); quad(); at('p', 3, 1); at('c', 4, 1); at('s', 4, 1);
    this.U = Object.fromEntries(['R', 'V', 'T', 'dpr'].map((n) => [n, g.getUniformLocation(P, n)])); g.enable(g.BLEND); g.blendFunc(g.SRC_ALPHA, g.ONE_MINUS_SRC_ALPHA); g.clearColor(0.035, 0.051, 0.067, 1);
  }
  put(n, data, buf = this.buf) { const g = this.gl; g.bindBuffer(g.ARRAY_BUFFER, buf[n]); g.bufferData(g.ARRAY_BUFFER, data, g.DYNAMIC_DRAW); }
  setGeometry(geo) {
    this.geo = geo; this.nodes = geo.nodes; this.L = geo.n_layers; this.glow = new Float32Array(this.nodes.length); this.selected.clear(); this.hooked.clear(); this.landmarks = []; this.clearTrajectory(); this.range = [0, this.L - 1];
    if (this.gl) this.put('c', new Float32Array(this.nodes.flatMap((n) => [...(n.module === 'resid_channel' ? [0.94, 0.48, 0.69] : n.module === 'delta_mode' ? [0.56, 0.86, 0.42] : layerColor((n.layer ?? 0) / (this.L - 1))), KIND[n.module] ?? 1])));
    this.place(); this.onSelect();
  }
  world(p, layered = this.layered) { return layered ? [p[2] * 1.7, p[1] * 0.8, p[0] * 0.8] : p; }
  place() { this.pos = this.nodes.map((n) => this.world(this.layered ? n.layer_xyz : n.xyz)); if (this.gl) this.put('p', new Float32Array(this.pos.flat())); this.placeRings(); }
  /** Saved groups to keep marked: [{ name, color: '#rrggbb', node_ids }]. A weight in several groups gets one ring per group. */
  setLandmarks(list) {
    const at = new Map(this.nodes.map((n, i) => [n.id, i])), depth = new Map();
    this.landmarks = list.map((g) => ({ name: g.name, color: g.color, at: g.node_ids.map((id) => at.get(id)).filter((i) => i !== undefined).map((i) => { const d = depth.get(i) ?? 0; depth.set(i, d + 1); return [i, Math.min(d, 3)]; }) })).filter((g) => g.at.length);
    this.placeRings();
  }
  placeRings() {
    this.dirty = true; const all = this.landmarks.flatMap((g) => g.at); this.marks = all.length; if (!this.gl) return;
    this.put('p', new Float32Array(all.flatMap(([i]) => this.pos[i])), this.ringBuf);
    this.put('c', new Float32Array(this.landmarks.flatMap((g) => { const rgb = [1, 3, 5].map((k) => parseInt(g.color.slice(k, k + 2), 16) / 255), a = g.at.length > 600 ? 0.25 : g.at.length > 150 ? 0.45 : 0.8; return g.at.flatMap(() => [...rgb, a]); })), this.ringBuf); // big groups fade so the cloud stays readable
  }
  size(i) { const m = this.nodes[i].module; return m === 'mlp_neuron' ? 3 : m === 'resid_channel' ? 7 : 5.5; }
  setLayered(v) { this.layered = v; this.place(); this.reset(); }
  visible(i) { const n = this.nodes[i], l = n.layer ?? 0; return (this.kind === 'all' || this.kind === n.module) && (l < 0 || (l >= this.range[0] && l <= this.range[1])); }
  reset() { const a = 0.45, b = 0.3; this.R = [Math.cos(a), 0, Math.sin(a), Math.sin(b) * Math.sin(a), Math.cos(b), -Math.sin(b) * Math.cos(a), -Math.cos(b) * Math.sin(a), Math.sin(b), Math.cos(b) * Math.cos(a)]; this.dist = 3.6; this.target = [0, 0, 0]; this.dirty = true; }
  rotate(dx, dy) {
    const a = dx * 0.006, b = dy * 0.006, R = this.R, mul = (A, B) => A.map((_, i) => { const r = Math.floor(i / 3) * 3, c = i % 3; return A[r] * B[c] + A[r + 1] * B[c + 3] + A[r + 2] * B[c + 6]; });
    const X = mul([1, 0, 0, 0, Math.cos(b), -Math.sin(b), 0, Math.sin(b), Math.cos(b)], mul([Math.cos(a), 0, Math.sin(a), 0, 1, 0, -Math.sin(a), 0, Math.cos(a)], R));
    const u = (v) => { const n = Math.hypot(...v); return v.map((x) => x / n); }, x = u(X.slice(0, 3)); let y = X.slice(3, 6); const d = x[0] * y[0] + x[1] * y[1] + x[2] * y[2]; y = u(y.map((v, i) => v - d * x[i]));
    this.R = [...x, ...y, x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]; this.dirty = true;
  }
  /** Centre the camera on a path, scaled the way draw() scales it. */
  fit(points) { if (!points.length) return; const big = Math.max(1, ...points.flat().map(Math.abs)), q = points.map((p) => p.map((v) => v / big)); this.target = [0, 1, 2].map((k) => q.reduce((s, p) => s + p[k], 0) / q.length); this.dist = Math.max(0.3, 3.6 * Math.max(...q.map((p) => Math.hypot(...p.map((v, k) => v - this.target[k]))))); this.dirty = true; }
  zoom(f) { this.dist = Math.max(0.3, Math.min(12, this.dist / f)); this.dirty = true; }
  pan(dx, dy) { const s = this.dist / (this.focal() * this.w / 2), R = this.R; for (let k = 0; k < 3; k++) this.target[k] -= (R[k] * dx - R[3 + k] * dy) * s; this.dirty = true; }
  focal() { return 1.9 * Math.min(1, this.h / this.w); }
  project(p) { const q = p.map((v, i) => v - this.target[i]), R = this.R, z = this.dist - (R[6] * q[0] + R[7] * q[1] + R[8] * q[2]); if (z < 0.1) return null; const f = (this.focal() * this.w) / 2 / z; return [this.w / 2 + (R[0] * q[0] + R[1] * q[1] + R[2] * q[2]) * f, this.h / 2 - (R[3] * q[0] + R[4] * q[1] + R[5] * q[2]) * f, z]; }
  screen() { const out = []; for (let i = 0; i < this.nodes.length; i++) if (this.visible(i)) { const p = this.project(this.pos[i]); if (p) out.push([i, p[0], p[1], p[2]]); } return out; }
  // ---------- touch ----------
  xy(e) { const r = this.over.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; }
  down(e) {
    if (e.pointerType === 'touch' && [...this.pointers.values()].some((p) => p.pen)) return; // palm
    try { this.over.setPointerCapture(e.pointerId); } catch { /* synthetic pointer */ }
    const at = this.xy(e); this.pointers.set(e.pointerId, { at, pen: e.pointerType === 'pen' });
    if (this.pointers.size > 1) { if (this.g?.before) this.selected = this.g.before; this.g = { type: 'pinch' }; this.dirty = true; this.onSelect(); return; }
    const type = e.pointerType === 'pen' ? 'lasso' : e.button > 0 || e.shiftKey ? 'pan' : this.mode === 'tap' ? 'orbit' : this.mode;
    this.g = { type, start: at, moved: 0, path: [at], before: new Set(this.selected) };
    if (type === 'brush') { this.g.hit = new Set(); this.paint(at); }
  }
  move(e) {
    const p = this.pointers.get(e.pointerId); if (!p) return; const at = this.xy(e), [dx, dy] = [at[0] - p.at[0], at[1] - p.at[1]], g = this.g;
    if (g.type === 'pinch' && this.pointers.size > 1) { const [a, b] = [...this.pointers.values()], d0 = Math.hypot(a.at[0] - b.at[0], a.at[1] - b.at[1]); p.at = at; const d1 = Math.hypot(a.at[0] - b.at[0], a.at[1] - b.at[1]); if (d0 > 4 && d1 > 4) this.zoom(d1 / d0); this.pan(dx / 2, dy / 2); return; }
    p.at = at; if (g.type === 'pinch') return; g.moved = Math.max(g.moved, Math.hypot(at[0] - g.start[0], at[1] - g.start[1]));
    if (g.type === 'orbit') this.rotate(dx, dy); else if (g.type === 'pan') this.pan(dx, dy);
    else for (const x of e.getCoalescedEvents?.().length ? e.getCoalescedEvents() : [e]) { const q = this.xy(x); g.path.push(q); if (g.type === 'brush') this.paint(q); }
    this.dirty = true;
  }
  up(e) {
    if (!this.pointers.delete(e.pointerId)) return; if (this.pointers.size) return; const g = this.g; this.g = null; this.dirty = true;
    if (!g || g.type === 'pinch' || g.type === 'brush' || g.type === 'pan') return;
    if (g.moved < 9) return this.tap(g.start);
    if (g.type === 'lasso' && g.path.length > 2) this.apply(new Set(this.screen().filter(([, x, y]) => inside(x, y, g.path)).map((n) => n[0])), g.before);
  }
  cancel(e) { if (!this.pointers.delete(e.pointerId)) return; if (this.g?.before) this.selected = this.g.before; this.g = null; this.dirty = true; this.onSelect(); }
  tap([x, y]) { let best = null, score = 28; for (const [i, a, b] of this.screen()) { const d = Math.hypot(a - x, b - y); if (d < score) { score = d; best = i; } } if (best === null) return; const s = this.selected; if (this.modifier === 'replace') this.selected = s.size === 1 && s.has(best) ? new Set() : new Set([best]); else if (this.modifier === 'sub' || s.has(best)) s.delete(best); else s.add(best); this.dirty = true; this.onSelect(); }
  paint([x, y]) { for (const [i, a, b] of this.screen()) if (Math.hypot(a - x, b - y) <= this.brush) this.g.hit.add(i); this.g.at = [x, y]; this.apply(this.g.hit, this.g.before); }
  apply(hit, before) { this.selected = this.modifier === 'replace' ? new Set(hit) : new Set(before); if (this.modifier === 'add') hit.forEach((i) => this.selected.add(i)); if (this.modifier === 'sub') hit.forEach((i) => this.selected.delete(i)); this.dirty = true; this.onSelect(); }
  // ---------- live data ----------
  clearTrajectory() { this.traj = { s: [], b: [] }; this.dirty = true; }
  frame(f) { if (f.layer === 0) this.clearTrajectory(); this.traj.s[f.layer] = [f.resid_xyz, f.resid_layer_xyz]; this.traj.b[f.layer] = [f.baseline_xyz, f.baseline_layer_xyz]; const e = f.node_energies ?? [], m = Math.max(1e-9, ...e.map((x) => x[1])); for (const [i, v] of e) if (i < this.glow.length) this.glow[i] = Math.max(0, v / m); this.dirty = true; }
  play() { if (this.running) return; this.running = true; this.dirty = true; let last = performance.now(); const loop = (t) => { if (!this.running) return; const dt = Math.min(0.1, Math.max(0, t - last) / 1000); last = t; let hot = false; for (let i = 0; i < this.glow.length; i++) if (this.glow[i] > 0.01) { this.glow[i] *= Math.exp(-1.6 * dt); hot = true; } if (this.dirty || hot) { this.dirty = false; this.draw(); } this.raf = requestAnimationFrame(loop); }; this.raf = requestAnimationFrame(loop); }
  pause() { this.running = false; cancelAnimationFrame(this.raf); }
  draw() {
    const box = this.over.parentElement.getBoundingClientRect(), dpr = Math.min(2, devicePixelRatio || 1); this.w = Math.max(1, box.width); this.h = Math.max(1, box.height); this.frames++;
    for (const c of [this.canvas, this.over]) { const W = Math.round(this.w * dpr), H = Math.round(this.h * dpr); if (c.width !== W || c.height !== H) { c.width = W; c.height = H; } }
    const g = this.gl; if (g) { const s = new Float32Array(this.nodes.length * 4); this.nodes.forEach((n, i) => s.set([this.size(i), this.glow[i], this.hooked.has(n.id) ? 2 : this.selected.has(i) ? 1 : 0, this.visible(i) ? 1 : 0], i * 4)); this.put('s', s); g.viewport(0, 0, this.canvas.width, this.canvas.height); g.clear(g.COLOR_BUFFER_BIT); g.uniformMatrix3fv(this.U.R, true, this.R); g.uniform4f(this.U.V, this.dist, this.focal(), this.canvas.width, this.canvas.height); g.uniform3fv(this.U.T, this.target); g.uniform1f(this.U.dpr, dpr);
      if (this.marks) { this.put('s', new Float32Array(this.landmarks.flatMap((l) => l.at.flatMap(([i, d]) => [this.size(i), 0, -1 - d, this.visible(i) ? 1 : 0]))), this.ringBuf); g.bindVertexArray(this.ringVao); g.drawArraysInstanced(g.TRIANGLE_STRIP, 0, 4, this.marks); g.bindVertexArray(this.cloudVao); }
      g.drawArraysInstanced(g.TRIANGLE_STRIP, 0, 4, this.nodes.length); }
    const c = this.c; c.setTransform(dpr, 0, 0, dpr, 0, 0); c.clearRect(0, 0, this.w, this.h); c.lineJoin = c.lineCap = 'round'; c.font = '600 13px system-ui';
    const k = this.layered ? 1 : 0, raw = [...this.traj.s, ...this.traj.b].filter(Boolean).map((x) => x[k]), big = Math.max(1, ...raw.flatMap((p) => (k ? p.slice(0, 2) : p).map(Math.abs)));
    const line = (t) => t.filter(Boolean).map((x) => this.project(this.world(k ? [x[k][0] / big, x[k][1] / big, x[k][2]] : x[k].map((v) => v / big)))).filter(Boolean), S = line(this.traj.s), B = line(this.traj.b);
    const path = (p, style, w) => { c.beginPath(); p.forEach((q, i) => (i ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]))); c.strokeStyle = style; c.lineWidth = w; c.stroke(); };
    if (S.length > 1) { c.beginPath(); [...S, ...B.slice().reverse()].forEach((q, i) => (i ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]))); c.fillStyle = 'rgba(255,140,90,.16)'; c.fill(); path(B, 'rgba(190,225,240,.55)', 8); path(S, 'rgba(255,150,80,.3)', 9); path(S, '#ffa45c', 3); const e = S.at(-1), b = B.at(-1), low = e[1] > b[1]; c.fillStyle = '#cfe6f0'; c.fillText('Baseline', b[0] + 10, b[1] + (low ? -10 : 18)); c.fillStyle = '#ffb980'; c.fillText('Steered', e[0] + 10, e[1] + (low ? 18 : -10)); }
    if (this.layered && this.L) { c.fillStyle = '#8593a1'; c.textAlign = 'center'; for (let l = 0; l < this.L; l += 4) { const p = this.project([(2 * l / (this.L - 1) - 1) * 1.7, -0.95, 0]); if (p) c.fillText(`L${l}`, p[0], p[1]); } c.textAlign = 'left'; }
    const taken = []; for (const l of this.landmarks) { // name each landmark just above its highest weight
      let x = 0, n = 0, y = Infinity; for (const [i] of l.at) if (this.visible(i)) { const p = this.project(this.pos[i]); if (p) { x += p[0]; y = Math.min(y, p[1]); n++; } } if (!n) continue;
      const name = l.name.length > 28 ? `${l.name.slice(0, 27)}…` : l.name, w = c.measureText(name).width + 28, X = Math.max(4, Math.min(this.w - w - 4, x / n - w / 2)); let Y = Math.max(130, Math.min(this.h - 110, y - 44));
      while (taken.some(([a, b, v]) => Math.abs(b - Y) < 27 && X < a + v + 4 && a < X + w + 4)) Y += 28; taken.push([X, Y, w]);
      c.fillStyle = 'rgba(9,13,17,.85)'; c.strokeStyle = l.color; c.lineWidth = 1.5; c.beginPath(); c.roundRect(X, Y, w, 24, 12); c.fill(); c.stroke(); c.beginPath(); c.arc(X + 13, Y + 12, 4, 0, 7); c.fillStyle = l.color; c.fill(); c.fillStyle = '#e6ebf0'; c.fillText(name, X + 22, Y + 17); }
    const groups = new Map(); if (this.hooked.size) this.nodes.forEach((n, i) => { const b = this.hooked.get(n.id); if (b && this.visible(i)) { const p = this.project(this.pos[i]); if (p) { const x = groups.get(b) ?? [0, 0, 0]; groups.set(b, [x[0] + p[0], x[1] + p[1], x[2] + 1]); } } });
    let row = 0; for (const [b, [x, y, n]] of groups) { const w = c.measureText(b).width + 16, X = x / n - w / 2, Y = y / n - 40 - 28 * row++; c.fillStyle = '#ffa45c'; c.beginPath(); c.roundRect(X, Y, w, 24, 6); c.fill(); c.fillStyle = '#14100c'; c.fillText(b, X + 8, Y + 17); }
    if (this.g?.type === 'lasso' && this.g.path.length > 1) { path(this.g.path, 'rgba(255,255,255,.2)', 10); path(this.g.path, '#fff', 2.5); c.lineTo(...this.g.path[0]); c.fillStyle = 'rgba(255,255,255,.07)'; c.fill(); }
    if (this.g?.type === 'brush' && this.g.at) { c.beginPath(); c.arc(...this.g.at, this.brush, 0, 7); c.fillStyle = 'rgba(255,255,255,.1)'; c.fill(); c.strokeStyle = '#fff'; c.lineWidth = 2; c.stroke(); }
  }
}
