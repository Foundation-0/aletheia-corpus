// The 3D chamber: native WebGL2 for the marks, a 2D canvas on top for labels.
//
// Along the axis: depth, one station per layer.
// Around the axis: distance = log10 of the state's size, twist = how far the state has turned so far.
// Weight cloud: each layer's neurons in that layer's own principal axes, on a square-root scale.
// The cloud and the paths share only the depth axis, and the panel says so.
import { viridis, cividis, iceAmber, num, word, fitCanvas, INK, signed } from './charts.js';
import { FLOW_MODEL, layerSeries, modelName, isBig } from './data.js';

const DX = 0.55; // spacing between layers
const RADIUS = 0.45; // distance per factor of ten in state size
const CLOUD = 1.45;
const TAU = Math.PI * 2;

// ---------- matrices (column-major) ----------
const mul = (a, b) => {
  const o = new Float32Array(16);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) o[c * 4 + r] += a[k * 4 + r] * b[c * 4 + k];
  return o;
};
const perspective = (fov, aspect, near, far) => {
  const f = 1 / Math.tan(fov / 2);
  return new Float32Array([f / aspect, 0, 0, 0, 0, f, 0, 0, 0, 0, (far + near) / (near - far), -1, 0, 0, (2 * far * near) / (near - far), 0]);
};
const sub = (a, b) => a.map((v, i) => v - b[i]);
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = (a) => { const n = Math.hypot(...a) || 1; return a.map((v) => v / n); };

const LINE_VS = `#version 300 es
in vec2 a_corner; in vec3 a_p0; in vec3 a_p1; in vec4 a_c0; in vec4 a_c1; in float a_w;
uniform mat4 u_vp; uniform vec2 u_px; uniform float u_grow;
out vec4 v_c; out float v_e; out float v_x;
void main(){
  vec4 A=u_vp*vec4(a_p0,1.), B=u_vp*vec4(a_p1,1.);
  A.w=max(A.w,.01); B.w=max(B.w,.01);
  vec2 d=(B.xy/B.w-A.xy/A.w)*u_px; float n=length(d); d=n>1e-4?d/n:vec2(1.,0.);
  vec4 P=mix(A,B,a_corner.x);
  P.xy+=vec2(-d.y,d.x)*a_corner.y*(a_w*u_grow+1.)/u_px*P.w;
  gl_Position=P; v_c=mix(a_c0,a_c1,a_corner.x); v_e=a_corner.y; v_x=mix(a_p0.x,a_p1.x,a_corner.x);
}`;
const LINE_FS = `#version 300 es
precision highp float; in vec4 v_c; in float v_e; in float v_x; out vec4 o;
uniform float u_head; uniform float u_flow; uniform float u_soft; uniform float u_gain;
void main(){
  float edge=mix(1.-smoothstep(.55,1.,abs(v_e)), pow(1.-abs(v_e),2.), u_soft);
  float ahead=mix(1., mix(1.,.2,smoothstep(0.,.25,v_x-u_head)), u_flow);
  float pulse=u_flow*exp(-pow((v_x-u_head)/.5,2.));
  float a=v_c.a*edge*ahead*u_gain*(1.+pulse*1.2);
  o=vec4(mix(v_c.rgb,vec3(1.),pulse*.35)*a,a);
}`;
const POINT_VS = `#version 300 es
in vec3 a_p; in vec4 a_c; in float a_s; uniform mat4 u_vp; uniform float u_scale; uniform float u_head; uniform float u_flow; out vec4 v_c;
void main(){ gl_Position=u_vp*vec4(a_p,1.); gl_PointSize=max(2.,a_s*u_scale/gl_Position.w);
  float k=mix(1.,mix(1.,.25,smoothstep(.05,.3,a_p.x-u_head)),u_flow); v_c=vec4(a_c.rgb,a_c.a*k); }`;
const POINT_FS = `#version 300 es
precision highp float; in vec4 v_c; out vec4 o;
void main(){ float r=length(gl_PointCoord-.5)*2.; float a=v_c.a*(1.-smoothstep(.78,1.,r)); if(a<.004)discard; o=vec4(mix(v_c.rgb,vec3(1.),.35*(1.-smoothstep(0.,.55,r)))*a,a); }`;
const CLOUD_VS = `#version 300 es
in vec3 a_q; uniform mat4 u_vp; uniform float u_per; uniform float u_layers; uniform float u_scale; uniform float u_head; uniform float u_dim; out float v_a;
void main(){ float l=floor(float(gl_VertexID)/u_per); float x=(l-(u_layers-1.)*.5)*${DX}+a_q.z*.2;
  gl_Position=u_vp*vec4(x,a_q.x*${CLOUD},a_q.y*${CLOUD},1.);
  gl_PointSize=clamp(.03*u_scale/gl_Position.w,1.,5.);
  float near=exp(-pow((x-u_head)/.45,2.)); float fog=clamp(1.7-gl_Position.w*.055,.25,1.);
  v_a=u_dim*fog*(.1+.42*near); }`;
const CLOUD_FS = `#version 300 es
precision mediump float; in float v_a; out vec4 o;
void main(){ float r=length(gl_PointCoord-.5)*2.; float a=v_a*(1.-smoothstep(.5,1.,r)); o=vec4(vec3(.52,.68,.80)*a,a); }`;

function program(gl, vs, fs) {
  const p = gl.createProgram();
  for (const [type, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
    const s = gl.createShader(type);
    gl.shaderSource(s, src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
    gl.attachShader(p, s);
  }
  gl.linkProgram(p);
  if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
  const u = {};
  for (let i = 0; i < gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i++) {
    const { name } = gl.getActiveUniform(p, i);
    u[name] = gl.getUniformLocation(p, name);
  }
  return { p, u, a: (n) => gl.getAttribLocation(p, n) };
}

export const CAMERAS = {
  isometric: { yaw: -0.62, pitch: 0.42, dist: 13.2, target: [0, 0, 0] },
  top: { yaw: 0, pitch: 1.5, dist: 16, target: [0, 0, 0] },
  axis: { yaw: -1.5, pitch: 0.06, dist: 13, target: [0, 0, 0] },
};

/** Colour channels for the word paths. `values(token, layer)` returns null where nothing was measured. */
export function pathChannels(D, scene) {
  const { flow } = D;
  const r = scene.replay?.layers;
  const last = scene.tokens.length - 1;
  const paths = scene.paths;
  const grid = (rows) => (t, l) => (paths && rows[l] ? rows[l][t] : null);
  const replay = (f) => (t, l) => (r && t === last ? f(l) : null);
  const sum = (xs) => xs.reduce((a, b) => a + b, 0);
  return [
    { id: 'depth', name: 'Layer depth', scale: cividis, values: (t, l) => l, fmt: (v) => String(v) },
    { id: 'order', name: 'Order-swap error', scale: viridis, off: !paths, values: grid(flow.order), note: 'Size of the change when attention and MLP swap places, relative to the block’s own step.' },
    { id: 'curvature', name: 'Two-word curvature', scale: viridis, off: !paths, values: grid(flow.curv), note: 'Average interaction with every other word. Not measured in the last layer.' },
    { id: 'gain', name: 'MLP reaction gain', scale: iceAmber, centre: 0, off: !r, values: replay((l) => r.gain[l][0][0]), note: 'Below zero, the MLP pushes against what attention just wrote. Captured for the last word only.' },
    { id: 'push', name: 'Direct push toward the answer', scale: iceAmber, centre: 0, off: !r, values: replay((l) => sum(r.dla[l][0])), note: 'Sum of every head’s direct contribution to the final top word. Captured for the last word only.' },
    { id: 'shift', name: 'Shift after removing a head', scale: viridis, off: !r, values: replay((l) => r.deltaNorm[l][0] / r.residual[l][0]), note: 'Size of the change relative to the state. Captured for the last word only.' },
    { id: 'band', name: 'Scratchpad vs output band (one value per model, see Write ledger)', off: true, never: true, scale: viridis, values: () => null },
  ];
}

/** Per-layer profile channels for models that have no 3D capture. */
export function profileChannels(D, model, suite) {
  const s = layerSeries(D, model, suite);
  const list = [
    { id: 'spread', name: 'Spread to other words', ...s.spread, control: s.spread.control },
    { id: 'order', name: 'Order-swap error', ...s.order },
    { id: 'curvature', name: 'Two-word curvature', ...s.curvature },
    { id: 'sensitivity', name: 'MLP sensitivity vs noise', real: s.sensitivity.real, control: s.sensitivity.real.map(() => 1) },
  ];
  if (isBig(model)) {
    const live = D.tuning.live[suite].per_layer_shifts;
    list.unshift({ id: 'tuning', name: 'Attention-survival shift, Base to Instruct', real: live.delta_attn_survival, diverging: true },
      { id: 'weights', name: 'Weight change, Base to Instruct', real: D.tuning.layer_total_rel_frob });
  }
  return list.map((c) => ({ ...c, scale: c.diverging ? iceAmber : viridis }));
}

export class Chamber {
  constructor(canvas, overlay, D, store) {
    this.canvas = canvas;
    this.overlay = overlay;
    this.D = D;
    this.store = store;
    this.cam = structuredClone(CAMERAS.isometric);
    this.goal = null;
    this.head = store.get().layer; // continuous playhead, in layers
    this.dirty = true;
    this.nodes = [];
    this.fps = 0;
    this.still = matchMedia('(prefers-reduced-motion: reduce)').matches;
    const gl = canvas.getContext('webgl2', { antialias: true, alpha: false, powerPreference: 'high-performance' });
    if (!gl) throw new Error('This browser does not offer WebGL2, so the 3D view cannot be drawn. The other views still work.');
    this.gl = gl;
    this.line = program(gl, LINE_VS, LINE_FS);
    this.point = program(gl, POINT_VS, POINT_FS);
    this.cloud = program(gl, CLOUD_VS, CLOUD_FS);
    this.makeBuffers();
    this.bindPointer();
    new ResizeObserver(() => { this.dirty = true; }).observe(canvas.parentElement);
    this.rebuild();
    let last = performance.now();
    const loop = (now) => {
      const dt = Math.min(0.1, (now - last) / 1000);
      last = now;
      this.tick(dt);
      requestAnimationFrame(loop);
    };
    requestAnimationFrame(loop);
  }

  makeBuffers() {
    const { gl, D } = this;
    this.cloudVao = gl.createVertexArray();
    gl.bindVertexArray(this.cloudVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, D.cloud.neurons, gl.STATIC_DRAW);
    const q = this.cloud.a('a_q');
    gl.enableVertexAttribArray(q);
    gl.vertexAttribPointer(q, 3, gl.BYTE, true, 3, 0);
    this.cloudCount = D.cloud.neurons.length / 3;

    const corners = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, corners);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([0, -1, 0, 1, 1, -1, 1, 1]), gl.STATIC_DRAW);
    const lines = () => {
      const vao = gl.createVertexArray();
      const buf = gl.createBuffer();
      gl.bindVertexArray(vao);
      gl.bindBuffer(gl.ARRAY_BUFFER, corners);
      const c = this.line.a('a_corner');
      gl.enableVertexAttribArray(c);
      gl.vertexAttribPointer(c, 2, gl.FLOAT, false, 0, 0);
      gl.bindBuffer(gl.ARRAY_BUFFER, buf);
      let at = 0;
      for (const [name, size] of [['a_p0', 3], ['a_p1', 3], ['a_c0', 4], ['a_c1', 4], ['a_w', 1]]) {
        const loc = this.line.a(name);
        gl.enableVertexAttribArray(loc);
        gl.vertexAttribPointer(loc, size, gl.FLOAT, false, 60, at);
        gl.vertexAttribDivisor(loc, 1);
        at += size * 4;
      }
      return { vao, buf, n: 0 };
    };
    this.frame = lines(); // stations and profile rings
    this.paths = lines(); // word paths
    this.links = lines(); // whatever belongs to the current layer
    const pv = gl.createVertexArray();
    const pb = gl.createBuffer();
    gl.bindVertexArray(pv);
    gl.bindBuffer(gl.ARRAY_BUFFER, pb);
    let at = 0;
    for (const [name, size] of [['a_p', 3], ['a_c', 4], ['a_s', 1]]) {
      const loc = this.point.a(name);
      gl.enableVertexAttribArray(loc);
      gl.vertexAttribPointer(loc, size, gl.FLOAT, false, 32, at);
      at += size * 4;
    }
    this.dots = { vao: pv, buf: pb, n: 0 };
    gl.bindVertexArray(null);
  }

  // ---------- geometry ----------
  get flowing() { return this.store.get().model === FLOW_MODEL; }
  x(l) { return (l - (this.store.layerCount() - 1) / 2) * DX; }

  /** Where a word's state sits after layer l. l = -1 is the word embedding. */
  place(t, l) {
    const s = this.store.get();
    const scene = this.store.scene();
    const { flow } = this.D;
    if (scene.paths && s.layout === 'basis') {
      const c = this.basis[t][l + 1];
      return [c[0], c[1], c[2]];
    }
    let size, angle;
    const start = (t / scene.tokens.length) * TAU; // starting angle only separates the words; it is not data
    if (scene.paths) {
      const k = t * (flow.L + 1) + l + 1;
      size = flow.norm[k];
      angle = start + this.twist[k];
    } else {
      const r = scene.replay.layers;
      size = r.residual[Math.max(0, l)][0];
      angle = this.replayTwist[Math.max(0, l)];
    }
    const rad = RADIUS * Math.log10(Math.max(1, size));
    return [this.x(l), rad * Math.cos(angle), rad * Math.sin(angle)];
  }

  prepare() {
    const { flow } = this.D;
    const scene = this.store.scene();
    if (!this.twist) {
      this.twist = new Float32Array(flow.turn.length);
      for (let t = 0; t < flow.T; t++) for (let l = 1; l <= flow.L; l++) { const k = t * (flow.L + 1) + l; this.twist[k] = this.twist[k - 1] + flow.turn[k]; }
      // The captured three-axis projection, summed over writes, on a signed log scale in units of its storage step.
      const log = (v) => Math.sign(v) * Math.log1p(Math.abs(v) / flow.ribbonStep);
      this.basis = Array.from({ length: flow.T }, (_, t) => {
        const p = [0, 0, 0];
        const out = [];
        for (let i = 0; i <= 2 * flow.L; i++) {
          for (let c = 0; c < 3; c++) p[c] += flow.ribbons[(i * flow.T + t) * 3 + c];
          if (i % 2 === 0) out.push([log(p[0]) * 1.1, log(p[1]) * 1.1, log(p[2]) * 1.1]);
        }
        return out;
      });
    }
    if (!scene.paths) {
      let a = 0;
      this.replayTwist = scene.replay.layers.turn.map((c) => (a += Math.acos(Math.min(1, Math.max(-1, c[0])))));
    }
  }

  upload(batch, data, stride) {
    const { gl } = this;
    gl.bindBuffer(gl.ARRAY_BUFFER, batch.buf);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(data), gl.DYNAMIC_DRAW);
    batch.n = data.length / stride;
  }

  channel() {
    const s = this.store.get();
    const list = this.flowing ? pathChannels(this.D, this.store.scene()) : profileChannels(this.D, s.model, s.suite);
    return list.find((c) => c.id === s.channel && !c.off) ?? list.find((c) => !c.off);
  }

  /** Range of a channel over everything on screen. Extreme cells are clipped at the 98th percentile. */
  range(ch, cells) {
    const vals = cells.filter((v) => v !== null).sort((a, b) => a - b);
    if (!vals.length) return [0, 1];
    const hi = vals[Math.min(vals.length - 1, Math.floor(vals.length * 0.98))];
    if (ch.centre === 0 || ch.diverging) { const m = Math.max(Math.abs(vals[0]), Math.abs(hi)); return [-m, m]; }
    return [vals[0], hi === vals[0] ? hi + 1 : hi];
  }

  /** What the geometry depends on. A frame can fall between a state change and the rebuild it triggers. */
  get subject() { const s = this.store.get(); return `${s.model} ${s.scene} ${s.layout} ${s.suite} ${s.channel}`; }

  rebuild() {
    this.built = this.subject;
    this.prepare();
    this.nodes = [];
    this.ch = this.channel();
    if (this.flowing) this.buildPaths(); else this.buildProfile();
    this.buildLinks();
    this.dirty = true;
  }

  colour(v, a = 1) {
    if (v === null || v === undefined || !Number.isFinite(v)) return [0.4, 0.45, 0.5, a * 0.55];
    const [lo, hi] = this.span;
    let t = (v - lo) / (hi - lo);
    if (!(this.ch.centre === 0 || this.ch.diverging)) t = 0.18 + 0.82 * t; // lift the darkest steps off the background
    const c = this.ch.scale(t).map((x) => x / 255);
    if (this.ch.centre === 0 || this.ch.diverging) { const lift = 0.22 * (1 - Math.abs(2 * t - 1)); return [...c.map((x) => x + lift), a]; }
    return [...c, a];
  }

  station(out, l, r, rgba, w, seg = 56) {
    const x = this.x(l);
    for (let i = 0; i < seg; i++) {
      const a = (i / seg) * TAU, b = ((i + 1) / seg) * TAU;
      out.push(x, r * Math.cos(a), r * Math.sin(a), x, r * Math.cos(b), r * Math.sin(b), ...rgba, ...rgba, w);
    }
  }

  buildPaths() {
    const s = this.store.get();
    const scene = this.store.scene();
    const L = this.store.layerCount();
    const basis = scene.paths && s.layout === 'basis';
    const tokens = scene.paths ? scene.tokens.map((_, t) => t) : [scene.tokens.length - 1];
    this.span = this.range(this.ch, tokens.flatMap((t) => Array.from({ length: L }, (_, l) => this.ch.values(t, l))));
    const frame = [], lines = [], dots = [];
    if (!basis) {
      frame.push(this.x(-1), 0, 0, this.x(L), 0, 0, 0.3, 0.36, 0.42, 0.8, 0.3, 0.36, 0.42, 0.8, 0.6);
      for (let l = 0; l < L; l += 4) this.station(frame, l, CLOUD, [0.35, 0.42, 0.5, 0.35], 0.4);
    } else {
      for (let c = 0; c < 3; c++) { const a = [0, 0, 0], b = [0, 0, 0]; a[c] = -5.5; b[c] = 5.5; frame.push(...a, ...b, 0.35, 0.42, 0.5, 0.6, 0.35, 0.42, 0.5, 0.6, 0.6); }
    }
    for (const t of tokens) {
      const on = t === s.token;
      const alpha = on ? 1 : 0.5;
      const from = scene.paths ? -1 : 0;
      let prev = this.place(t, from);
      let prevC = this.colour(this.ch.values(t, Math.max(0, from)), alpha);
      for (let l = from; l < L; l++) {
        const p = this.place(t, l);
        const v = l < 0 ? null : this.ch.values(t, l);
        const c = l < 0 ? prevC : this.colour(v, alpha);
        if (l > from) lines.push(...prev, ...p, ...prevC, ...c, on ? 3 : 1.3);
        if (l >= 0) {
          const w = scene.paths
            ? Math.hypot(this.D.flow.write[t * (2 * L + 1) + 2 * l + 1], this.D.flow.write[t * (2 * L + 1) + 2 * l + 2])
            : Math.hypot(scene.replay.layers.attention[l][0], scene.replay.layers.mlp[l][0]);
          const size = 0.045 + 0.055 * Math.max(0, Math.log10(Math.max(1, w)) - 1); // node size = log of this layer's write
          dots.push(...p, ...c.slice(0, 3), on ? 1 : 0.7, size * (on ? 1.5 : 1));
          this.nodes.push({ t, l, p });
        }
        prev = p;
        prevC = c;
      }
    }
    // The shock of the removed head, as a halo whose width follows the measured change.
    if (s.knock && s.zoom >= 3 && scene.replay && !basis) {
      const r = scene.replay.layers;
      const t = scene.tokens.length - 1;
      for (let l = scene.replay.ablation[0]; l < L - 1; l++) {
        const a = r.deltaNorm[l][0] / r.residual[l][0], b = r.deltaNorm[l + 1][0] / r.residual[l + 1][0];
        const c = [0.95, 0.42, 0.2, 0.5];
        lines.push(...this.place(t, l), ...this.place(t, l + 1), ...c, ...c, 60 * (a + b));
      }
    }
    if (s.zoom >= 1 && !basis) this.pushHeads(dots, scene);
    this.upload(this.frame, frame, 15);
    this.upload(this.paths, lines, 15);
    this.baseDots = dots;
  }

  headPlace(l, h) {
    const { heads, heads_per_layer: H } = this.D.cloud;
    const at = (l * H + h) * 3;
    let top = 0;
    for (let i = l * H * 3; i < (l + 1) * H * 3; i++) top = Math.max(top, Math.abs(heads[i]));
    const q = [0, 1, 2].map((c) => Math.sign(heads[at + c]) * Math.sqrt(Math.abs(heads[at + c]) / top));
    return [this.x(l) + q[2] * 0.2, q[0] * CLOUD, q[1] * CLOUD];
  }

  pushHeads(dots, scene) {
    const H = this.D.cloud.heads_per_layer;
    const r = scene.replay?.layers;
    const cut = scene.replay?.ablation;
    for (let l = 0; l < this.store.layerCount(); l++) {
      const top = r ? Math.max(...r.headNorm[l][0]) : 1;
      for (let h = 0; h < H; h++) {
        const hit = cut && cut[0] === l && cut[1] === h;
        const size = hit ? 0.17 : r ? 0.03 + 0.07 * (r.headNorm[l][0][h] / top) : 0.05;
        dots.push(...this.headPlace(l, h), ...(hit ? [0.95, 0.42, 0.2, 1] : [0.72, 0.8, 0.88, 0.32]), size);
      }
    }
  }

  buildProfile() {
    const L = this.store.layerCount();
    const { real, control } = this.ch;
    const all = [...real, ...(control ?? [])].filter((v) => v !== null);
    const top = Math.max(...all.map(Math.abs));
    this.span = this.range(this.ch, real);
    const radius = (v) => 0.15 + 1.75 * (Math.abs(v) / top); // ring radius is proportional to the measured value
    this.ringRadius = real.map((v) => (v === null ? null : radius(v)));
    const frame = [], dots = [];
    frame.push(this.x(-1), 0, 0, this.x(L), 0, 0, 0.3, 0.36, 0.42, 0.8, 0.3, 0.36, 0.42, 0.8, 0.6);
    const hull = (vals, tint, w, ribs) => {
      const have = vals.map((v, l) => [v, l]).filter(([v]) => v !== null);
      for (let i = 0; i < have.length; i++) {
        const [v, l] = have[i];
        const c = tint(v);
        this.station(frame, l, radius(v), c, w);
        if (!i) continue;
        const [pv, pl] = have[i - 1];
        const pc = tint(pv);
        for (let k = 0; k < ribs; k++) {
          const a = (k / ribs) * TAU;
          frame.push(this.x(pl), radius(pv) * Math.cos(a), radius(pv) * Math.sin(a), this.x(l), radius(v) * Math.cos(a), radius(v) * Math.sin(a), ...pc.slice(0, 3), pc[3] * 0.45, ...c.slice(0, 3), c[3] * 0.45, w * 0.7);
        }
      }
    };
    if (control) hull(control, () => [0.55, 0.6, 0.66, 0.32], 0.5, 12);
    hull(real, (v) => this.colour(v, 0.95), 1.6, 18);
    real.forEach((v, l) => { if (v !== null) this.nodes.push({ t: 0, l, p: [this.x(l), radius(v), 0] }); });
    this.upload(this.frame, frame, 15);
    this.upload(this.paths, [], 15);
    this.baseDots = dots;
  }

  /** Marks that belong to the current layer only. */
  buildLinks() {
    const s = this.store.get();
    const scene = this.store.scene();
    const lines = [];
    const dots = [...this.baseDots];
    const basis = scene.paths && s.layout === 'basis';
    if (this.flowing && !basis) {
      const l = s.layer;
      this.station(lines, l, CLOUD, [0.75, 0.85, 0.94, 0.75], 0.8);
      if (s.zoom >= 1 && scene.paths) {
        // Influence: how strongly a nudge to the selected word reaches each later word in this layer.
        const F = this.D.flow.flux[l], T = this.D.flow.T;
        const N = scene.tokens.length;
        let top = 1e-9;
        for (let t = 0; t < N; t++) if (t !== s.token) top = Math.max(top, F[t * T + s.token]);
        const a = this.place(s.token, l - 1);
        for (let t = 0; t < N; t++) {
          const v = F[t * T + s.token];
          if (t === s.token || v <= 0) continue;
          const b = this.place(t, l);
          const mid = [(a[0] + b[0]) / 2, (a[1] + b[1]) * 0.8, (a[2] + b[2]) * 0.8];
          const c = [0.35, 0.92, 0.78, 0.15 + 0.8 * (v / top)];
          let p = a;
          for (let i = 1; i <= 14; i++) {
            const u = i / 14;
            const q = a.map((_, k) => (1 - u) * (1 - u) * a[k] + 2 * u * (1 - u) * mid[k] + u * u * b[k]);
            lines.push(...p, ...q, ...c, ...c, 0.6 + 3 * (v / top));
            p = q;
          }
        }
      }
      if (s.zoom >= 2 && scene.replay) {
        const r = scene.replay.layers;
        const here = this.place(scene.tokens.length - 1, l);
        const per = this.D.cloud.neurons_per_layer, q = this.D.cloud.neurons;
        const top = Math.max(...r.firing[l][0].map(Math.abs));
        r.neurons[l][0].forEach((n, i) => {
          const at = (l * per + n) * 3;
          const p = [this.x(l) + (q[at + 2] / 127) * 0.2, (q[at] / 127) * CLOUD, (q[at + 1] / 127) * CLOUD];
          const f = r.firing[l][0][i];
          const rgb = f > 0 ? [0.96, 0.66, 0.25] : [0.5, 0.78, 0.98];
          const k = Math.abs(f) / top;
          dots.push(...p, ...rgb, 1, 0.07 + 0.09 * k);
          lines.push(...here, ...p, ...rgb, 0.15 + 0.4 * k, ...rgb, 0.15 + 0.4 * k, 0.5 + k);
        });
        const next = r.nextHead[l];
        if (next) {
          const nw = r.nextWeight[l][0];
          const wTop = Math.max(...nw.flat());
          next[0].forEach((pair, h) => pair.forEach((g, i) => {
            const k = nw[h][i] / wTop;
            const c = [0.72, 0.8, 0.88, 0.06 + 0.35 * k * k];
            lines.push(...this.headPlace(l, h), ...this.headPlace(l + 1, g), ...c, ...c, 0.5);
          }));
        }
      }
    } else if (!this.flowing) {
      const r = this.ringRadius[s.layer];
      if (r !== null) this.station(lines, s.layer, r, [1, 1, 1, 0.9], 2.4);
    }
    this.upload(this.links, lines, 15);
    this.upload(this.dots, dots, 8);
    this.dirty = true;
  }

  // ---------- frame ----------
  tick(dt) {
    if (this.built !== this.subject) return;
    const s = this.store.get();
    const L = this.store.layerCount();
    if (s.playing) {
      this.head += dt * 4 * s.speed;
      if (this.head >= L - 1 + 0.6) this.head = 0; // short rest on the last layer, then again from the top
      const l = Math.min(L - 1, Math.round(this.head));
      if (l !== s.layer) this.store.set({ layer: l });
      this.fps = this.fps ? this.fps * 0.93 + (1 / Math.max(dt, 1e-3)) * 0.07 : 1 / Math.max(dt, 1e-3);
      this.dirty = true;
    } else {
      this.fps = 0;
      const d = s.layer - this.head;
      if (Math.abs(d) > 0.002) { this.head = this.still ? s.layer : this.head + d * Math.min(1, dt * 12); this.dirty = true; } else this.head = s.layer;
    }
    if (this.goal) {
      let left = 0;
      const k = this.still ? 1 : Math.min(1, dt * 8);
      for (const f of ['yaw', 'pitch', 'dist']) { const d = this.goal[f] - this.cam[f]; this.cam[f] += d * k; left += Math.abs(d); }
      this.cam.target = this.cam.target.map((v, i) => { const d = this.goal.target[i] - v; left += Math.abs(d); return v + d * k; });
      if (left < 0.004) this.goal = null;
      this.dirty = true;
    }
    if (this.dirty) { this.dirty = false; this.draw(); }
  }

  view(w, h) {
    const { yaw, pitch, dist, target } = this.cam;
    const back = [Math.sin(yaw) * Math.cos(pitch), Math.sin(pitch), Math.cos(yaw) * Math.cos(pitch)];
    const fit = Math.max(1, 1.45 / (w / h)); // step back in narrow windows so all layers stay in view
    const eye = target.map((v, i) => v + back[i] * dist * fit);
    const f = unit(sub(target, eye));
    const right = unit(cross(f, [0, 1, 0]));
    const up = cross(right, f);
    this.axes = { right, up };
    const V = new Float32Array([right[0], up[0], -f[0], 0, right[1], up[1], -f[1], 0, right[2], up[2], -f[2], 0, -dot(right, eye), -dot(up, eye), dot(f, eye), 1]);
    return mul(perspective(0.62, w / h, 0.1, 120), V);
  }

  draw() {
    const { gl, canvas } = this;
    const box = canvas.parentElement.getBoundingClientRect();
    const w = Math.max(1, box.width), h = Math.max(1, box.height);
    const dpr = Math.min(2, devicePixelRatio || 1);
    if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) { canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr); }
    const s = this.store.get();
    const basis = this.flowing && this.store.scene().paths && s.layout === 'basis';
    this.vp = this.view(w, h);
    const headX = this.x(this.head);
    const flow = this.flowing && !basis ? 1 : 0;
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.clearColor(0.035, 0.05, 0.065, 1);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.enable(gl.BLEND);
    const over = () => gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    over();
    const pointScale = canvas.height * 1.55;

    if (this.flowing && !basis) {
      gl.useProgram(this.cloud.p);
      const u = this.cloud.u;
      gl.uniformMatrix4fv(u.u_vp, false, this.vp);
      gl.uniform1f(u.u_per, this.D.cloud.neurons_per_layer);
      gl.uniform1f(u.u_layers, this.D.cloud.layers);
      gl.uniform1f(u.u_scale, pointScale);
      gl.uniform1f(u.u_head, headX);
      gl.uniform1f(u.u_dim, 0.8);
      gl.bindVertexArray(this.cloudVao);
      gl.drawArrays(gl.POINTS, 0, this.cloudCount);
    }
    const lines = (b, soft, grow, gain, follow) => {
      if (!b.n) return;
      gl.useProgram(this.line.p);
      const u = this.line.u;
      gl.uniformMatrix4fv(u.u_vp, false, this.vp);
      gl.uniform2f(u.u_px, canvas.width / 2, canvas.height / 2);
      gl.uniform1f(u.u_grow, grow * dpr);
      gl.uniform1f(u.u_head, headX);
      gl.uniform1f(u.u_flow, follow);
      gl.uniform1f(u.u_soft, soft);
      gl.uniform1f(u.u_gain, gain);
      gl.bindVertexArray(b.vao);
      gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, b.n);
    };
    lines(this.frame, 0, 1, 1, 0);
    gl.blendFunc(gl.ONE, gl.ONE); // glow under the paths
    lines(this.paths, 1, 4.5, 0.2, flow);
    over();
    lines(this.paths, 0, 1, 1, flow);
    lines(this.links, 0, 1, 1, 0);
    if (this.dots.n) {
      gl.useProgram(this.point.p);
      gl.uniformMatrix4fv(this.point.u.u_vp, false, this.vp);
      gl.uniform1f(this.point.u.u_scale, pointScale);
      gl.uniform1f(this.point.u.u_head, headX);
      gl.uniform1f(this.point.u.u_flow, flow);
      gl.bindVertexArray(this.dots.vao);
      gl.drawArrays(gl.POINTS, 0, this.dots.n);
    }
    gl.bindVertexArray(null);
    this.labels(w, h, basis);
    this.onFrame?.();
  }

  project(p, w, h) {
    const m = this.vp;
    const cw = m[3] * p[0] + m[7] * p[1] + m[11] * p[2] + m[15];
    if (cw < 0.1) return null;
    return [((m[0] * p[0] + m[4] * p[1] + m[8] * p[2] + m[12]) / cw * 0.5 + 0.5) * w, (0.5 - (m[1] * p[0] + m[5] * p[1] + m[9] * p[2] + m[13]) / cw * 0.5) * h];
  }

  labels(w, h, basis) {
    const c = fitCanvas(this.overlay, w, h);
    const s = this.store.get();
    const scene = this.store.scene();
    const L = this.store.layerCount();
    const used = [];
    const label = (text, p, { colour = INK.soft, weight = 400, size = 11, dx = 0, dy = 0, force = false, align = 'center' } = {}) => {
      if (!p) return;
      c.font = `${weight} ${size}px system-ui, sans-serif`;
      c.textAlign = align;
      const tw = c.measureText(text).width;
      const left = p[0] + dx - (align === 'center' ? tw / 2 : 0);
      const b = [left - 3, p[1] + dy - size, left + tw + 3, p[1] + dy + 4];
      if (!force && used.some((o) => b[0] < o[2] && b[2] > o[0] && b[1] < o[3] && b[3] > o[1])) return;
      used.push(b);
      c.fillStyle = 'rgba(9,13,17,.72)';
      c.fillRect(b[0], b[1], b[2] - b[0], b[3] - b[1]);
      c.fillStyle = colour;
      c.fillText(text, p[0] + dx, p[1] + dy);
    };
    const ring = (p, r, colour, lw = 1.5) => { if (!p) return; c.beginPath(); c.arc(p[0], p[1], r, 0, TAU); c.strokeStyle = colour; c.lineWidth = lw; c.stroke(); };

    if (this.flowing) {
      const last = scene.tokens.length - 1;
      const sel = this.project(this.place(s.token, s.layer), w, h);
      ring(sel, 9, '#fff', 2);
      label(`${word(scene.tokens[s.token])}, layer ${s.layer}`, sel, { colour: '#fff', weight: 600, size: 12, dy: -16, force: true });
      if (s.hover && (scene.paths ? s.hover.token <= last : s.hover.token === last)) {
        const p = this.project(this.place(s.hover.token, s.hover.layer), w, h);
        ring(p, 7, '#ffd084', 1.5);
        label(`${word(scene.tokens[s.hover.token])}, layer ${s.hover.layer}`, p, { colour: '#ffd084', dy: 22, force: true });
      }
      if (s.zoom >= 1 && scene.replay && !basis) {
        const [l, k] = scene.replay.ablation;
        label(`Layer ${l}, head ${k}${s.knock ? ' removed' : ''}`, this.project(this.headPlace(l, k), w, h), { colour: '#ff9b6b', dy: 20, force: true });
      }
      if (scene.paths) scene.tokens.forEach((t, i) => label(word(t), this.project(this.place(i, L - 1), w, h), { dx: 10, dy: 4, align: 'left', colour: i === s.token ? '#fff' : INK.soft }));
    } else if (this.ringRadius[s.layer] !== null) {
      label(`Layer ${s.layer}: ${this.ch.diverging ? signed(this.ch.real[s.layer]) : num(this.ch.real[s.layer])}`, this.project([this.x(s.layer), this.ringRadius[s.layer], 0], w, h), { colour: '#fff', weight: 600, size: 12, dy: -10, force: true });
    }
    if (basis) {
      ['Axis 1', 'Axis 2', 'Axis 3'].forEach((n, i) => { const p = [0, 0, 0]; p[i] = 5.7; label(n, this.project(p, w, h)); });
    } else {
      for (let l = 0; l < L; l += L > 14 ? 4 : 2) label(String(l), this.project([this.x(l), -CLOUD - 0.35, 0], w, h), { colour: INK.faint });
      label('Layer', this.project([this.x(-2.2), -CLOUD - 0.35, 0], w, h), { colour: INK.faint });
    }
  }

  // ---------- pointer ----------
  bindPointer() {
    const el = this.overlay;
    let drag = null;
    el.addEventListener('contextmenu', (e) => e.preventDefault());
    el.addEventListener('pointerdown', (e) => { drag = { x: e.clientX, y: e.clientY, pan: e.button === 2 || e.shiftKey, moved: 0 }; el.setPointerCapture(e.pointerId); });
    el.addEventListener('pointermove', (e) => {
      if (drag) {
        const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
        drag.x = e.clientX; drag.y = e.clientY; drag.moved += Math.abs(dx) + Math.abs(dy);
        this.goal = null;
        if (drag.pan) {
          const k = this.cam.dist * 0.0009;
          const { right, up } = this.axes;
          this.cam.target = this.cam.target.map((v, i) => v - right[i] * dx * k + up[i] * dy * k);
        } else {
          this.cam.yaw -= dx * 0.006;
          this.cam.pitch = Math.max(-1.5, Math.min(1.5, this.cam.pitch + dy * 0.006));
        }
        this.dirty = true;
      } else {
        const n = this.pick(e);
        el.style.cursor = n ? 'pointer' : 'grab';
        this.onHover?.(n, e);
      }
    });
    el.addEventListener('pointerup', (e) => {
      const n = drag && drag.moved < 4 && !drag.pan ? this.pick(e) : null;
      drag = null;
      if (n) this.store.set(this.flowing ? { layer: n.l, token: n.t } : { layer: n.l });
    });
    el.addEventListener('pointercancel', () => { drag = null; });
    el.addEventListener('pointerleave', () => this.onHover?.(null));
    el.addEventListener('wheel', (e) => {
      e.preventDefault();
      this.goal = null;
      this.cam.dist = Math.max(2.5, Math.min(45, this.cam.dist * Math.exp(e.deltaY * 0.0011)));
      this.dirty = true;
    }, { passive: false });
  }

  pick(e) {
    const r = this.overlay.getBoundingClientRect();
    let best = null, near = 14;
    for (const n of this.nodes) {
      const p = this.project(n.p, r.width, r.height);
      if (!p) continue;
      const d = Math.hypot(p[0] - (e.clientX - r.left), p[1] - (e.clientY - r.top));
      if (d < near) { near = d; best = n; }
    }
    return best;
  }

  look(name) { this.goal = structuredClone(CAMERAS[name]); this.dirty = true; }
}
