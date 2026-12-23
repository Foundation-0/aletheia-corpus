// Offline stand-in for the live server: same routes, same events. It runs a small toy network,
// so edits have downstream effects inside the toy, but its activity, text and KL never come from a real model.
// Two files are real: the SmolLM2 weight layout, and one saved capture with source "live".
import { GroupStore, newId } from './groups.js';
export const MODELS = [
  { id: 'smollm2-360m', name: 'SmolLM2-360M', L: 32, H: 15, d: 960, mlp: 2560, vram_mib: 760 },
  { id: 'qwen2.5-0.5b', name: 'Qwen2.5-0.5B', L: 24, H: 14, d: 896, mlp: 4864, vram_mib: 1010 },
  { id: 'qwen3-0.6b-diffusion', name: 'Qwen3-0.6B-diffusion', L: 28, H: 16, d: 1024, mlp: 3072, vram_mib: 1240 },
  { id: 'me5-small', name: 'me5-small', L: 12, H: 12, d: 384, mlp: 1536, vram_mib: 480 },
  { id: 'qwen2.5-1.5b-base', name: 'Qwen2.5-1.5B Base', L: 28, H: 12, d: 1536, mlp: 8960, vram_mib: 3010 },
  { id: 'qwen2.5-1.5b-instruct', name: 'Qwen2.5-1.5B Instruct', L: 28, H: 12, d: 1536, mlp: 8960, vram_mib: 3010 },
];
const D = 16;
const hash = (s) => { let h = 2166136261; for (const c of s) h = Math.imul(h ^ c.charCodeAt(0), 16777619); return h >>> 0; };
const rng = (seed) => { let a = seed; return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; };
const gauss = (r) => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(6.283185 * r());
const vec = (seed, n = D) => { const r = rng(seed), v = Array.from({ length: n }, () => gauss(r)), m = Math.hypot(...v); return v.map((x) => x / m); };
const dot = (a, b) => { let s = 0; for (let i = 0; i < D; i++) s += a[i] * b[i]; return s; };
const clip = (x) => Math.max(-1, Math.min(1, x));

export function syntheticGeometry(id) {
  const m = MODELS.find((x) => x.id === id) ?? MODELS[0], r = rng(hash(m.id)), nodes = [];
  const lobes = Array.from({ length: 6 }, (_, i) => vec(hash(`${m.id}lobe${i}`), 3));
  const add = (layer, module, index, tag, label, tight) => {
    const lobe = lobes[Math.floor(r() * lobes.length)], z = (2 * layer) / (m.L - 1) - 1, turn = z * 1.7;
    const p = lobe.map((v) => v * (0.35 + 0.4 * r()) + gauss(r) * tight);
    const xyz = [p[0] * Math.cos(turn) - p[1] * Math.sin(turn), p[0] * Math.sin(turn) + p[1] * Math.cos(turn), p[2]].map((v) => +clip(v).toFixed(4));
    nodes.push({ id: `L${layer}:${tag}:${index}`, layer, module, index, xyz, layer_xyz: [xyz[0], xyz[1], +z.toFixed(4)], norm: +(0.6 + r()).toFixed(3), scratchpad_frac: +(r() * 0.4).toFixed(3), label });
  };
  for (let l = 0; l < m.L; l++) {
    for (let h = 0; h < m.H; h++) add(l, 'attn_head', h, 'head', `L${l} H${h}`, 0.1);
    for (let n = 0; n < 64; n++) { const k = (n * 37 + l * 11) % m.mlp; add(l, 'mlp_neuron', k, 'mlp', `L${l} N${k}`, 0.17); }
    if (id.endsWith('instruct')) for (let k = 0; k < 2; k++) add(l, 'delta_mode', k, 'delta', `L${l} ΔW mode ${k}`, 0.05);
  }
  for (let c = 0; c < 32; c++) { const l = Math.floor((c * m.L) / 32); add(l, 'resid_channel', (c * 29) % m.d, 'resid', `Channel ${(c * 29) % m.d}`, 0.05); }
  return { schema: 'weight_geometry_v1', model_id: m.id, n_layers: m.L, d_model: m.d, n_heads: m.H, d_mlp: m.mlp, basis: { method: 'synthetic_fixture', var3: null }, nodes };
}

const TEXT = `The capital of France is Paris , a city on the river Seine . The capital of Italy is Rome , a city of old stone and light . The horse ran across the open field and into the trees . If two times three is six , then six times two is twelve . The river runs through the city and into the sea . A model learns the shape of language from many words . The light on the water is bright in the morning . The trees are green in summer and gold in autumn . He said the answer is simple and the work is long .`.split(' ');
const VOCAB = [...new Set(TEXT)];
const table = new Map();
TEXT.forEach((w, i) => { for (const n of [1, 2]) if (i >= n) { const k = TEXT.slice(i - n, i).join(' ').toLowerCase(); if (!table.has(k)) table.set(k, new Map()); const t = table.get(k); t.set(w, (t.get(w) ?? 0) + 1); } });
const emb = VOCAB.map((w) => vec(hash(`e${w}`)));
const prior = (ctx) => VOCAB.map((w) => { const g = (n) => table.get(ctx.slice(-n).join(' ').toLowerCase())?.get(w) ?? 0; return 2.2 * Math.log1p(4 * g(2)) + 1.3 * Math.log1p(3 * g(1)) - 1.1 * ctx.slice(-12).filter((c) => c === w).length; });
const softmax = (x) => { const m = Math.max(...x), e = x.map((v) => Math.exp(v - m)), s = e.reduce((a, b) => a + b, 0); return e.map((v) => v / s); };
const top = (p, n = 5) => p.map((v, i) => [i, v]).sort((a, b) => b[1] - a[1]).slice(0, n).map(([i, v]) => [` ${VOCAB[i]}`, +v.toFixed(5)]);
const kl = (p, q) => Math.max(0, p.reduce((s, v, i) => s + (v > 0 ? v * Math.log(v / Math.max(q[i], 1e-12)) : 0), 0));

export class SimBackend {
  constructor() { this.live = false; this.on = {}; this.pace = { tok_per_sec: 2, ms_per_layer: 0, step_mode: 'stream' }; this.program = { schema: 'hook_program_v1', phase: 'inference', ops: [] }; this.patches = new Map(); this.captures = []; this.state = 'idle'; this.version = 0; this.credit = 0; this.run = 0; this.groups = new GroupStore(() => this.geo); }
  async start() {
    const read = async (name, schema) => { const r = await fetch(`data/${name}`), j = await r.json(); if (j.schema !== schema) throw new Error(`${name} is not ${schema}`); return j; };
    let capture; [this.demo, capture] = await Promise.all([read('demo_geometry_smollm2.json', 'weight_geometry_v1'), read('demo_capture_smollm2.json', 'interp_capture_v2')]);
    this.captures.push(capture);
    this.load('smollm2-360m');
  }
  emit(e, d) { this.on[e]?.(d); }
  status() { return { state: this.state, loaded_model: this.model?.id ?? null, device: 'simulation', vram_mib: 0, pace: this.pace, step_mode: this.pace.step_mode, active_hook_count: this.program.ops.filter((o) => o.enabled).length }; }
  load(id) {
    const m = MODELS.find((x) => x.id === id); if (!m) throw new Error(`Unknown model ${id}`);
    this.run++; this.state = 'idle'; this.model = m; this.last = null; this.patches.clear(); this.program = { ...this.program, ops: [] };
    this.geo = id === this.demo.model_id ? this.demo : syntheticGeometry(id);
    this.L = this.geo.n_layers; this.by = Array.from({ length: this.L }, () => []);
    const norms = this.geo.nodes.map((n) => n.norm).sort((a, b) => a - b), typical = norms[norms.length >> 1]; // real norms run from 9 to 284
    this.net = this.geo.nodes.map((n, i) => { const l = Math.max(0, Math.min(this.L - 1, n.layer ?? 0)); this.by[l].push(i); const t = vec(hash(`w${id}${n.id}`)); return { l, id: n.id, module: n.module, w: Math.min(2, n.norm / typical), u: t.map((v, k) => (k < 3 ? n.xyz[k] : v * 0.8)), r: vec(hash(`r${id}${n.id}`)), b: (hash(n.id) % 100) / 100 - 0.5 }; });
    this.emit('status', this.status());
  }
  embed(ctx) { const h = new Array(D).fill(0); ctx.slice(-8).reverse().forEach((w, i) => { const e = vec(hash(`e${w}`)); for (let k = 0; k < D; k++) h[k] += e[k] * 0.6 ** i; }); return h; }
  /** The edits on one layer, in program order. Each covers one kind of weight, as in hook_engine.py. */
  effects(l) {
    return this.program.ops.filter((o) => o.enabled && o.target.layer === l).map((o) => {
      const ids = new Set(o.target.node_ids), fx = { op: o.op, value: o.value, module: o.target.module, ids, patch: this.patches.get(o.patch_id) };
      if (o.op !== 'add_vec' || o.target.module === 'resid_channel') return fx;
      const sum = new Array(D).fill(0); for (const i of this.by[l]) if (ids.has(this.net[i].id)) for (let k = 0; k < D; k++) sum[k] += this.net[i].u[k];
      const m = Math.hypot(...sum) || 1; return { ...fx, push: sum.map((v) => (o.value * v) / m) }; // one push of length `value`, however many weights are selected
    });
  }
  layer(h, l, acts, fx) {
    const out = h.slice(), c = 2.4 / Math.sqrt(this.by[l].length * Math.sqrt(this.L));
    for (const i of this.by[l]) {
      const n = this.net[i]; let a = Math.tanh(1.3 * dot(n.r, h) + 0.4 * n.b);
      for (const o of fx) {
        if (o.module !== n.module || o.push) continue;
        if (o.op === 'isolate') { if (!o.ids.has(n.id)) a = 0; } // solo mutes only the same kind of weight in the same layer
        else if (o.ids.has(n.id)) a = o.op === 'scale' ? a * o.value : o.op === 'clamp' ? o.value : o.op === 'add_vec' ? a + o.value : o.patch?.get(n.id) ?? a;
      }
      acts[i] = a; for (let k = 0; k < D; k++) out[k] += c * a * n.w * n.u[k];
    }
    for (const o of fx) if (o.push) for (let k = 0; k < D; k++) out[k] += o.push[k];
    return out;
  }
  begin(ctxS, ctxB) {
    const p = { l: 0, s: this.embed(ctxS), b: this.embed(ctxB), ps: prior(ctxS), pb: prior(ctxB), as: [], ab: [], sx: [], bx: [], ripple: new Array(this.L).fill(0), kls: [], lens: [] };
    return p;
  }
  advance(p, idx, run_id = `sim-${this.run}`) {
    const l = p.l++; p.s = this.layer(p.s, l, p.as, this.effects(l)); p.b = this.layer(p.b, l, p.ab, []);
    const f = (l + 1) / this.L, z = 2 * l / (this.L - 1) - 1, at = (h) => h.slice(0, 3).map((v) => +Math.tanh(v / 3).toFixed(5));
    const read = (h, q) => softmax(q.map((v, i) => v * f + 0.55 * dot(emb[i], h)));
    p.qs = read(p.s, p.ps); p.qb = read(p.b, p.pb);
    const a = at(p.s), b = at(p.b); p.sx.push(a); p.bx.push(b); p.ripple[l] = +Math.hypot(...p.s.map((v, k) => v - p.b[k])).toFixed(5);
    const k = +kl(p.qs, p.qb).toFixed(6); p.kls.push(k); const ts = top(p.qs), tb = top(p.qb); p.lens.push({ layer: l, steered: ts, baseline: tb });
    this.emit('layer_frame', { run_id, token_idx: idx, layer: l, n_layers: this.L, resid_xyz: a, baseline_xyz: b, resid_layer_xyz: [a[0], a[1], z], baseline_layer_xyz: [b[0], b[1], z], node_energies: this.by[l].map((i) => [i, Math.abs(p.as[i]) * this.net[i].w]), ripple_by_layer: p.ripple.slice(), layer_kl: k, top_logits: ts, baseline_top_logits: tb, elapsed_ms: 0 });
  }
  set(state) { this.state = state; this.emit('status', this.status()); }
  async generate(prompt, max) {
    const run = ++this.run, words = prompt.trim().split(/\s+/).flatMap((w) => w.match(/^(.+?)([.,])$/)?.slice(1) ?? [w]);
    const cs = words.slice(), cb = words.slice(), rows = []; if (this.model.id === 'me5-small') max = 1;
    const t0 = performance.now(); let stamps = [t0], due = t0; this.credit = this.pace.step_mode === 'stream' ? Infinity : 0; this.set(this.credit ? 'running' : 'paused');
    const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
    for (let t = 0; t < max; t++) {
      const p = this.begin(cs, cb);
      while (p.l < this.L) {
        while (this.credit <= 0) { await sleep(10); if (run !== this.run) return; due = performance.now(); }
        const key = JSON.stringify(this.pace), wait = this.credit === Infinity ? Math.max(this.pace.ms_per_layer, this.pace.tok_per_sec ? 1000 / this.pace.tok_per_sec / this.L : 0) : 0;
        due = wait ? due + wait : performance.now();
        while (performance.now() < due && this.credit === Infinity) { await sleep(Math.min(20, due - performance.now())); if (run !== this.run) return; if (JSON.stringify(this.pace) !== key) { due = performance.now(); stamps = [due]; } }
        this.need = this.L - p.l; if (this.credit === 'token') this.credit = this.need;
        this.advance(p, t); if (this.credit !== Infinity) this.credit--;
      }
      if (!this.pace.tok_per_sec) await sleep(0);
      if (run !== this.run) return;
      const [ts, ps] = top(p.qs, 1)[0], [tb, pb] = top(p.qb, 1)[0]; cs.push(ts.trim()); cb.push(tb.trim()); this.last = { prompt, words, p, rows };
      const now = performance.now(); stamps.push(now); if (stamps.length > 5) stamps.shift();
      const row = { run_id: `sim-${run}`, token_idx: t, token_str: ts, baseline_token_str: tb, diverged: ts !== tb, top_probs: top(p.qs), baseline_top_probs: top(p.qb), total_kl: p.kls.at(-1), actual_tok_per_sec: +(1000 * (stamps.length - 1) / Math.max(1, now - stamps[0])).toFixed(2), target_tok_per_sec: this.pace.tok_per_sec, generated_text: cs.slice(words.length).join(' '), baseline_text: cb.slice(words.length).join(' ') };
      rows.push(row); this.emit('token_emitted', row);
    }
    this.set('idle'); const r = this.last.p.ripple;
    this.emit('run_done', { run_id: `sim-${run}`, tokens_generated: max, mean_kl: rows.reduce((s, x) => s + x.total_kl, 0) / rows.length, max_ripple_layer: r.indexOf(Math.max(...r)), elapsed_s: (performance.now() - t0) / 1000 });
  }
  recompute() { if (!this.last || this.state !== 'idle') return; const { words } = this.last, p = this.begin(words, words), run_id = `recompute_${++this.version}`; while (p.l < this.L) this.advance(p, 0, run_id); this.last.p = p;
    const [ts, tb] = [p.qs, p.qb].map((q) => top(q, 1)[0][0]); this.emit('token_emitted', { run_id, token_idx: 0, token_str: ts, baseline_token_str: tb, diverged: ts !== tb, top_probs: top(p.qs), baseline_top_probs: top(p.qb), total_kl: p.kls.at(-1), generated_text: ts, baseline_text: tb }); }
  save({ label, group_ids = [], group_names = [] }) {
    if (!this.last) throw new Error('Run a prompt first, then save it.');
    const { p, prompt, rows } = this.last, id = newId('sim'), // unique for good: saved notes outlive this list
       name = (i) => this.geo.nodes[i];
    const sum = (mod) => this.net.map((n, i) => ({ id: n.id, layer: n.l, module: name(i).module, baseline: p.ab[i], steered: p.as[i] })).filter((x) => x.module === mod).sort((a, b) => Math.abs(b.steered - b.baseline) - Math.abs(a.steered - a.baseline)).slice(0, 8);
    this.captures.unshift(structuredClone({ schema: 'interp_capture_v2', id, label, source: 'simulation', ts_utc: new Date().toISOString(), model_id: this.model.id, n_layers: this.L, prompt, hook_program: this.program, tokens: rows, tokens_generated: rows.length, generated_text: rows.at(-1)?.generated_text ?? '', baseline_text: rows.at(-1)?.baseline_text ?? '', mean_kl: rows.reduce((s, x) => s + x.total_kl, 0) / Math.max(1, rows.length), trajectories: { steered_xyz: p.sx, baseline_xyz: p.bx }, ripple_by_layer: p.ripple, kl_by_layer: p.kls, logit_lens: p.lens, head_summary: sum('attn_head'), swiglu_summary: sum('mlp_neuron'), scratchpad_summary: sum('resid_channel'), deep_probes: null, group_ids, group_names }));
    return id;
  }
  async request(method, path, body = {}) {
    if (path.startsWith('/api/groups')) return this.groups.request(method, path, body);
    if (path === '/api/health') return { ok: true, mode: 'simulation', ...this.status(), active_hooks: this.program };
    if (path === '/api/models') return { ok: true, models: MODELS };
    if (path === '/api/model/load') { this.load(body.model_id); return { ok: true, model_id: body.model_id }; }
    if (path === '/api/geometry') return { ok: true, ...this.geo };
    if (path === '/api/hooks') { this.program = structuredClone(body.hook_program); if (body.recompute_current) this.recompute(); this.emit('status', this.status()); return { ok: true }; }
    if (path === '/api/pace') { Object.assign(this.pace, body); this.emit('status', this.status()); return { ok: true, pace: this.pace }; }
    if (path === '/api/run') { if (!body.prompt?.trim()) throw new Error('Type a prompt first.'); this.generate(body.prompt, body.max_new_tokens ?? 24); return { ok: true, run_id: `sim-${this.run}` }; }
    if (path === '/api/control') {
      const a = body.action; if (a === 'stop') { this.run++; this.credit = 0; this.set('idle'); } else if (this.state !== 'idle') { this.credit = a === 'resume' ? Infinity : a === 'pause' ? 0 : a === 'step_layer' ? 1 : 'token'; if (a === 'step_token') this.credit = 'token'; this.set(a === 'resume' ? 'running' : 'paused'); }
      return { ok: true };
    }
    if (path === '/api/patch/snapshot') { if (!this.last) throw new Error('Run a prompt first, then take a snapshot.'); const id = `patch_${this.patches.size + 1}`, want = new Set(body.node_ids), m = new Map(); this.net.forEach((n, i) => { if (want.has(n.id)) m.set(n.id, this.last.p.as[i]); }); this.patches.set(id, m); return { ok: true, patch_id: id, label: body.label, dim: m.size, norm: Math.hypot(...m.values()) }; }
    if (path === '/api/capture/save') return { ok: true, capture_id: this.save(body) };
    if (path === '/api/captures') return { ok: true, captures: this.captures.map(({ id, label, ts_utc, model_id, prompt, hook_program, mean_kl, tokens_generated, group_ids = [], group_names = [] }) => ({ group_ids, group_names, id, label, ts_utc, model_id, prompt, hook_count: hook_program.ops.length, mean_kl, tokens_generated })) };
    const c = this.captures.find((x) => x.id === decodeURIComponent(path.split('/')[3] ?? '')); if (!c) throw new Error('That experiment is no longer available.');
    if (path.endsWith('/replay')) { this.program = structuredClone(c.hook_program); return { ok: true, hook_program: c.hook_program }; }
    return { ok: true, ...c };
  }
}
