// Loads the measurement bundle and derives the few quantities the views need.
// Every derivation is spelled out here. Nothing is simulated.

export const MODELS = [
  { id: 'smollm2-360m', name: 'SmolLM2-360M', type: 'Causal decoder' },
  { id: 'qwen2.5-0.5b', name: 'Qwen2.5-0.5B', type: 'Causal decoder' },
  { id: 'qwen3-0.6b-bd3lm', name: 'Qwen3-0.6B-diffusion', type: 'Diffusion, reads both ways' },
  { id: 'me5-small', name: 'me5-small', type: 'Encoder, reads both ways' },
  { id: 'qwen2.5-1.5b', name: 'Qwen2.5-1.5B Base', type: 'Causal decoder' },
  { id: 'qwen2.5-1.5b-instruct', name: 'Qwen2.5-1.5B Instruct', type: 'Causal decoder' },
];
export const FLOW_MODEL = 'smollm2-360m';
export const modelName = (id) => MODELS.find((m) => m.id === id).name;
export const isBig = (id) => id.startsWith('qwen2.5-1.5b');

function bytes(b64) {
  const s = atob(b64);
  const out = new Uint8Array(s.length);
  for (let i = 0; i < s.length; i++) out[i] = s.charCodeAt(i);
  return out;
}

/** Captured int8 field: value = byte * scale, row-major. */
function field(f) {
  if (!f) return null;
  const raw = new Int8Array(bytes(f.b64).buffer);
  const out = new Float32Array(raw.length);
  for (let i = 0; i < raw.length; i++) out[i] = raw[i] * f.scale;
  return out;
}

export const median = (xs) => {
  const a = xs.filter((x) => x !== null && Number.isFinite(x)).sort((p, q) => p - q);
  const m = a.length >> 1;
  return a.length ? (a.length % 2 ? a[m] : (a[m - 1] + a[m]) / 2) : null;
};

/**
 * Size and turning of each token's running state, from the write ledger.
 * The state after k writes is their sum, so |h_k|^2 = sum of |w_i||w_j|cos_ij. The ledger stores
 * those cosines and the write sizes, so the state itself never has to be stored.
 */
function statePaths(flow) {
  const { T, L } = flow;
  const n = 2 * L + 1;
  const cos = field(flow.ledger_cos);
  const logNorm = field(flow.write_energy);
  const norm = new Float32Array(T * (L + 1));
  const turn = new Float32Array(T * (L + 1));
  const write = new Float32Array(T * n);
  for (let t = 0; t < T; t++) {
    const w = Float64Array.from({ length: n }, (_, i) => Math.expm1(logNorm[i * T + t]));
    write.set(w, t * n);
    const g = (i, j) => (i === j ? w[i] * w[i] : cos[(t * n + i) * n + j] * w[i] * w[j]);
    let energy = g(0, 0);
    norm[t * (L + 1)] = Math.sqrt(energy);
    for (let l = 0; l < L; l++) {
      const before = energy;
      let overlap = before; // dot product of the state before and after this block
      for (const i of [2 * l + 1, 2 * l + 2]) {
        let cross = 0;
        for (let j = 0; j < i; j++) cross += g(i, j);
        for (let j = 0; j <= 2 * l; j++) overlap += g(i, j);
        energy += g(i, i) + 2 * cross;
      }
      energy = Math.max(energy, 1e-9);
      norm[t * (L + 1) + l + 1] = Math.sqrt(energy);
      turn[t * (L + 1) + l + 1] = Math.acos(Math.min(1, Math.max(-1, overlap / Math.sqrt(before * energy))));
    }
  }
  return { norm, turn, write, cos, n };
}

/** Mean two-word curvature over every pair that contains token k. Pairs with the first word are left out. */
function curvature(raw, T) {
  if (!raw) return null;
  const out = new Float32Array(T);
  for (let k = 0; k < T; k++) {
    let sum = 0, count = 0;
    for (let o = 1; o < T; o++) {
      if (o === k) continue;
      sum += raw[Math.max(o, k) * T + Math.min(o, k)]; // read out at the later word
      count++;
    }
    out[k] = sum / count;
  }
  return out;
}

export async function loadBundle() {
  const res = await fetch('data/panel_bundle.json');
  if (!res.ok) throw new Error(`The data file did not load (HTTP ${res.status}).`);
  const B = await res.json();
  const F = B.flow;
  const T = F.T;
  const layers = F.layers;
  const flux = layers.flux.map(field);
  const fluxNull = layers.flux_random_null.map(field);
  const flow = {
    T, L: F.L, tokens: F.tokens, prompt: F.prompt,
    order: layers.bracket.map(field),
    vsRandom: layers.mlp_vs_random.map(field),
    vsSwapped: layers.mlp_vs_swapped.map(field),
    curv: layers.plaquette_curvature.map((f) => curvature(field(f), T)),
    curvNull: layers.plaquette_random_null.map((f) => curvature(field(f), T)),
    flux, fluxNull,
    ribbons: field(F.ribbons_xyz),
    ribbonStep: F.ribbons_xyz.scale,
    ribbonShare: F.ribbons_top3_variance_explained,
    survival: F.ledger_survival_own,
    survivalNull: F.ledger_survival_swapped,
    ...statePaths(F),
  };
  const cloud = {
    ...B.cloud,
    neurons: new Int8Array(bytes(B.cloud.neuron_b64).buffer),
    heads: new Float32Array(bytes(B.cloud.heads_f32).buffer),
  };
  const wire = B.wire.map((w) => w.int8 / w.tokens);
  return { ...B, flow, cloud, wire };
}

/** What the 3D chamber can show: one sentence for every word, or a replay followed at its last word. */
export function scenes(D) {
  const words = (r) => r.tokens.map((i) => r.text[i]);
  const R = D.replay;
  return {
    sentence: { name: '16-word sentence', tokens: D.flow.tokens, paths: true, replay: null },
    france: { name: 'France', tokens: words(R.france), paths: true, replay: R.france },
    algebra: { name: 'Algebra', tokens: words(R.algebra), paths: false, replay: R.algebra },
    horse: { name: 'Horse', tokens: words(R.horse), paths: false, replay: R.horse },
  };
}

/** Per-layer measurements that exist for a model, each with its matched control when one was run. */
export function layerSeries(D, model, suite) {
  const m = D.models[model];
  if (isBig(model)) {
    const s = m.suites[suite].layers;
    return {
      order: { real: s.bracket },
      parallel: { real: s.parallel_error },
      sensitivity: { real: s.mlp_vs_random_multi, ref: 1 },
      swapped: { real: s.mlp_vs_cross_prompt_donor, ref: 1 },
      curvature: { real: s.plaq_content_tot, control: s.plaq_random_tot },
      spread: { real: s.content_lateral, control: s.random_lateral },
      qk: { real: s.content_qk_share }, cos: { real: s.content_vqk_cos },
      attnSurvival: { real: s.attn_survival },
    };
  }
  const pad = (xs) => [...xs, null]; // curvature is measured on layer pairs, so the last layer has none
  return {
    order: { real: m.order.bracket },
    parallel: { real: m.order.parallel_error },
    sensitivity: { real: m.order.mlp_vs_random_multi, ref: 1 },
    swapped: { real: m.order.mlp_vs_swapped, ref: 1 },
    curvature: { real: pad(m.plaq.content_tot_mean), control: pad(m.plaq.random_tot_mean) },
    spread: { real: m.cone.content_lateral, control: m.cone.random_lateral },
    qk: { real: m.cone.content_qk_share }, cos: { real: m.cone.content_vqk_cos },
  };
}

/** Median raw survival of the encoder's attention writes: mean over the natural prompts, then median over layers. */
export function encoderRawSurvival(D) {
  const r = D.models['me5-small'].raw_ledger;
  const pick = (rows) => {
    const keep = rows.filter((_, i) => r.condition[i] === 'natural');
    const attn = [];
    for (let i = 1; i < keep[0].length; i += 2) attn.push(keep.reduce((s, x) => s + x[i], 0) / keep.length);
    return median(attn);
  };
  return { own: pick(r.survival), swapped: pick(r.survival_swapped) };
}

/** Shift from Base to Instruct in the all-layer median of each live measurement. */
export function tuningShift(D, suite) {
  const { base_summary: b, inst_summary: i } = D.tuning.live[suite];
  const rel = (k) => i[k] / b[k] - 1;
  return {
    spread: rel('median_content_lateral'), curvature: rel('median_plaq_content_tot'),
    attn: i.median_attn_survival - b.median_attn_survival, mlp: i.median_mlp_survival - b.median_mlp_survival,
  };
}

/** Wins of the chosen parallel sets over their depth-matched control sets, across both models and sizes. */
export function parallelWins(D, protection = 'bos_unprotected') {
  let wins = 0, total = 0;
  for (const m of Object.values(D.parallel)) {
    for (const arm of Object.values(m.arms)) {
      const c = arm[protection].depth_matched_safe_vs_low_xkl;
      wins += c.ref_beats_kl_count;
      total += c.n_sets;
    }
  }
  return { wins, total };
}

/** Wins of the low-backward cut over depth-matched cuts at size k, across the four noise levels. */
export function cutWins(D, k) {
  let wins = 0, total = 0;
  for (const p of Object.values(D.diffusion.cut)) {
    wins += p[k].depth_matched_backward.low_beats_all_kl_count;
    total += p[k].depth_matched_backward.n_sets;
  }
  return { wins, total };
}
