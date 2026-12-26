import { connect } from './api_client.js';
import { syntheticGeometry, MODELS } from './sim_backend.js';
import { CloudView } from './cloud_view.js';
import { Insight } from './insight_tab.js';
import { Notebook } from './notebook.js';
import { STORE_KEY } from './groups.js';
import { esc, ripple } from './charts.js';
const $ = (id) => document.getElementById(id);
const view = new CloudView($('gl'), $('over')), S = { hooks: [], tokens: [], status: {}, patch: null, next: 1, clock: 0, waiting: 0, run: null, preview: null, capture: null };
let api, timer;
const toast = (m) => { $('toast').textContent = m; $('toast').hidden = false; clearTimeout(timer); timer = setTimeout(() => { $('toast').hidden = true; }, 6000); };
const call = async (method, path, body) => { try { return await api.request(method, path, body); } catch (e) { toast(e.message); return null; } };
const post = (path, body) => call('POST', path, body);
// ---------- hooks ----------
const NAMES = { clamp: 'POKE', add_vec: 'POKE', scale: 'GAIN', isolate: 'SOLO', patch: 'PATCH' };
const badge = (h) => (h.op === 'scale' ? (h.value === 0 ? '0× KO' : `${h.value.toFixed(1)}×`) : h.op === 'clamp' ? `POKE ${h.value}` : h.op === 'add_vec' ? `POKE ${h.value > 0 ? '+' : ''}${h.value}` : NAMES[h.op]);
function program() {
  const ops = [], node = new Map(view.nodes.map((n) => [n.id, n]));
  for (const h of S.hooks) { const by = new Map(); for (const id of h.ids) { const n = node.get(id); if (!n) continue; const k = `L${n.layer}.${n.module}`; if (!by.has(k)) by.set(k, []); by.get(k).push(n); }
    for (const [k, ns] of by) ops.push({ id: `${h.id}.${k}`, label: h.label, enabled: h.enabled, op: h.op, value: h.value, target: { layer: ns[0].layer, module: ns[0].module, indices: ns.map((n) => n.index), node_ids: ns.map((n) => n.id) }, patch_vector: null, ...(h.patch_id ? { patch_id: h.patch_id } : {}), ...(h.group_id ? { group_id: h.group_id } : {}) }); }
  return { schema: 'hook_program_v1', phase: 'inference', ops };
}
function showHooks() {
  view.hooked = new Map(S.hooks.filter((h) => h.enabled).flatMap((h) => h.ids.map((id) => [id, badge(h)]))); view.dirty = true;
  $('hooks').innerHTML = S.hooks.map((h) => `<span class="hook"><button data-toggle="${h.id}" aria-pressed="${h.enabled}">${esc(badge(h))} · ${esc(h.label)}</button><button data-del="${h.id}" aria-label="Remove hook">×</button></span>`).join('') + (S.hooks.length ? '<button id="reset-hooks">Reset All Hooks</button>' : '');
}
/** The edits now in force, as one string: two measurements are comparable only when this matches. */
const programKey = () => JSON.stringify(S.hooks.filter((h) => h.enabled).map((h) => [h.op, h.value, h.patch_id ?? '', [...h.ids].sort()]));
const running = () => S.run && !S.run.ended;
let sending = null, again = false;
async function sendHooks() {
  showHooks(); if (running() && programKey() !== S.run.key) S.run.mixed = true; notebook.preview(); if (sending) { again = true; return sending; }
  S.sent = programKey(); const counts = !!S.run && !running(); if (counts) S.waiting++; // the server re-measures the prompt once per change made while idle
  sending = post('/api/hooks', { hook_program: program(), recompute_current: true }); if (!await sending && counts) S.waiting--; sending = null; if (again) { again = false; return sendHooks(); } }
function restore(p) { const m = new Map(); for (const o of p?.ops ?? []) { const id = o.id.split('.')[0]; if (!m.has(id)) m.set(id, { id, op: o.op, value: o.value, label: o.label, enabled: o.enabled, patch_id: o.patch_id, group_id: o.group_id, at: S.clock++, ids: [] }); m.get(id).ids.push(...(o.target.node_ids ?? [])); } S.hooks = [...m.values()]; S.next = 1 + Math.max(0, ...S.hooks.map((h) => +h.id.replace(/\D/g, '') || 0)); showHooks(); }
const picked = () => [...view.selected].map((i) => view.nodes[i]);
const span = (ns) => { const l = ns.map((n) => n.layer), a = Math.min(...l), b = Math.max(...l); return a === b ? `L${a}` : `L${a}..L${b}`; };
function addHook(op, value, ids = picked().map((n) => n.id), extra = {}) { if (!ids.length) return; const key = [...ids].sort().join(), old = S.hooks.find((h) => h.op === op && [...h.ids].sort().join() === key); if (old) Object.assign(old, { value, enabled: true, at: S.clock++, group_id: notebook.match(ids)?.id }, extra); else { const set = new Set(ids), ns = view.nodes.filter((n) => set.has(n.id)); S.hooks.push({ id: `hook_${S.next++}`, op, value, ids, enabled: true, at: S.clock++, group_id: notebook.match(ids)?.id, label: ns.length === 1 ? ns[0].label : `${span(ns)}, ${ns.length} nodes`, ...extra }); } return sendHooks(); }
view.onSelect = () => { const ns = picked(), n = (m) => ns.filter((x) => x.module === m).length; $('badge').textContent = ns.length ? `${ns.length} nodes selected (${span(ns)} · ${n('attn_head')} heads · ${n('mlp_neuron')} neurons${n('resid_channel') ? ` · ${n('resid_channel')} channels` : ''})` : 'No weights selected'; document.querySelectorAll('[data-sel]').forEach((b) => { b.disabled = !ns.length; }); notebook.mark(); };
// ---------- saved groups ----------
const inGroup = (h, g) => h.group_id === g.id || (h.ids.length === g.node_ids.length && [...h.ids].sort().join() === g.node_ids.join());
/** What a note records. Text and KL are attached only if they were measured under exactly the edits now in force. */
function context(g) {
  const key = programKey(), on = S.hooks.filter((h) => h.enabled), h = on.filter((x) => inGroup(x, g)).sort((a, b) => b.at - a.at)[0], r = S.run, p = S.preview, toks = S.tokens.filter(Boolean); if (!r && !on.length) return null;
  const last = toks.at(-1), full = r && last && !r.mixed && r.key === key, now = !full && r && !running() && !S.waiting && p?.key === key ? p : null, rip = full ? r.ripple : now?.ripple, peak = rip ? Math.max(...rip) : 0;
  return { op: h?.op ?? null, value: h?.value ?? null, hooks_snapshot: program().ops.filter((o) => o.enabled), prompt: r?.prompt ?? null,
    baseline_text: full ? last.baseline_text : now?.base ?? null, steered_text: full ? last.generated_text : now?.steer ?? null,
    mean_kl: full ? +(toks.reduce((s, t) => s + t.total_kl, 0) / toks.length).toFixed(6) : now?.kl ?? null, max_ripple_layer: peak > 0 ? rip.indexOf(peak) : null, tok_per_sec: full ? last.actual_tok_per_sec : null,
    capture_id: S.capture && S.capture.run === r && S.capture.key === key ? S.capture.id : null, token_count: full ? toks.length : now ? 1 : 0, source: api.live ? 'live' : 'simulation' };
}
/** Select a group's exact weights, widening the layer and kind filters if they would hide some. */
function selectGroup(g, replace = view.modifier === 'replace') {
  const at = new Map(view.nodes.map((n, i) => [n.id, i])), ids = g.node_ids.map((id) => at.get(id)).filter((i) => i !== undefined), lost = g.node_ids.length - ids.length; notebook.chosen = g.id;
  if (replace) view.selected = new Set(ids); else for (const i of ids) view.selected[view.modifier === 'sub' ? 'delete' : 'add'](i);
  if (ids.some((i) => !view.visible(i))) { press('kind', 'all'); $('lo').value = 0; $('hi').value = $('hi').max; range(); }
  view.dirty = true; view.onSelect(); if (lost) toast(`${lost} of ${g.node_ids.length} weights in ${g.name} are not in this layout, so the selection is incomplete.`); return !lost;
}
const notebook = new Notebook($, {
  call, view, context, model: () => S.status.loaded_model ?? view.geo?.model_id, picked: () => picked().map((n) => n.id), select: selectGroup, canApply: (c) => c.op !== 'patch' || c.hooks_snapshot?.some((o) => o.patch_id && o.patch_id === S.patch?.patch_id),
  async reapply(g, c) {
    if (!selectGroup(g, true)) return; for (const h of S.hooks) if (inGroup(h, g) && h.op !== c.op) h.enabled = false; // the same weights get this one edit only
    await addHook(c.op, c.value, g.node_ids, c.op === 'patch' ? { patch_id: S.patch.patch_id } : {}); const more = S.hooks.filter((h) => h.enabled).length - 1; if (more) toast(`Applied to ${g.name}. ${more} other ${more === 1 ? 'edit is' : 'edits are'} still on.`);
  },
  openCapture: async (id) => { tab('insight'); await insight.open(id); },
  saved: (g) => { const hs = S.hooks.filter((h) => !h.group_id && inGroup(h, g)); for (const h of hs) h.group_id = g.id; if (hs.length) sendHooks(); },
  removed: (id) => { const hs = S.hooks.filter((h) => h.group_id === id); for (const h of hs) h.group_id = notebook.match(h.ids)?.id; if (hs.length) sendHooks(); },
  changed: () => insight.atlas(),
});
/** Saved groups that share at least one weight with an edit that is on. */
const touched = () => { const on = S.hooks.filter((h) => h.enabled), ids = new Set(on.flatMap((h) => h.ids)); return notebook.groups.filter((g) => on.some((h) => h.group_id === g.id) || g.node_ids.some((id) => ids.has(id))); };
window.addEventListener('storage', (e) => { if (e.key === STORE_KEY) notebook.refresh(); });
// ---------- readout ----------
function readout(kl, st, bt) {
  $('kl').textContent = `KL ${(kl ?? 0).toFixed(3)}`; const b = new Map(bt ?? []), s = new Map(st ?? []);
  $('bars').innerHTML = [...s.keys()].slice(0, 5).map((t) => { const x = s.get(t), y = b.get(t); return `<div class="bar"><span>${esc(t.trim() || '(space)')}</span><div><i style="width:${(y ?? 0) * 100}%;background:var(--base)"></i><i style="width:${x * 100}%;background:var(--steer)"></i></div><span>${y === undefined ? '<5th' : `${(y * 100).toFixed(1)}%`} → ${(x * 100).toFixed(1)}%</span></div>`; }).join('');
}
const streams = () => { for (const [id, k] of [['base-stream', 'baseline_token_str'], ['live-stream', 'token_str']]) $(id).innerHTML = S.tokens.map((t) => `<span class="tok ${t.diverged && k === 'token_str' ? 'div' : ''}">${esc(t[k])}</span>`).join(''); };
const where = (s) => (/^cuda/.test(s.device ?? '') ? 'LIVE GPU' : s.device === 'cpu' ? 'LIVE CPU' : 'LIVE');
const measured = (e) => String(e.run_id).startsWith('recompute_'); // one pass over the prompt after an edit, not a run
const handlers = {
  status(s) { S.status = s; if (S.run && s.state !== 'idle') S.run.seen = true; else if (S.run?.seen) S.run.ended = true; if (api?.live) $('link').textContent = where(s); if (s.error) toast(s.error); $('pause').textContent = s.state === 'paused' ? 'Resume' : 'Pause'; $('vram').textContent = api?.live === false || s.device === 'simulation' || s.device === 'cpu' ? 'No GPU in use' : `${Math.round(s.vram_mib ?? 0)} MiB VRAM`; },
  layer_frame(f) { S.frame = f; if (f.layer === f.n_layers - 1) { if (measured(f)) S.ripple = f.ripple_by_layer; else if (S.run) S.run.ripple = f.ripple_by_layer; } view.frame(f); readout(f.layer_kl, f.top_logits, f.baseline_top_logits); ripple($('ripple'), f.ripple_by_layer ?? [], f.n_layers); $('where').textContent = `Token ${f.token_idx + 1}, layer ${f.layer} of ${f.n_layers - 1}. KL ${f.layer_kl.toFixed(3)}${api.live ? '' : '. Simulated toy network, not real model output'}`; },
  token_emitted(t) {
    if (measured(t)) { S.waiting = Math.max(0, S.waiting - 1); S.preview = { key: S.sent, kl: t.total_kl, ripple: S.ripple, base: t.baseline_token_str, steer: t.token_str }; readout(t.total_kl, t.top_probs, t.baseline_top_probs); notebook.preview(); return; }
    S.tokens[t.token_idx] = t; notebook.preview(); streams(); $('rate').textContent = `${(t.actual_tok_per_sec ?? 0).toFixed(1)} of ${t.target_tok_per_sec ?? 'MAX'} tok/s`; readout(t.total_kl, t.top_probs, t.baseline_top_probs); },
  run_done(d) { S.done = d; if (S.run) S.run.ended = true; notebook.preview(); }, link(ok) { $('link').textContent = ok ? where(S.status) : 'Reconnecting'; $('link').classList.toggle('live', ok); },
};
// ---------- model, run, pace ----------
async function geometry() { let g = api.live && !S.status.loaded_model ? null : await call('GET', '/api/geometry'); if (!g?.nodes) g = syntheticGeometry($('model').value); view.setGeometry(g); for (const i of ['lo', 'hi']) $(i).max = g.n_layers - 1; $('lo').value = 0; $('hi').value = g.n_layers - 1; range(); $('k-delta').hidden = !g.nodes.some((n) => n.module === 'delta_mode'); $('where').textContent = `${g.nodes.length} weight objects${g.basis?.method === 'synthetic_fixture' ? ', simulated layout' : api.live ? '' : ', real SmolLM2-360M weight layout. Runs here are simulated'}`; }
async function load(id) { $('load').disabled = true; $('load').textContent = 'Loading'; const r = await post('/api/model/load', { model_id: id, device: 'auto' }); $('load').disabled = false; $('load').textContent = 'Load'; if (!r) return false; $('model').value = id; S.status.loaded_model = id; S.hooks = []; S.tokens = []; S.patch = S.run = S.preview = S.capture = null; S.waiting = 0; if (notebook.id) notebook.close(); $('inject').disabled = true; showHooks(); streams(); readout(0, [], []); ripple($('ripple'), [], 1); await geometry(); await notebook.refresh(); return true; }
const pace = { tok_per_sec: 2, ms_per_layer: 0 };
const setPace = (p) => { Object.assign(pace, p); document.querySelectorAll('#chips button').forEach((b) => b.setAttribute('aria-pressed', (b.dataset.v === 'MAX' ? null : +b.dataset.v) === pace.tok_per_sec)); $('speed').value = pace.tok_per_sec ? Math.log10(pace.tok_per_sec) : 1.4; $('slow-out').textContent = `${pace.ms_per_layer} ms`; $('rate').textContent = `target ${pace.tok_per_sec ?? 'MAX'} tok/s`; return post('/api/pace', { tok_per_sec: pace.tok_per_sec, ms_per_layer: pace.ms_per_layer, ...(p.step_mode ? { step_mode: p.step_mode } : {}) }); }; // a speed change alone must not resume a stepped run
async function run(step) { if (step && S.status.state !== 'idle') return post('/api/control', { action: step }); S.tokens = []; streams(); await setPace({ step_mode: step ?? 'stream' }); if (sending) await sending; S.run = { prompt: $('prompt').value, key: programKey(), mixed: false, seen: false, ended: false }; S.preview = null; S.waiting = 0;
  const r = await post('/api/run', { prompt: $('prompt').value, max_new_tokens: 24, run_baseline_diff: true, temperature: 0 }); if (!r) S.run = null; if (r && step) await post('/api/control', { action: step }); }
const range = () => { let a = +$('lo').value, b = +$('hi').value; if (a > b) [a, b] = [b, a]; view.range = [a, b]; $('range-out').textContent = `L${a}..L${b}`; view.dirty = true; };
// ---------- tabs ----------
const insight = new Insight($, { call, notebook, revisit: async (g) => { tab('interface'); if (S.status.loaded_model !== g.model_id && !(await load(g.model_id))) return; selectGroup(g, true); }, reload: async (c) => { tab('interface'); if (S.status.loaded_model !== c.model_id && !(await load(c.model_id))) return; const r = await post(`/api/captures/${c.id ?? c.capture_id}/replay`); $('prompt').value = c.prompt; restore(r?.hook_program ?? c.hook_program); await sendHooks(); } });
function tab(t) { const a = t === 'interface'; $('interface').classList.toggle('off', !a); $('insight').classList.toggle('off', a); $('tab-interface').setAttribute('aria-selected', a); $('tab-insight').setAttribute('aria-selected', !a); if (a) { insight.pause(); view.play(); } else { view.pause(); insight.resume(); } }
// ---------- wiring ----------
$('chips').innerHTML = ['0.2', '0.5', '1', '2', '5', '10', 'MAX'].map((v) => `<button data-v="${v}">${v}</button>`).join('');
$('chips').onclick = (e) => { const v = e.target.dataset.v; if (v) setPace({ tok_per_sec: v === 'MAX' ? null : +v }); };
$('speed').oninput = (e) => setPace({ tok_per_sec: +e.target.value > 1.35 ? null : +(10 ** e.target.value).toPrecision(2) });
$('slow').oninput = (e) => setPace({ ms_per_layer: +e.target.value });
const groups = { layout: (v) => view.setLayered(v === 'flow'), kind: (v) => { view.kind = v; }, mode: (v) => { view.mode = v; $('brush-box').hidden = v !== 'brush'; }, modifier: (v) => { view.modifier = v; } };
const press = (g, v) => { groups[g](v); view.dirty = true; document.querySelectorAll(`[data-group=${g}] button`).forEach((b) => b.setAttribute('aria-pressed', b.dataset.v === v)); };
document.querySelectorAll('[data-group]').forEach((g) => { g.onclick = (e) => { if (e.target.dataset.v) press(g.dataset.group, e.target.dataset.v); }; });
$('lo').oninput = $('hi').oninput = range; $('brush').oninput = (e) => { view.brush = +e.target.value; };
$('clear').onclick = () => { view.selected.clear(); view.dirty = true; view.onSelect(); }; $('camera').onclick = () => view.reset();
$('collapse').onclick = () => { const w = $('interface').classList.toggle('wide'); $('collapse').textContent = w ? 'Show controls' : 'Hide controls'; $('collapse').setAttribute('aria-expanded', !w); };
$('load').onclick = () => load($('model').value); $('run').onclick = () => run(); $('step-token').onclick = () => run('step_token'); $('step-layer').onclick = () => run('step_layer');
$('stop').onclick = () => post('/api/control', { action: 'stop' });
$('pause').onclick = async () => { const p = S.status.state === 'paused'; if (p) await setPace({ step_mode: 'stream' }); post('/api/control', { action: p ? 'resume' : 'pause' }); };
const pokeV = () => +$('poke').value, gainV = () => +$('gain').value;
const liveEdit = (op, v) => { const key = picked().map((n) => n.id).sort().join(), h = S.hooks.find((x) => x.op === op && [...x.ids].sort().join() === key); if (key && h) { h.value = v; h.at = S.clock++; sendHooks(); } };
$('poke').oninput = () => { $('poke-out').textContent = `${pokeV() > 0 ? '+' : ''}${pokeV().toFixed(1)}`; liveEdit($('poke-op').value, pokeV()); };
$('gain').oninput = () => { $('gain-out').textContent = `${gainV().toFixed(1)}×`; liveEdit('scale', gainV()); };
$('apply-poke').onclick = () => addHook($('poke-op').value, pokeV()); $('apply-gain').onclick = () => addHook('scale', gainV()); $('knock').onclick = () => addHook('scale', 0); $('solo').onclick = () => addHook('isolate', 1);
$('snap').onclick = async () => { const ids = picked().map((n) => n.id), r = await post('/api/patch/snapshot', { node_ids: ids, label: 'A' }); if (r) { S.patch = { ...r, ids }; $('inject').disabled = false; toast(`Saved ${ids.length} activations as A. Change the prompt, then inject.`); } };
$('inject').onclick = () => addHook('patch', 1, S.patch.ids, { patch_id: S.patch.patch_id });
$('hooks').onclick = (e) => { const d = e.target.dataset; if (d.toggle) { const h = S.hooks.find((x) => x.id === d.toggle); h.enabled = !h.enabled; h.at = S.clock++; } else if (d.del) S.hooks = S.hooks.filter((x) => x.id !== d.del); else if (e.target.id === 'reset-hooks') S.hooks = []; else return; sendHooks(); };
$('save').onclick = async () => {
  const gs = touched(), key = programKey(), old = S.run && (S.run.mixed || S.run.key !== key) ? '. Text is from before the last edit' : '', r = await post('/api/capture/save', { label: `${$('prompt').value.slice(0, 40)} (${S.hooks.length} edits)${old}`, run_deep_probes: true, group_ids: gs.map((g) => g.id), group_names: gs.map((g) => g.name) }); if (!r) return;
  const id = r.capture_id ?? r.id ?? r.capture?.id; S.capture = { id, key, run: S.run }; if (notebook.id) notebook.preview(); tab('insight'); await insight.open(id);
};
$('tab-interface').onclick = () => tab('interface'); $('tab-insight').onclick = () => tab('insight'); $('link').onclick = () => { if (!api?.live) location.reload(); };
async function start() {
  for (const [g, v] of [['layout', 'cloud'], ['kind', 'all'], ['mode', 'orbit'], ['modifier', 'replace']]) press(g, v);
  api = await connect(handlers); $('link').textContent = api.live ? where(S.status) : 'SIM / OFFLINE'; $('link').classList.toggle('live', api.live);
  const m = (await call('GET', '/api/models'))?.models ?? MODELS; $('model').innerHTML = m.map((x) => `<option value="${esc(x.id ?? x.model_id)}">${esc(x.name ?? x.label ?? x.id ?? x.model_id)}</option>`).join('');
  const h = await call('GET', '/api/health'); if (h) { handlers.status(h); if (h.loaded_model) $('model').value = h.loaded_model; if (h.active_hooks?.ops) restore(h.active_hooks); }
  await geometry(); await notebook.refresh(); setPace({ step_mode: 'stream' }); showHooks(); ripple($('ripple'), [], 1); view.play(); insight.refresh(); window.suite = { view, S, insight, notebook, tab, get api() { return api; } }; document.documentElement.dataset.ready = 'true';
}
start().catch((e) => { toast(e.message); console.error(e); });
