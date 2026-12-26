// Saved weight groups (weight_group_v1): shared rules, plus a localStorage store that answers the same
// /api/groups routes as the server. weight_groups.py is the server's version of the same rules.
export const COLORS = ['#f59e0b', '#22d3ee', '#a78bfa', '#34d399', '#fb7185', '#60a5fa'];
export const TAGS = ['gain-sweep', 'knockout', 'poke', 'solo', 'factual', 'style', 'anomaly'];
export const STORE_KEY = 'interp_suite.weight_groups.v1';
const MODULE = { head: 'attn_head', mlp: 'mlp_neuron', resid: 'resid_channel', channel: 'resid_channel', delta: 'delta_mode' };
const WORD = { attn_head: 'heads', mlp_neuron: 'neurons', resid_channel: 'channels', delta_mode: 'ΔW modes' };

// ---------- shared wording ----------
export const color = (g) => (/^#[0-9a-f]{6}$/i.test(g?.color) ? g.color : COLORS[0]);
export const layerSpan = (layers) => { const a = Math.min(...layers), b = Math.max(...layers); return a === b ? `L${a}` : `L${a}-L${b}`; };
export const modules = (g) => Object.entries(g.summary.counts_by_module).map(([m, n]) => `${n} ${n === 1 ? WORD[m].replace(/s$/, '') : WORD[m]}`).join(', ');
const num = (v) => (Number.isInteger(+v) ? (+v).toFixed(1) : String(+(+v).toFixed(3))), signed = (v) => (v > 0 ? '+' : '') + num(v);
export const opLabel = (op, v) => (op === 'scale' ? `scale ${num(v)}×` : op === 'clamp' ? `clamp ${signed(v)}` : op === 'add_vec' ? `add ${signed(v)}` : op === 'isolate' ? 'solo' : op === 'patch' ? 'patch A → B' : 'no edit');
/** Edits, other than the note's own, that were on when the note was taken. */
export const otherEdits = (c) => Math.max(0, new Set((c?.hooks_snapshot ?? []).filter((o) => o.enabled !== false).map((o) => String(o.id).split('.')[0])).size - (c?.op ? 1 : 0));

// ---------- identity ----------
/** SHA-256 in plain JS: crypto.subtle is missing when the page is opened over http from another machine. */
export function sha256(text) {
  const K = [], H = [], rot = (x, n) => (x >>> n) | (x << (32 - n)), frac = (x) => ((x - Math.floor(x)) * 4294967296) | 0;
  for (let n = 2; K.length < 64; n++) { let prime = true; for (let d = 2; d * d <= n; d++) if (n % d === 0) prime = false; if (prime) { if (H.length < 8) H.push(frac(Math.sqrt(n))); K.push(frac(Math.cbrt(n))); } }
  const raw = new TextEncoder().encode(text), m = new Uint8Array(((raw.length + 72) >> 6) << 6), dv = new DataView(m.buffer), w = new Int32Array(64);
  m.set(raw); m[raw.length] = 128; dv.setUint32(m.length - 8, Math.floor(raw.length / 536870912)); dv.setUint32(m.length - 4, raw.length << 3);
  for (let at = 0; at < m.length; at += 64) {
    for (let i = 0; i < 64; i++) w[i] = i < 16 ? dv.getInt32(at + i * 4) : (w[i - 16] + (rot(w[i - 15], 7) ^ rot(w[i - 15], 18) ^ (w[i - 15] >>> 3)) + w[i - 7] + (rot(w[i - 2], 17) ^ rot(w[i - 2], 19) ^ (w[i - 2] >>> 10))) | 0;
    let [a, b, c, d, e, f, g, h] = H;
    for (let i = 0; i < 64; i++) { const t = (h + (rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i]) | 0, u = ((rot(a, 2) ^ rot(a, 13) ^ rot(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0; [a, b, c, d, e, f, g, h] = [(t + u) | 0, a, b, c, (d + t) | 0, e, f, g]; }
    [a, b, c, d, e, f, g, h].forEach((v, i) => { H[i] = (H[i] + v) | 0; });
  }
  return H.map((v) => (v >>> 0).toString(16).padStart(8, '0')).join('');
}
export const canonical = (ids) => [...new Set(ids.map((x) => String(x).trim()).filter(Boolean))].sort();
/** Everything derived from the node list, so it can never disagree with it. */
export function identity(model_id, node_ids, geometry) {
  const ids = canonical(node_ids), by = new Map(), counts = {};
  if (!ids.length) throw new Error('Select at least one weight first.');
  for (const id of ids) { const m = /^L(\d+):(head|mlp|resid|channel|delta):(\d+)$/.exec(id); if (!m) throw new Error(`Unknown weight ${id}`); const k = `${m[1]} ${MODULE[m[2]]}`; if (!by.has(k)) by.set(k, { layer: +m[1], module: MODULE[m[2]], indices: new Set() }); by.get(k).indices.add(+m[3]); }
  const targets = [...by.values()].sort((a, b) => a.layer - b.layer || (a.module < b.module ? -1 : 1)).map((t) => ({ ...t, indices: [...t.indices].sort((a, b) => a - b) }));
  for (const t of targets) counts[t.module] = (counts[t.module] ?? 0) + t.indices.length;
  const want = new Set(ids), nodes = geometry?.model_id === model_id ? geometry.nodes.filter((n) => want.has(n.id)) : [];
  const mean = (k) => [0, 1, 2].map((i) => (nodes.length ? +(nodes.reduce((s, n) => s + n[k][i], 0) / nodes.length).toFixed(5) : 0));
  return { node_ids: ids, targets, fingerprint_sha256: sha256(`${model_id}|${ids.join(',')}`), summary: { node_count: ids.length, layers: [...new Set(targets.map((t) => t.layer))], counts_by_module: counts, centroid_xyz: mean('xyz'), centroid_layer_xyz: mean('layer_xyz') } };
}

// ---------- offline store ----------
const now = () => `${new Date().toISOString().slice(0, 19)}Z`;
export const newId = (kind) => { const t = new Date().toISOString().replace(/[-:]/g, ''), r = crypto.getRandomValues(new Uint8Array(3)); return `${kind}_${t.slice(0, 8)}_${t.slice(9, 15)}_${[...r].map((x) => x.toString(16).padStart(2, '0')).join('')}`; };
export class GroupStore {
  constructor(geometry = () => null) { this.geometry = geometry; }
  read() {
    const raw = localStorage.getItem(STORE_KEY); if (!raw) return [];
    try { const a = JSON.parse(raw); if (Array.isArray(a)) return a; } catch { /* unreadable: set it aside below */ }
    localStorage.setItem(`${STORE_KEY}.unreadable`, raw); localStorage.removeItem(STORE_KEY); return [];
  }
  write(all) { try { localStorage.setItem(STORE_KEY, JSON.stringify(all)); } catch { throw new Error('Not saved: this browser’s storage is full. Export the atlas, then delete old groups.'); } }
  list(model) { return this.read().filter((g) => !model || g.model_id === model).sort((a, b) => (a.updated_utc < b.updated_utc ? 1 : a.updated_utc > b.updated_utc ? -1 : 0)); }
  /** Load, change one group, save. */
  edit(id, change) { const all = this.read(), g = all.find((x) => x.id === id); if (!g) throw new Error('That group no longer exists.'); const out = change(g, all); g.updated_utc = now(); this.write(all); return out; }
  note(g, id) { const n = g.notes.find((x) => x.id === id); if (!n) throw new Error('That note no longer exists.'); return n; }
  request(method, path, body = {}) {
    const url = new URL(path, 'http://local'), [id, sub, note] = url.pathname.split('/').slice(3).map(decodeURIComponent), q = url.searchParams, model = q.get('model_id'), route = `${method} ${sub ?? ''}${note ? '/id' : ''}`;
    if (id === 'export' && method === 'GET') { const groups = this.list(model); return q.get('format') === 'md' ? markdown(groups, model) : { ok: true, schema: 'weight_cloud_atlas_v1', exported_utc: now(), model_id: model, group_count: groups.length, groups }; }
    if (!id) {
      if (method === 'GET') return { ok: true, groups: this.list(model) };
      const t = now(), group = { schema: 'weight_group_v1', id: newId('grp'), model_id: String(body.model_id), name: String(body.name), description: String(body.description ?? ''), color: body.color ?? COLORS[0], pinned_overlay: body.pinned_overlay ?? true, created_utc: t, updated_utc: t, ...identity(body.model_id, body.node_ids ?? [], this.geometry()), notes: [] };
      this.write([...this.read(), group]); return { ok: true, group };
    }
    switch (route) {
      case 'GET ': { const group = this.read().find((g) => g.id === id); if (!group) throw new Error('That group no longer exists.'); return { ok: true, group }; }
      case 'PATCH ': return { ok: true, group: this.edit(id, (g) => { for (const k of ['name', 'description', 'color', 'pinned_overlay']) if (k in body) g[k] = body[k]; if ('node_ids' in body) Object.assign(g, identity(g.model_id, body.node_ids, this.geometry())); return g; }) };
      case 'DELETE ': this.edit(id, (g, all) => all.splice(all.indexOf(g), 1)); return { ok: true, deleted: id };
      case 'POST notes': return { ok: true, ...this.edit(id, (group) => { const n = { id: newId('note'), ts_utc: now(), text: String(body.text ?? ''), tags: (body.tags ?? []).map(String), context: body.context ?? {} }; group.notes.push(n); return { note: n, group }; }) };
      case 'PATCH notes/id': return { ok: true, note: this.edit(id, (g) => { const n = this.note(g, note); if (body.text != null) n.text = String(body.text); if (Array.isArray(body.tags)) n.tags = body.tags.map(String); return n; }) };
      case 'DELETE notes/id': this.edit(id, (g) => { g.notes.splice(g.notes.indexOf(this.note(g, note)), 1); }); return { ok: true, deleted_note: note };
      default: throw new Error(`Unknown route ${method} ${path}`);
    }
  }
}
function markdown(groups, model) {
  const out = ['# Weight Cloud Atlas & Lab Notebook', '', `- Exported: \`${now()}\``, `- Model filter: \`${model || 'all'}\``, `- Groups: **${groups.length}**`, ''], flat = (s) => String(s ?? '').replace(/\s*\n\s*/g, ' ');
  for (const g of groups) {
    const s = g.summary; out.push(`## ${flat(g.name)}`, '', `- **ID:** \`${g.id}\``, `- **Model:** \`${g.model_id}\``, `- **Color:** \`${g.color}\``, `- **Fingerprint:** \`${g.fingerprint_sha256}\``, `- **Created:** ${g.created_utc}`, `- **Updated:** ${g.updated_utc}`, ...(g.description ? [`- **Description:** ${flat(g.description)}`] : []), `- **Nodes:** ${s.node_count} across layers [${s.layers.join(', ')}]`, `- **Modules:** ${Object.entries(s.counts_by_module).map(([k, v]) => `${k}=${v}`).join(', ')}`, `- **Centroid (xyz):** [${s.centroid_xyz.join(', ')}]`, '');
    if (!g.notes.length) out.push('_No notes yet._');
    else out.push('### Lab Notes', '', ...g.notes.flatMap((n) => { const c = n.context ?? {}, line = (k, v) => (v === null || v === undefined || v === '' ? [] : [`  - ${k}: ${v}`]), code = (v) => (v ? `\`${flat(v)}\`` : null); return [`- **${n.ts_utc}** — ${flat(n.text)}`, ...line('Tags', n.tags.join(', ')), ...line('Op', c.op ? `\`${c.op} ${c.value}\`` : null), ...line('Other edits on', otherEdits(c) || null), ...line('Mean KL', c.mean_kl), ...line('Tokens measured', c.token_count), ...line('Max ripple layer', c.max_ripple_layer), ...line('Prompt', code(c.prompt)), ...line('Baseline', code(c.baseline_text)), ...line('Steered', code(c.steered_text)), ...line('Capture', code(c.capture_id)), ...line('Source', c.source === 'simulation' ? 'simulated toy network, not real model output' : c.source)]; }));
    out.push('');
  }
  return out.join('\n');
}
