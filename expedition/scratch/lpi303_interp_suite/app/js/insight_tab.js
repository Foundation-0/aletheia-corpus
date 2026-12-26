// Interp-Insight: the original panel runs unchanged in a frame; saved experiments open beside it.
import { CloudView } from './cloud_view.js';
import { esc, ripple } from './charts.js';
import { color, layerSpan, modules } from './groups.js';
import { badges, count, diff, when } from './notebook.js';
export class Insight {
  constructor($, hooks) { this.$ = $; Object.assign(this, hooks); this.paused = true; this.queue = []; this.model = this.tag = ''; $('source').onchange = (e) => this.open(e.target.value); $('atlas-toggle').onclick = () => this.showAtlas($('atlas').hidden); $('atlas').onclick = (e) => { const b = e.target.closest('button'); if (b) this.atlasTap(b.dataset); }; $('atlas').onchange = (e) => { this[e.target.dataset.pick] = e.target.value; this.atlas(); }; }
  mount() {
    if (this.frame) return; const f = this.frame = document.createElement('iframe'); f.title = 'Transformer flow scope'; f.src = 'insight/index.html';
    f.onload = () => { const w = f.contentWindow, raf = w.requestAnimationFrame.bind(w); w.requestAnimationFrame = (cb) => (this.stopped() ? (this.queue.push(cb), 0) : raf(cb)); this.raf = raf; };
    this.$('frame-box').append(f);
  }
  stopped() { return this.paused || this.$('frame-box').hidden; }
  flush() { if (this.raf && !this.stopped()) this.queue.splice(0).forEach((cb) => this.raf(cb)); }
  pause() { this.paused = true; this.trail?.pause(); }
  resume() { this.paused = false; this.mount(); this.flush(); if (!this.$('compare').hidden) this.trail?.play(); this.refresh(); this.atlas(); }
  async refresh(id = this.id) { const list = (await this.call('GET', '/api/captures'))?.captures ?? []; this.$('source').innerHTML = `<option value="">Pre-Captured Reference Suite (6 Models · 5 Stories)</option><optgroup label="Conducted Interface Experiments (${list.length})">${list.map((c) => `<option value="${esc(c.id)}">${esc(c.label)}</option>`).join('')}</optgroup>`; this.$('source').value = id ?? ''; }
  // ---------- weight groups and lab notes ----------
  async showAtlas(open) { const $ = this.$; $('atlas').hidden = !open; $('atlas-toggle').setAttribute('aria-pressed', open); if (open) { $('frame-box').hidden = $('compare').hidden = true; this.trail?.pause(); await this.notebook.refresh(); this.atlas(); } else await this.open(this.id); }
  async atlasTap(d) { if (d.export) this.notebook.api.exportAtlas(d.export, this.model); else if (d.revisit) this.revisit(this.notebook.find(d.revisit)); else if (d.capture) await this.open(d.capture); }
  /** One table per group, trials oldest first, so contrasting edits sit one above the other. */
  async atlas() {
    const all = this.notebook.all; this.$('atlas-count').textContent = all.length; if (this.$('atlas').hidden) return;
    const caps = new Set(((await this.call('GET', '/api/captures'))?.captures ?? []).map((c) => c.id)), pick = (key, label, list) => { if (!list.includes(this[key])) this[key] = ''; return `<select data-pick="${key}" aria-label="${label}"><option value="">${label}: all</option>${list.map((x) => `<option ${x === this[key] ? 'selected' : ''}>${esc(x)}</option>`).join('')}</select>`; };
    const tools = `<div class="tools">${pick('model', 'Model', [...new Set(all.map((g) => g.model_id))])}${pick('tag', 'Tag', [...new Set(all.flatMap((g) => g.notes.flatMap((n) => n.tags)))])}<button data-export="md">Export .md</button><button data-export="json">Export .json</button></div>`;
    const row = (n) => { const c = n.context ?? {}, cap = c.capture_id; return `<tr data-note="${esc(n.id)}"><td>${when(n.ts_utc)}</td><td colspan="${Object.keys(c).length ? 1 : 2}">${Object.keys(c).length ? badges(c) : '<span class="soft">No run attached</span>'}</td>${Object.keys(c).length ? `<td><span class="soft">${esc(c.prompt)}</span>${diff(c)}</td>` : ''}<td>${n.tags.map(esc).join(', ')}</td><td class="text">${esc(n.text)}</td><td>${cap ? (caps.has(cap) ? `<button data-capture="${esc(cap)}">Open Capture</button>` : '<span class="soft">Capture gone</span>') : ''}</td></tr>`; };
    const cards = all.filter((g) => !this.model || g.model_id === this.model).map((g) => [g, g.notes.filter((n) => !this.tag || n.tags.includes(this.tag))]).filter(([, ns]) => !this.tag || ns.length).map(([g, ns]) => `<section class="card" data-group-id="${esc(g.id)}" style="--c:${color(g)}"><h2><i class="dot"></i>${esc(g.name)}<button data-revisit="${esc(g.id)}">Revisit in Interp-Interface ←</button></h2>${g.description ? `<p>${esc(g.description)}</p>` : ''}<p class="soft">${esc(g.model_id)} · ${g.summary.node_count} weights · ${layerSpan(g.summary.layers)} · ${modules(g)} · ${count(g.notes.length)}<br><code>${esc(g.fingerprint_sha256)}</code></p>${ns.length ? `<div class="scroll"><table><tr><th>When</th><th>Edit and result</th><th>Baseline → steered</th><th>Tags</th><th>Note</th><th></th></tr>${ns.map(row).join('')}</table></div>` : '<p class="soft">No trials logged yet.</p>'}</section>`);
    this.$('atlas').innerHTML = tools + (cards.join('') || '<p>No saved groups. In Interp-Interface, select weights and tap Save Group.</p>');
  }
  async open(id) {
    this.$('atlas').hidden = true; this.$('atlas-toggle').setAttribute('aria-pressed', false);
    this.id = id || ''; await this.refresh(); this.trail?.pause(); const c = id ? await this.call('GET', `/api/captures/${encodeURIComponent(id)}`) : null, box = this.$('compare');
    box.hidden = !c; this.$('frame-box').hidden = !!c; if (!c) { this.flush(); return; }
    this.capture = c.capture ?? c; this.show(this.capture);
  }
  show(c) {
    const box = this.$('compare'), ops = c.hook_program?.ops ?? [], t = c.trajectories ?? {}, L = c.n_layers ?? c.ripple_by_layer?.length ?? 1, pct = (r) => (r ?? []).slice(0, 3).map(([w, p]) => `${esc(w.trim())} ${(p * 100).toFixed(0)}%`).join(', ');
    const rows = (x) => (Array.isArray(x) && x.length ? `<div class="scroll"><table><tr><th>Weight</th><th>Baseline</th><th>Steered</th></tr>${x.map((r) => `<tr><td>${esc(r.id ?? `Layer ${r.layer}`)}</td><td>${(+(r.baseline ?? 0)).toFixed(3)}</td><td>${(+(r.steered ?? 0)).toFixed(3)}</td></tr>`).join('')}</table></div>` : '<p>Not recorded for this experiment.</p>');
    const n = (v) => (Number.isFinite(v) ? v.toFixed(3) : 'n/a'), probes = (x) => (x?.length ? `<div class="scroll"><table><tr><th>Layer</th><th>Change (L2)</th><th>Relative change</th><th>Cosine similarity</th><th>MLP gain</th></tr>${x.map((r) => `<tr><td>${r.layer}</td><td>${n(r.ripple_l2)}</td><td>${n(r.rel_ripple)}</td><td>${n(r.cos_sim)}</td><td>${n(r.mlp_directional_jvp_gain)}</td></tr>`).join('')}</table></div>` : '<p>Not recorded for this experiment.</p>');
    box.innerHTML = `<section class="full"><h2>${esc(c.label)}<button id="reload-hooks">Reload Hooks into Interp-Interface ←</button></h2><p>${esc(c.model_id)}${c.source === 'simulation' ? '. Simulated toy network, not real model output.' : `. Real model output${c.device ? `, recorded on ${esc(c.device)}` : ''}.`} Mean KL ${(c.mean_kl ?? 0).toFixed(4)} over ${c.tokens_generated ?? 0} tokens.</p>${c.group_names?.length ? `<p>Weight groups touched: ${esc(c.group_names.join(', '))}</p>` : ''}<p>Prompt: ${esc(c.prompt)}</p><p>Baseline: ${esc(c.baseline_text)}</p><p>Steered: ${esc(c.generated_text)}</p></section>
<section><h2>Trajectory, baseline and steered</h2><div id="trail"><canvas></canvas><canvas></canvas></div></section><section><h2>KL by layer</h2><div id="c-kl"></div><h2>Change passed downstream, by layer</h2><div id="c-ripple"></div></section>
<section><h2>Edits applied</h2>${ops.length ? `<div class="scroll"><table><tr><th>Edit</th><th>Value</th><th>Target</th></tr>${ops.map((o) => `<tr><td>${esc(o.op)}${o.enabled ? '' : ' (off)'}</td><td>${esc(o.value)}</td><td>${esc((o.target.node_ids ?? []).join(', '))}</td></tr>`).join('')}</table></div>` : '<p>None. Both runs are the same.</p>'}</section>
<section><h2>Best guesses by layer</h2><div class="scroll"><table><tr><th>Layer</th><th>Baseline</th><th>Steered</th></tr>${(Array.isArray(c.logit_lens) ? c.logit_lens : []).map((r, i) => `<tr><td>${r.layer ?? i}</td><td>${pct(r.baseline)}</td><td>${pct(r.steered)}</td></tr>`).join('')}</table></div></section>
<section><h2>Heads that changed most</h2>${rows(c.head_summary)}</section><section><h2>SwiGLU neurons that changed most</h2>${rows(c.swiglu_summary)}</section><section><h2>Scratchpad channels</h2>${rows(c.scratchpad_summary)}</section>
<section><h2>Deep probes</h2>${probes(c.deep_probes?.layers)}</section>`;
    ripple(this.$('c-kl'), c.kl_by_layer ?? [], L, '#8fcaf2', 90); ripple(this.$('c-ripple'), c.ripple_by_layer ?? [], L, '#ffa45c', 90);
    this.$('reload-hooks').onclick = () => this.reload(c);
    const v = this.trail = new CloudView(...this.$('trail').children); v.setGeometry({ nodes: [], n_layers: L }); v.traj = { s: (t.steered_xyz ?? []).map((p) => [p, p]), b: (t.baseline_xyz ?? []).map((p) => [p, p]) }; v.fit([...(t.steered_xyz ?? []), ...(t.baseline_xyz ?? [])]); if (!this.paused) v.play();
  }
}
