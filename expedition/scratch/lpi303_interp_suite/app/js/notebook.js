// Tab 1's saved weight groups: the save form, the list in the dock, and each group's lab notebook drawer.
import { groupsApi } from './api_client.js';
import { COLORS, TAGS, color, layerSpan, modules, opLabel, otherEdits } from './groups.js';
import { esc } from './charts.js';
const same = (g, ids) => g.node_ids.length === ids.size && g.node_ids.every((id) => ids.has(id));
export const when = (ts) => new Date(ts).toLocaleString([], { dateStyle: 'medium', timeStyle: 'short' });
export const count = (n) => `${n} ${n === 1 ? 'note' : 'notes'}`;
/** What a trial measured, as badges. Shared by the drawer, the attach preview and Tab 2. */
export function badges(c) {
  const more = otherEdits(c), b = [`<b class="op">${esc(opLabel(c.op, c.value))}</b>`];
  if (more) b.push(`<span class="warn">+${more} other ${more === 1 ? 'edit' : 'edits'} on</span>`);
  if (Number.isFinite(c.mean_kl)) b.push(`<span>KL ${c.mean_kl.toFixed(4)}</span>`, `<span>${c.max_ripple_layer == null ? 'no ripple' : `ripple peak L${c.max_ripple_layer}`}</span>`);
  if (c.token_count) b.push(`<span>${c.token_count === 1 ? 'next token only' : `${c.token_count} tokens`}</span>`);
  if (c.source === 'simulation') b.push('<span class="warn">simulated</span>');
  return `<div class="badges">${b.join('')}</div>`;
}
export const diff = (c) => (c.baseline_text == null ? '' : `<p class="diff"><span>${esc(c.baseline_text.trim() || '(space)')}</span> → <span class="steered">${esc((c.steered_text ?? '').trim() || '(space)')}</span></p>`);
const chips = (on) => TAGS.map((t) => `<button type="button" data-tag="${t}" aria-pressed="${on.includes(t)}">${t}</button>`).join('');
const pressed = (el) => [...el.querySelectorAll('[data-tag][aria-pressed=true]')].map((b) => b.dataset.tag);
/** Deleting takes a second tap on the same button. */
function sure(b) { if (b.dataset.armed) return true; const was = b.textContent; b.dataset.armed = '1'; b.textContent = 'Tap again to delete'; setTimeout(() => { delete b.dataset.armed; b.textContent = was; }, 4000); return false; }

export class Notebook {
  /** app: { call, view, model(), context(group), picked(), select(group), reapply(group, context), openCapture(id), saved(group), removed(id), changed() } */
  constructor($, app) {
    this.$ = $; this.app = app; this.api = groupsApi(app.call); this.all = []; this.drafts = new Map(); this.captures = new Set(); this.chosen = null; this.filter = '';
    $('save-group').onclick = () => this.form($('group-form').hidden); $('group-cancel').onclick = () => this.form(false);
    $('swatches').innerHTML = COLORS.map((c, i) => `<button type="button" data-color="${c}" style="--c:${c}" aria-label="${['Amber', 'Cyan', 'Violet', 'Green', 'Rose', 'Blue'][i]}"></button>`).join('');
    $('swatches').onclick = (e) => { if (e.target.dataset.color) this.paint(e.target.dataset.color); };
    $('group-form').onsubmit = (e) => { e.preventDefault(); this.create(); };
    $('groups-toggle').onclick = () => { const open = $('group-list').hidden; $('group-list').hidden = !open; $('groups-toggle').setAttribute('aria-expanded', open); };
    $('group-list').onclick = (e) => { const b = e.target.closest('button'), g = b && this.find(b.closest('[data-group-id]').dataset.groupId); if (!g) return; if (b.dataset.act === 'select') app.select(g); else if (b.dataset.act === 'pin') this.pin(g); else this.open(g.id, b); };
    $('notebook').onclick = (e) => { const b = e.target.closest('button'); if (b) this.act(b); };
    $('notebook').addEventListener('keydown', (e) => { if (e.key === 'Escape') this.close(); });
    $('notebook').addEventListener('input', (e) => { if (e.target.id === 'note-text') { this.drafts.set(this.id, e.target.value); this.ready(); } else if (e.target.id === 'attach') { this.preview(); } });
    $('notebook').addEventListener('change', (e) => this.rename(e.target));
  }
  find(id) { return this.all.find((g) => g.id === id); }
  get groups() { return this.all.filter((g) => g.model_id === this.app.model()); }
  /** The saved group holding exactly these weights. When two do, the one last tapped. */
  match(ids) { const s = new Set(ids); if (!s.size) return null; const hit = this.groups.filter((g) => same(g, s)); return hit.find((g) => g.id === this.chosen) ?? hit[0] ?? null; }
  // Rows keep creation order, so nothing moves under a finger when a group is edited.
  async refresh() { const list = await this.api.list(); if (!list) return; this.all = list.sort((a, b) => (a.created_utc < b.created_utc ? 1 : a.created_utc > b.created_utc ? -1 : a.id < b.id ? 1 : -1)); this.render(); this.app.changed(); }
  render() {
    const $ = this.$, gs = this.groups; $('group-count').textContent = `${gs.length}`; this.mark();
    this.app.view.setLandmarks(gs.filter((g) => g.pinned_overlay).map((g) => ({ name: g.name, color: color(g), node_ids: g.node_ids })));
    $('group-list').innerHTML = gs.map((g) => `<div class="group" data-group-id="${esc(g.id)}" style="--c:${color(g)}"><button data-act="select"><i class="dot"></i><span><b>${esc(g.name)}</b><small>${g.summary.node_count}n · ${layerSpan(g.summary.layers)} · <code>${esc(g.fingerprint_sha256.slice(0, 8))}</code></small></span></button><button data-act="pin" aria-pressed="${!!g.pinned_overlay}" aria-label="Mark ${esc(g.name)} in 3D"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12Z"/>${g.pinned_overlay ? '<circle cx="12" cy="12" r="3"/>' : '<path d="M4 20 20 4"/>'}</svg></button><button data-act="notes" aria-label="Open notebook for ${esc(g.name)}, ${count(g.notes.length)}">${count(g.notes.length)}</button></div>`).join('') || '<p class="soft">None for this model yet. Select weights, then tap Save Group.</p>';
    this.mark();
  }
  /** Highlight the row whose weights are exactly the current selection. */
  mark() { const g = this.match(this.app.picked()); this.active = g; document.querySelectorAll('#group-list [data-act=select]').forEach((b) => b.setAttribute('aria-pressed', b.parentElement.dataset.groupId === g?.id)); if (!this.app.picked().length) this.form(false); }
  // ---------- save ----------
  form(open) { const $ = this.$; if (open === !$('group-form').hidden) return; $('group-form').hidden = !open; $('save-group').setAttribute('aria-expanded', open); if (!open) return; $('group-name').value = ''; $('group-desc').value = ''; this.paint(COLORS[this.groups.length % COLORS.length]); $('group-name').focus(); }
  paint(c) { this.color = c; document.querySelectorAll('#swatches button').forEach((b) => b.setAttribute('aria-pressed', b.dataset.color === c)); }
  async create() {
    const $ = this.$, name = $('group-name').value.trim(), node_ids = this.app.picked(); if (!name || !node_ids.length || this.busy) return;
    this.busy = true; const g = await this.api.create({ model_id: this.app.model(), name, node_ids, description: $('group-desc').value.trim(), color: this.color, pinned_overlay: true }); this.busy = false; if (!g) return;
    this.form(false); this.chosen = g.id; await this.refresh(); this.app.saved(g);
  }
  async pin(g) { if (await this.api.update(g.id, { pinned_overlay: !g.pinned_overlay })) await this.refresh(); }
  // ---------- notebook drawer ----------
  async open(id, opener) {
    const g = await this.api.get(id), caps = (await this.app.call('GET', '/api/captures'))?.captures ?? []; if (!g) return;
    this.id = id; this.group = g; this.opener = opener; this.filter = ''; this.captures = new Set(caps.map((c) => c.id)); const s = g.summary, by = g.targets.map((t) => `<tr><td>L${t.layer}</td><td>${esc(t.module)}</td><td>${esc(t.indices.join(', '))}</td></tr>`).join('');
    const box = this.$('notebook'); box.style.setProperty('--c', color(g)); box.hidden = false; box.scrollTop = 0;
    box.innerHTML = `<header><i class="dot"></i><input id="nb-name" aria-label="Group name" maxlength="120" value="${esc(g.name)}"><button data-do="close">Close</button></header>
<section><textarea id="nb-desc" rows="2" aria-label="Description" placeholder="Add a description">${esc(g.description)}</textarea><p><b id="nb-count">${s.node_count} weights</b> · ${layerSpan(s.layers)} · ${modules(g)}</p><details><summary>Every weight, by layer</summary><div class="scroll"><table><tr><th>Layer</th><th>Module</th><th>Indices</th></tr>${by}</table></div></details>
<button data-do="copy" class="hash" aria-label="Copy the SHA-256 fingerprint"><code>${esc(g.fingerprint_sha256)}</code><span>Copy SHA-256</span></button><div class="row even"><button data-do="select">Re-select in 3D</button><button data-do="delete">Delete Group</button></div><div class="row even"><button data-do="md">Export Atlas .md</button><button data-do="json">Export .json</button></div></section>
<section id="log"><h2>Log an observation</h2><label class="check"><input type="checkbox" id="attach" checked>Attach current live run</label><div id="attach-preview"></div><textarea id="note-text" rows="4" aria-label="Observation" placeholder="What did you see?">${esc(this.drafts.get(id) ?? '')}</textarea><div class="chips">${chips([])}</div><button data-do="save-note" class="primary">Save Note</button></section>
<section><h2>Trials <output id="trial-count"></output></h2><div class="chips" id="trial-filter"></div><div id="trials"></div></section>`;
    this.preview(); this.trials(); box.querySelector('[data-do=close]').focus({ preventScroll: true });
  }
  close() { this.$('notebook').hidden = true; this.id = null; this.opener?.isConnected ? this.opener.focus() : this.$('groups-toggle').focus(); }
  /** Show exactly what Save Note would attach. Called again whenever the run or the edits change. */
  preview() {
    if (!this.id) return; const c = this.app.context(this.group), box = this.$('attach'); box.disabled = !c; const on = c && box.checked;
    this.$('attach-preview').innerHTML = !c ? '<p class="soft">Nothing to attach yet. Run a prompt or apply an edit.</p>' : on ? `<div class="attach">${badges(c)}${c.prompt ? `<p class="soft">${esc(c.prompt)}</p>` : ''}${diff(c)}${c.mean_kl == null ? '<p class="soft">No measurement matches the current edits. Press Run to get one.</p>' : ''}${c.capture_id ? `<p class="soft">Capture <code>${esc(c.capture_id)}</code></p>` : ''}</div>` : ''; this.ready();
  }
  ready() { const b = this.$('notebook').querySelector('[data-do=save-note]'); b.disabled = !(this.$('note-text').value.trim() || (this.$('attach').checked && !this.$('attach').disabled)); }
  trials() {
    const notes = this.group.notes, tags = [...new Set(notes.flatMap((n) => n.tags))]; if (!tags.includes(this.filter)) this.filter = '';
    this.$('trial-count').textContent = count(notes.length); this.$('trial-filter').innerHTML = tags.length ? ['', ...tags].map((t) => `<button data-filter="${esc(t)}" aria-pressed="${t === this.filter}">${esc(t || 'All')}</button>`).join('') : '';
    this.$('trials').innerHTML = [...notes].reverse().filter((n) => !this.filter || n.tags.includes(this.filter)).map((n) => { const c = n.context ?? {}, has = Object.keys(c).length > 0, cap = c.capture_id; return `<article data-note="${esc(n.id)}"><time datetime="${esc(n.ts_utc)}">${when(n.ts_utc)}</time>${has ? badges(c) : ''}${c.prompt ? `<p class="soft">${esc(c.prompt)}</p>` : ''}${diff(c)}${n.text ? `<p class="text">${esc(n.text)}</p>` : ''}${n.tags.length ? `<p class="soft">${n.tags.map((t) => `#${esc(t)}`).join(' ')}</p>` : ''}<div class="row even">${c.op ? `<button data-do="reapply" ${this.app.canApply(c) ? '>Re-apply Op' : 'disabled>Snapshot gone'}</button>` : ''}${cap ? `<button data-do="capture" ${this.captures.has(cap) ? '' : 'disabled'}>${this.captures.has(cap) ? 'Open Capture' : 'Capture gone'}</button>` : ''}<button data-do="edit">Edit</button><button data-do="drop">Delete</button></div></article>`; }).join('') || '<p class="soft">No trials logged yet.</p>';
  }
  async reload() { const g = await this.api.get(this.id); if (g) { this.group = g; this.trials(); } await this.refresh(); }
  async rename(el) {
    const key = { 'nb-name': 'name', 'nb-desc': 'description' }[el.id]; if (!key) return; const v = el.value.trim(), g = this.group;
    if (key === 'name' && !v) { el.value = g.name; return; } if (v === g[key]) return;
    const r = await this.api.update(g.id, { [key]: v }); if (r) { g[key] = v; await this.refresh(); } else el.value = g[key];
  }
  async act(b) {
    const g = this.group, card = b.closest('article'), n = card && g.notes.find((x) => x.id === card.dataset.note), d = b.dataset;
    if (d.tag) { b.setAttribute('aria-pressed', b.getAttribute('aria-pressed') !== 'true'); return; }
    if (d.filter !== undefined) { this.filter = d.filter; this.trials(); return; }
    switch (d.do) {
      case 'close': this.close(); break;
      case 'select': this.app.select(g, true); break;
      case 'copy': try { await navigator.clipboard.writeText(g.fingerprint_sha256); b.lastElementChild.textContent = 'Copied'; } catch { getSelection().selectAllChildren(b.firstElementChild); b.lastElementChild.textContent = 'Selected: copy it by hand'; } break;
      case 'md': case 'json': await this.api.exportAtlas(d.do, g.model_id); break;
      case 'delete': if (sure(b) && await this.api.remove(g.id)) { this.drafts.delete(g.id); this.all = this.all.filter((x) => x.id !== g.id); this.close(); this.app.removed(g.id); await this.refresh(); } break;
      case 'save-note': {
        const box = this.$('attach'), text = this.$('note-text'), log = this.$('log'), context = box.checked && !box.disabled ? this.app.context(g) : null; b.disabled = true;
        const r = await this.api.addNote(g.id, { text: text.value.trim(), tags: pressed(log), ...(context ? { context } : {}) });
        if (r) { this.drafts.delete(g.id); if (this.id === g.id) { text.value = ''; log.querySelectorAll('[data-tag]').forEach((x) => x.setAttribute('aria-pressed', false)); await this.reload(); } else await this.refresh(); }
        if (this.id) this.ready(); break;
      }
      case 'reapply': this.app.reapply(g, n.context); break;
      case 'capture': this.app.openCapture(n.context.capture_id); break;
      case 'drop': if (sure(b) && await this.api.removeNote(g.id, n.id)) await this.reload(); break;
      case 'edit': card.innerHTML = `<textarea rows="4" aria-label="Edit observation">${esc(n.text)}</textarea><div class="chips">${chips(n.tags)}</div><div class="row even"><button data-do="keep" class="primary">Save Changes</button><button data-do="undo">Cancel</button></div>`; card.querySelector('textarea').focus(); break;
      case 'undo': this.trials(); break;
      case 'keep': if (await this.api.updateNote(g.id, n.id, { text: card.querySelector('textarea').value.trim(), tags: [...n.tags.filter((t) => !TAGS.includes(t)), ...pressed(card)] })) await this.reload(); break;
      default:
    }
  }
}
