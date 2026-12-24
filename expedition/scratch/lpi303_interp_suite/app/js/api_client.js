// Talks to the local server when it answers, otherwise to the built-in simulation. Same calls either way.
import { SimBackend } from './sim_backend.js';
import { GroupStore } from './groups.js';
export const EVENTS = ['status', 'layer_frame', 'token_emitted', 'run_done'];
class Live {
  constructor() { this.live = true; this.on = {}; }
  async start() {
    const probe = await fetch('/api/groups'); await probe.text(); // an unread answer would hold its connection open
    if (probe.status === 404) this.groups = new GroupStore(); // an older server: keep groups in this browser
    this.es = new EventSource('/api/events');
    for (const e of EVENTS) this.es.addEventListener(e, (m) => this.on[e]?.(JSON.parse(m.data)));
    this.es.onopen = () => this.on.link?.(true); this.es.onerror = () => this.on.link?.(false);
  }
  async request(method, path, body) {
    if (this.groups && path.startsWith('/api/groups')) return this.groups.request(method, path, body);
    // The server does not read a body on DELETE, so one would corrupt the next request on the connection.
    const r = await fetch(path, method === 'GET' || method === 'DELETE' ? { method } : { method, headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body ?? {}) });
    if (r.ok && r.headers.get('Content-Type')?.startsWith('text/markdown')) return r.text();
    const j = await r.json(); if (!r.ok || j.ok === false) throw new Error(j.error ?? `The server answered ${r.status}.`); return j;
  }
}
/** The nine weight-group routes. `call` reports errors itself and answers null. */
export const groupsApi = (call, id = encodeURIComponent) => ({
  list: async (model) => (await call('GET', `/api/groups${model ? `?model_id=${id(model)}` : ''}`))?.groups,
  create: async (body) => (await call('POST', '/api/groups', body))?.group,
  get: async (g) => (await call('GET', `/api/groups/${id(g)}`))?.group,
  update: async (g, patch) => (await call('PATCH', `/api/groups/${id(g)}`, patch))?.group,
  remove: (g) => call('DELETE', `/api/groups/${id(g)}`),
  addNote: (g, body) => call('POST', `/api/groups/${id(g)}/notes`, body),
  updateNote: (g, n, body) => call('PATCH', `/api/groups/${id(g)}/notes/${id(n)}`, body),
  removeNote: (g, n) => call('DELETE', `/api/groups/${id(g)}/notes/${id(n)}`),
  async exportAtlas(format, model) {
    const r = await call('GET', `/api/groups/export?format=${format}${model ? `&model_id=${id(model)}` : ''}`); if (!r) return;
    const { ok, ...bundle } = typeof r === 'string' ? {} : r, a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([typeof r === 'string' ? r : JSON.stringify(bundle, null, 2)], { type: format === 'md' ? 'text/markdown' : 'application/json' }));
    a.download = `weight_cloud_atlas${model ? `_${model}` : ''}.${format}`; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 10000);
  },
});
export async function connect(handlers) {
  let health = null;
  try { const r = await fetch('/api/health', { signal: AbortSignal.timeout(2500) }); if (r.ok) health = await r.json(); } catch { /* no server: use the simulation */ }
  const b = health?.ok && health.mode === 'live' ? new Live() : new SimBackend();
  Object.assign(b.on, handlers); await b.start(); return b;
}
