// Talks to the local server when it answers, otherwise to the built-in simulation. Same calls either way.
import { SimBackend } from './sim_backend.js';
export const EVENTS = ['status', 'layer_frame', 'token_emitted', 'run_done'];
class Live {
  constructor() { this.live = true; this.on = {}; }
  async start() {
    this.es = new EventSource('/api/events');
    for (const e of EVENTS) this.es.addEventListener(e, (m) => this.on[e]?.(JSON.parse(m.data)));
    this.es.onopen = () => this.on.link?.(true); this.es.onerror = () => this.on.link?.(false);
  }
  async request(method, path, body) {
    const r = await fetch(path, method === 'GET' ? {} : { method, headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body ?? {}) });
    const j = await r.json(); if (!r.ok || j.ok === false) throw new Error(j.error ?? `The server answered ${r.status}.`); return j;
  }
}
export async function connect(handlers) {
  let health = null;
  try { const r = await fetch('/api/health', { signal: AbortSignal.timeout(2500) }); if (r.ok) health = await r.json(); } catch { /* no server: use the simulation */ }
  const b = health?.ok && health.mode === 'live' ? new Live() : new SimBackend();
  Object.assign(b.on, handlers); await b.start(); return b;
}
