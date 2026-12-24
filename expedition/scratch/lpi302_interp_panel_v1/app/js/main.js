// Wires the controls, the stories and the five linked views to one shared state.
import { loadBundle, MODELS, FLOW_MODEL, modelName } from './data.js';
import { createStore, DEFAULTS } from './state.js';
import { Chamber, pathChannels, profileChannels } from './cloud3d.js';
import { STORIES } from './presets.js';
import { renderAtlas, drawMap, renderCone, renderLedger, renderTuning } from './views.js';
import { gradient, num, esc, word, tip, tipRows } from './charts.js';

const $ = (id) => document.getElementById(id);
const all = (q) => document.querySelectorAll(q);

async function start() {
  const D = await loadBundle();
  const store = createStore(D);
  $('model').innerHTML = MODELS.map((m) => `<option value="${m.id}">${esc(m.name)} (${esc(m.type.toLowerCase())})</option>`).join('');
  $('scene').innerHTML = Object.entries(store.scenes).map(([id, s]) => `<option value="${id}">${esc(s.name)}</option>`).join('');
  $('stories').innerHTML = STORIES.map((s) => `<button data-story="${s.id}" aria-pressed="false"><b>${esc(s.title)}</b><span>${esc(s.sub)}</span></button>`).join('');

  let chamber = null;
  try { chamber = new Chamber($('gl'), $('over'), D, store); } catch (e) { $('gl-error').textContent = e.message; $('gl-error').hidden = false; }

  // ---------- story, controls, keyboard ----------
  function tell(id, step) {
    const story = STORIES.find((x) => x.id === id);
    const at = story.steps[step];
    store.set({ ...DEFAULTS, playing: false, hover: null, ...at.set, story: id, step, focus: at.focus ?? story.focus });
  }
  const read = (el) => {
    if (el.type === 'checkbox') return el.checked;
    return el.type === 'range' || el.dataset.key === 'speed' ? Number(el.value) : el.value;
  };
  const parse = (v) => (v === 'true' ? true : v === 'false' ? false : v);
  document.addEventListener('input', (e) => {
    const el = e.target;
    if (el.id === 'mask') store.set({ mask: ['p00', 'p25', 'p50', 'p75'][el.value] });
    else if (el.dataset.key) store.set({ [el.dataset.key]: read(el), ...(el.dataset.key === 'layer' ? { playing: false } : {}) });
  });
  document.addEventListener('click', (e) => {
    const el = e.target.closest('button, tr[data-layer]');
    if (!el) return;
    const d = el.dataset;
    if (d.set) { const i = d.set.indexOf(':'), k = d.set.slice(0, i), v = d.set.slice(i + 1); store.set({ [k]: k === 'zoom' ? Number(v) : parse(v) }); }
    else if (d.storySet) store.set(JSON.parse(d.storySet));
    else if (d.look) chamber?.look(d.look);
    else if (d.layer) store.set({ layer: Number(d.layer) });
    else if (d.story) tell(d.story, 0);
    else if (d.step) tell(store.get().story, Number(d.step));
    else if (d.close) store.set({ story: null, focus: null });
  });
  const step = (by) => { const s = store.get(); store.set({ playing: false, layer: Math.max(0, Math.min(store.layerCount() - 1, s.layer + by)) }); };
  const toggle = () => { const s = store.get(); if (!s.playing && chamber && s.layer === store.layerCount() - 1) chamber.head = 0; store.set({ playing: !s.playing }); };
  $('back').onclick = () => step(-1);
  $('next').onclick = () => step(1);
  $('play').onclick = toggle;
  $('play').disabled = !chamber;
  $('reset').onclick = () => { store.set({ ...DEFAULTS }); chamber?.look('isometric'); };
  document.addEventListener('keydown', (e) => {
    if (e.target.closest('input, select, button, dialog') || e.ctrlKey || e.metaKey || e.altKey) return;
    const s = store.get();
    const act = { ' ': chamber ? toggle : () => {}, ArrowRight: () => step(1), ArrowLeft: () => step(-1), ArrowDown: () => store.set({ token: s.token + 1 }), ArrowUp: () => store.set({ token: s.token - 1 }) }[e.key];
    if (act && (!e.key.startsWith('Arrow') || document.activeElement === $('over')  || e.key === 'ArrowLeft' || e.key === 'ArrowRight')) { e.preventDefault(); act(); }
  });

  if (chamber) {
    chamber.onHover = (n, e) => {
      const s = store.get();
      const flow = s.model === FLOW_MODEL;
      const next = n && flow && store.scene().paths ? { layer: n.l, token: n.t } : null;
      if (next?.layer !== s.hover?.layer || next?.token !== s.hover?.token) store.set({ hover: next });
      if (!n) return tip.hide();
      const ch = chamber.ch;
      const v = flow ? ch.values(n.t, n.l) : ch.real[n.l];
      const scene = store.scene();
      const extra = flow && scene.paths ? [['State size', num(D.flow.norm[n.t * (D.flow.L + 1) + n.l + 1], 1)]] : [];
      tip.show(tipRows(flow ? `${word(scene.tokens[n.t])}, layer ${n.l}` : `Layer ${n.l}`, [[ch.name, (ch.fmt ?? num)(v)], ...extra]), e);
    };
  }

  // ---------- shared chrome ----------
  function chrome(s) {
    const flow = s.model === FLOW_MODEL, scene = store.scene();
    const when = { flow, paths: flow && scene.paths };
    all('[data-when]').forEach((el) => { el.hidden = !when[el.dataset.when]; });
    all('[data-show]').forEach((el) => { const [k, v] = el.dataset.show.split(':'); el.hidden = s[k] !== v; });
    all('[data-hide]').forEach((el) => { const [k, v] = el.dataset.hide.split(':'); el.hidden = s[k] === v || !flow; });
    all('[data-set]').forEach((el) => { const i = el.dataset.set.indexOf(':'); el.setAttribute('aria-pressed', String(s[el.dataset.set.slice(0, i)]) === el.dataset.set.slice(i + 1)); });
    const list = (flow ? pathChannels(D, scene) : profileChannels(D, s.model, s.suite)).filter((c) => !c.never);
    const key = list.map((c) => c.id + !!c.off).join();
    if ($('channel').key !== key) { $('channel').key = key; $('channel').innerHTML = list.map((c) => `<option value="${c.id}" ${c.off ? 'disabled' : ''}>${esc(c.name)}${c.off ? ' (not in this prompt)' : ''}</option>`).join(''); }
    $('layer').max = store.layerCount() - 1;
    $('token').max = scene.tokens.length - 1;
    all('.top [data-key], #p-chamber [data-key], #p-atlas [data-key]').forEach((el) => { if (el.type === 'checkbox') el.checked = s[el.dataset.key]; else el.value = s[el.dataset.key]; });
    const ch = chamber?.ch;
    if (ch) $('channel').value = ch.id;
    $('layer-out').textContent = `${s.layer} of ${store.layerCount() - 1}`;
    $('token-out').textContent = word(scene.tokens[s.token]);
    $('play').textContent = s.playing ? 'Pause' : 'Play';
    $('where').textContent = flow ? `“${word(scene.tokens[s.token])}” at layer ${s.layer}` : `Layer ${s.layer}`;
    $('chamber-line').textContent = flow ? 'How does each word’s internal state grow and turn as it passes through the layers?' : `How does one measurement change from layer to layer in ${modelName(s.model)}?`;
    $('chamber-note').textContent = !flow ? `Ring size shows the measured value.${ch?.control ? ' The grey shell is the control.' : ''} Word paths were captured for ${modelName(FLOW_MODEL)} only.`
      : s.layout === 'basis' && scene.paths ? `Three captured axes, on a log scale. They hold ${(D.flow.ribbonShare * 100).toFixed(1)}% of the energy in attention and MLP writes, not counting the first word. Positions are stored in coarse steps, so small moves do not show.`
        : `Distance from the axis is the state’s size on a log scale; twist is how far it has turned. Grey points are the layer’s neurons in that layer’s own axes, so only depth is shared with the paths.${ch?.note ? ` ${ch.note}` : ''}`;
    if (ch) {
      const [lo, hi] = chamber.span;
      $('scale').innerHTML = `<span>${esc(ch.name)}</span><span>${num(lo)}</span><i style="background:${gradient(ch.scale)}"></i><span>${num(hi)}</span>`;
    }
    const kb = D.wire.map((b) => b / 1000);
    $('wire').innerHTML = `Data needed at this detail: <b>${kb[s.zoom].toFixed(2)} KB per word</b> (compressed changes, benchmark average)<div class="track"><i style="width:${(100 * kb[s.zoom]) / kb[3]}%"></i></div>`;
    all('[data-story]').forEach((el) => el.setAttribute('aria-pressed', el.dataset.story === s.story));
    const cap = $('caption');
    cap.hidden = !s.story;
    if (s.story && cap.key !== s.story + s.step) {
      const steps = STORIES.find((x) => x.id === s.story).steps;
      cap.innerHTML = `<p>${esc(steps[s.step].text(D))}</p><span>${s.step + 1} of ${steps.length}</span><button data-step="${s.step - 1}" ${s.step ? '' : 'disabled'}>Back</button><button data-step="${s.step + 1}" ${s.step < steps.length - 1 ? '' : 'disabled'}>Next</button><button data-close="1" class="quiet">Close</button>`;
    }
    cap.key = s.story ? s.story + s.step : null;
    all('.panel').forEach((el) => el.classList.toggle('focus', el.id === `p-${s.focus}`));
  }

  const views = { atlas: renderAtlas, cone: renderCone, ledger: renderLedger, tuning: renderTuning };
  function render(s, changed) {
    const only = (...keys) => [...changed].every((k) => keys.includes(k));
    if (chamber) {
      if (['model', 'scene', 'channel', 'layout', 'zoom', 'token', 'knock', 'suite'].some((k) => changed.has(k))) chamber.rebuild();
      else if (changed.has('layer')) chamber.buildLinks();
      chamber.dirty = true;
    }
    if (only('hover')) { if (s.model === FLOW_MODEL) drawMap(D, store); return; }
    // Rebuilding a panel replaces its controls, so keyboard focus is handed to the matching new control.
    const f = document.activeElement;
    const again = f?.dataset?.set ? `[data-set="${f.dataset.set}"]` : f?.id === 'mask' ? '#mask' : f?.dataset?.key ? `[data-key="${f.dataset.key}"]` : null;
    const home = f?.closest?.('.panel');
    if (!only('hover', 'playing', 'speed', 'zoom', 'channel', 'layout')) for (const [, draw] of Object.entries(views)) draw(D, store);
    chrome(s);
    if (again && home && !f.isConnected) home.querySelector(again)?.focus({ preventScroll: true });
  }
  store.subscribe(render);
  const everything = () => render(store.get(), new Set(['model']));
  let width = innerWidth;
  addEventListener('resize', () => { if (innerWidth !== width) { width = innerWidth; everything(); } });
  everything();
  document.documentElement.dataset.ready = 'true';
  window.panel = { store, tell, stories: STORIES };
}

start().catch((e) => {
  document.querySelector('main').innerHTML = `<section class="panel" style="grid-column:1/-1"><h2>The panel could not start</h2><p>${esc(e.message)}</p></section>`;
  console.error(e);
});
