// The four flat views. Each render function reads the shared state and draws one panel.
import { layerChart, dotRows, splitBar, legend, tip, tipRows, fitCanvas, openTable, viridis, iceAmber, css, gradient, esc, word, num, pct, signed, signedPct, INK, SERIES } from './charts.js';
import { FLOW_MODEL, MODELS, modelName, isBig, layerSeries, encoderRawSurvival, tuningShift, parallelWins, cutWins, median } from './data.js';
import { meanOver } from './presets.js';

const $ = (id) => document.getElementById(id);
const DIFFUSION = 'qwen3-0.6b-bd3lm';
const stat = (k, v) => `<dl class="stat"><dt>${esc(k)}</dt><dd>${esc(v)}</dd></dl>`;
const seg = (label, key, value, options) => `<span class="seg" role="group" aria-label="${esc(label)}">${options.map(([v, n]) => `<button data-set="${key}:${v}" aria-pressed="${String(value) === String(v)}">${esc(n)}</button>`).join('')}</span>`;
const note = (t) => `<p class="note">${esc(t)}</p>`;
const chart = (id, title) => `${title ? `<h3>${esc(title)}</h3>` : ''}<div id="${id}"></div>`;
const pick = (store) => (l) => store.set({ layer: l });

// ---------- atlas ----------
export function atlasCell(D, s, t, l) {
  const F = D.flow;
  if (s.metric === 'order') return { v: F.order[l]?.[t] ?? null, ref: null };
  if (s.metric === 'sensitivity') return { v: (s.against === 'random' ? F.vsRandom : F.vsSwapped)[l]?.[t] ?? null, ref: 1 };
  return { v: F.curv[l]?.[t] ?? null, ref: F.curvNull[l]?.[t] ?? null };
}
const METRIC = { order: 'Order-swap error', sensitivity: 'MLP sensitivity ratio', curvature: 'Two-word curvature' };

export function renderAtlas(D, store) {
  const s = store.get();
  const el = $('atlas');
  if (s.model !== FLOW_MODEL) {
    const all = layerSeries(D, s.model, s.suite);
    const k = s.metric === 'sensitivity' && s.against === 'swapped' ? 'swapped' : s.metric;
    const c = all[k];
    const series = [{ name: METRIC[s.metric], color: SERIES.blue, values: c.real }];
    if (c.control) series.push({ name: 'Random-noise control', color: SERIES.control, values: c.control, dash: true });
    el.innerHTML = legend(series) + '<div id="atlas-chart"></div>' + note(`One value per layer. The word-by-word map was captured for ${modelName(FLOW_MODEL)} only.`);
    layerChart($('atlas-chart'), { label: METRIC[s.metric], count: store.layerCount(), series, marker: s.layer, zero: true, height: 250, ref: c.ref ? { value: c.ref, name: 'Control' } : null, onPick: pick(store) });
    const v = c.real[s.layer], n = c.control?.[s.layer] ?? c.ref ?? null;
    $('atlas-read').innerHTML = readout(D, s, v, n);
    return;
  }
  if (!$('map')) {
    el.innerHTML = '<canvas class="map" id="map" role="img" aria-label="Map of layers by words"></canvas><div class="scale" id="map-scale"></div>';
    const at = (e) => {
      const g = $('map').geo, r = $('map').getBoundingClientRect();
      const l = Math.floor((e.clientX - r.left - g.x) / g.w), t = Math.floor((e.clientY - r.top - g.y) / g.h);
      return l >= 0 && l < D.flow.L && t >= 0 && t < D.flow.T ? { layer: l, token: t } : null;
    };
    $('map').onpointermove = (e) => {
      const p = at(e), st = store.get();
      if (p?.layer !== st.hover?.layer || p?.token !== st.hover?.token) store.set({ hover: p });
      if (!p) return tip.hide();
      const c = atlasCell(D, st, p.token, p.layer);
      tip.show(tipRows(`${word(D.flow.tokens[p.token])}, layer ${p.layer}`, [[METRIC[st.metric], num(c.v)], ...(c.ref === null ? [] : [['Control', num(c.ref)]])]), e);
    };
    $('map').onpointerleave = () => { store.set({ hover: null }); tip.hide(); };
    $('map').onclick = (e) => { const p = at(e); if (p) store.set(fitScene(store, p)); };
  }
  drawMap(D, store);
}

/** The short prompts hold only the first words or the last one, so a pick outside them opens the full sentence. */
function fitScene(store, p) {
  const sc = store.scene();
  return sc.paths && p.token < sc.tokens.length ? p : { ...p, scene: 'sentence' };
}

export function drawMap(D, store) {
  const s = store.get();
  const canvas = $('map');
  if (!canvas) return;
  const { T, L, tokens } = D.flow;
  const W = Math.max(260, $('atlas').clientWidth);
  const g = { x: 62, y: 4, h: 18, w: (W - 66) / L };
  canvas.geo = g;
  const c = fitCanvas(canvas, W, g.y + T * g.h + 20);
  const cells = Array.from({ length: T * L }, (_, i) => atlasCell(D, s, Math.floor(i / L), i % L));
  const vals = cells.map((x) => x.v).filter((v) => v !== null).sort((a, b) => a - b);
  const top = vals[Math.floor(vals.length * 0.98)];
  const ratio = s.metric === 'sensitivity';
  const reach = Math.max(1 - vals[0], top - 1);
  const scale = ratio ? iceAmber : viridis;
  const tone = (v) => (ratio ? 0.5 + (v - 1) / (2 * reach) : v / top);
  cells.forEach((q, i) => {
    const t = Math.floor(i / L), l = i % L;
    if (q.v === null) c.fillStyle = 'rgba(133,147,161,.12)';
    else c.fillStyle = css(scale(tone(q.v)), s.fade && q.ref !== null && q.v <= q.ref ? 0.28 : 1);
    c.fillRect(g.x + l * g.w, g.y + t * g.h, Math.max(1, g.w - 1), g.h - 1);
  });
  c.font = '11px system-ui, sans-serif';
  const inScene = store.scene().paths ? store.scene().tokens.length : 0;
  tokens.forEach((w, t) => { c.textAlign = 'right'; c.fillStyle = t === s.token && inScene > t ? '#fff' : INK.soft; c.fillText(word(w), g.x - 6, g.y + t * g.h + 13); });
  c.textAlign = 'center';
  c.fillStyle = INK.faint;
  for (let l = 0; l < L; l += 4) c.fillText(String(l), g.x + (l + 0.5) * g.w, g.y + T * g.h + 14);
  c.textAlign = 'right';
  c.fillText('Layer', g.x - 6, g.y + T * g.h + 14);
  const box = (t, l, col) => { c.strokeStyle = col; c.lineWidth = 2; c.strokeRect(g.x + l * g.w - 1, g.y + t * g.h - 1, g.w + 1, g.h + 1); };
  if (inScene > s.token) box(s.token, s.layer, '#fff');
  else { c.strokeStyle = 'rgba(255,255,255,.7)'; c.lineWidth = 1; c.strokeRect(g.x + s.layer * g.w - 0.5, g.y, g.w, T * g.h); }
  if (s.hover) box(s.hover.token, s.hover.layer, '#ffd084');
  $('map-scale').innerHTML = `<span>${ratio ? num(1 - reach, 2) : '0'}</span><i style="background:${gradient(scale)}"></i><span>${num(ratio ? 1 + reach : top, 2)} and above${ratio ? ', middle = 1 (same as control)' : ''}</span>`;
  const p = s.hover ?? (inScene > s.token ? s : null);
  if (!p) { $('atlas-read').innerHTML = '<p>Hover or click a cell. This prompt follows its last word only, and a click opens the full sentence.</p>'; return; }
  const q = atlasCell(D, s, p.token, p.layer);
  $('atlas-read').innerHTML = readout(D, { ...s, layer: p.layer }, q.v, q.ref, `${word(tokens[p.token])}, layer ${p.layer}`);
}

function readout(D, s, v, ref, title = `Layer ${s.layer}`) {
  const study = D.parallel[s.model];
  let tag = '';
  if (study) {
    const sets = Object.entries(study.arms);
    const hit = sets.find(([, a]) => a.bos_protected.low_xkl_safe.layers.includes(s.layer));
    tag = `<p>${hit ? `Layer ${s.layer} is in the tested set of ${hit[0]} layers that can run attention and MLP in parallel.` : `Layer ${s.layer} is not in a tested parallel set.`} Alone, it changes the output by ${num(study.fit_single_layer_kl_bos_prot[s.layer])} (divergence, first word protected).</p>`;
    if (s.layer === 1) { const e = study.endpoints.only_L1; tag += `<p>First-word protection takes layer 1 from ${num(e.bos_unprotected.mean_kl)} to ${num(e.bos_protected.mean_kl)} on the test prompts.</p>`; }
  }
  return `<p><b>${esc(title)}</b></p>${stat(METRIC[s.metric], num(v))}${ref === null ? stat('Control', 'none run') : stat('Control', num(ref)) + stat('Ratio to control', v === null ? 'not measured' : `${num(v / ref, 2)}×`)}${tag}`;
}

// ---------- influence scope ----------
export function renderCone(D, store) {
  const s = store.get();
  const L = store.layerCount();
  const m = D.models[s.model];
  const all = layerSeries(D, s.model, s.suite);
  const controls = $('cone-controls'), el = $('cone'), extra = $('cone-extra');
  controls.innerHTML = '';
  extra.innerHTML = '';
  $('mask-box').hidden = $('unmask-box').hidden = !(s.coneChart === 'arrow' && s.model === DIFFUSION);
  const draw = (o) => layerChart($('cone-chart'), { count: L, marker: s.layer, onPick: pick(store), height: 180, ...o });
  if (s.coneChart === 'arrow') {
    if (s.model !== DIFFUSION) {
      el.innerHTML = note(m.kind === 'encoder' ? 'The encoder reads both ways. Its direction was not part of this capture.' : 'In a causal decoder, later words cannot reach earlier ones, so every layer runs fully forward. There is no direction to compare.')
        + `<div><button data-set="model:${DIFFUSION}">Show the diffusion model</button></div>`;
    } else {
      controls.innerHTML = seg('Rotary position scale', 'alpha', s.alpha, [['1', 'Rotary on'], ['0.25', '¼ strength'], ['0', 'Off'], ['4', '4×']]);
      $('mask').value = ['p00', 'p25', 'p50', 'p75'].indexOf(s.mask);
      $('mask-out').textContent = pct(D.diffusion.mask[s.mask].p_mask, 0);
      const mask = D.diffusion.mask[s.mask];
      const KEY = { 0: 'alpha0', 0.25: 'alpha025', 4: 'alpha4' };
      const now = s.alpha === '1' ? mask.layers.arrow_content : m.cone[`${KEY[s.alpha]}_content_arrow`];
      const mid = s.alpha === '1' ? mask.median_arrow_content : m.cone_summary[`median_${KEY[s.alpha]}_content_arrow`];
      const plain = s.alpha === '1' && s.mask === 'p00';
      const series = [{ name: plain ? 'Lean of real content' : 'Current setting', color: SERIES.orange, values: now, kind: 'bar', colorAt: (v) => (v >= 0 ? SERIES.orange : SERIES.blue) }];
      if (!plain) series.push({ name: 'Rotary on, nothing hidden', color: SERIES.control, values: D.diffusion.mask.p00.layers.arrow_content, dash: true });
      el.innerHTML = legend([{ name: 'Forward', color: SERIES.orange, kind: 'bar' }, { name: 'Backward', color: SERIES.blue, kind: 'bar' }, ...series.slice(1)]) + chart('cone-chart')
        + `<div class="stats">${stat('Median lean (log₂)', signed(mid, 2))}${stat(`Layer ${s.layer}`, signed(now[s.layer], 2))}</div>`;
      draw({ label: 'Forward or backward lean by layer', series, zero: true, fmt: (v) => signed(v, 2) });
      const u = D.diffusion.unmask[s.unmask];
      $('unmask').value = s.unmask;
      $('unmask-out').textContent = `${pct(u.suffix_masked_fraction, 0)} hidden`;
      extra.innerHTML = `<div class="stats">${stat('Layer 1 lean', signed(u.layer1_arrow, 2))}${stat('Layer 16 lean', signed(u.layer16_arrow, 2))}${stat('Typical layer', signed(u.median_arrow, 2))}</div>${note('Rotary strength and hidden words were measured one at a time, never together.')}`;
    }
    return;
  }
  if (s.coneChart === 'split') {
    const series = [{ name: 'Share from changed attention', color: SERIES.blue, values: all.qk.real }, { name: 'Agreement of the two routes', color: SERIES.orange, values: all.cos.real }];
    el.innerHTML = legend(series) + chart('cone-chart');
    draw({ label: 'Routes of influence by layer', series, zero: true });
    const q = all.qk.real[s.layer], res = m.cone?.content_diag_res[s.layer];
    extra.innerHTML = q === null ? note(`Layer ${s.layer} was not measured for this model.`)
      : `<h3>Layer ${s.layer}: how influence travels between words</h3>${splitBar([{ name: 'Changed content (V)', v: 1 - q, color: SERIES.aqua }, { name: 'Changed attention (QK)', v: q, color: SERIES.blue }])}
        ${legend([{ name: 'Changed content (V)', color: SERIES.aqua, kind: 'bar' }, { name: 'Changed attention (QK)', color: SERIES.blue, kind: 'bar' }])}
        <div class="stats">${stat('Agreement of the routes (cosine)', signed(all.cos.real[s.layer], 2))}${res === undefined ? '' : stat('Carried by the word itself (residual)', num(res, 1))}</div>
        ${note('The three parts add up to the full derivative exactly. They were captured per layer, not per word.')}`;
    return;
  }
  const scene = store.scene();
  const series = [{ name: 'Real content', color: SERIES.blue, values: all.spread.real }, { name: 'Random nudge', color: SERIES.control, values: all.spread.control, dash: true }];
  el.innerHTML = legend(series) + chart('cone-chart', 'Spread to other words, relative to the word itself');
  draw({ label: 'Spread to other words by layer', series, zero: true });
  if (s.model === FLOW_MODEL) {
    if (!scene.paths) extra.innerHTML = note('Word-to-word influence was captured for the 16-word sentence. Choose it, or the France prompt, to see it.');
    else {
      const T = D.flow.T, F = D.flow.flux[s.layer], R = D.flow.fluxNull[s.layer];
      const words = scene.tokens.slice(s.token);
      const at = (f) => words.map((_, i) => f[(s.token + i) * T + s.token]);
      const real = at(F), ctrl = at(R);
      const top = Math.max(1e-9, ...real.slice(1), ...ctrl.slice(1));
      extra.innerHTML = `<h3>Nudge “${esc(word(scene.tokens[s.token]))}” in layer ${s.layer}: who feels it?</h3>${words.length < 2 ? note('This is the last word, so nothing comes after it.')
        : `<div class="reach">${words.slice(1).map((w, i) => `<div class="split-row" title="Random nudge: ${num(ctrl[i + 1])}"><span>${esc(word(w))}</span><span style="display:flex;align-items:center;gap:8px"><i style="height:9px;border-radius:2px;background:${SERIES.blue};width:${(72 * real[i + 1]) / top}%"></i>${num(real[i + 1], 2)}</span></div>`).join('')}</div>`}
        <div class="stats">${stat('Effect on the word itself', num(real[0], 1))}</div>`;
    }
  }
  extra.insertAdjacentHTML('beforeend', chart('cone-models', 'Real content against a random nudge, by model'));
  const rows = MODELS.map(({ id, name }) => {
    const x = D.models[id], b = isBig(id) ? D.tuning.live[s.suite][id.endsWith('instruct') ? 'inst_summary' : 'base_summary'] : null;
    const spread = b ? b.median_content_lateral / b.median_random_lateral : x.cone_summary.ratio_of_medians_lateral;
    const curve = b ? b.median_plaq_content_tot / b.median_plaq_random_tot : x.plaq_summary.median_content_to_random_ratio;
    return { name, dots: [{ v: spread, dy: -5, color: SERIES.blue, label: 'Spread ratio' }, { v: curve, dy: 5, color: SERIES.orange, label: 'Two-word curvature ratio' }] };
  });
  dotRows($('cone-models'), { label: 'Spread and curvature ratios by model', rows, axis: 'Ratio to random nudge (1 = same)', zero: true, ref: { value: 1 }, rowHeight: 28, left: 158 });
  extra.insertAdjacentHTML('beforeend', legend([{ name: 'Spread', color: SERIES.blue, kind: 'bar' }, { name: 'Two-word curvature', color: SERIES.orange, kind: 'bar' }]));
}

// ---------- ledger ----------
const LINES = {
  ledger: 'Which writes survive to the output, and which get erased by later layers?',
  lens: 'What does the model want to say at each layer, and what changes when one head is removed?',
  spectrum: 'How much of the state sits in directions the output barely reads?',
};
const writeName = (i) => (i === 0 ? 'Embedding' : `${i % 2 ? 'Attention' : 'MLP'}, layer ${Math.floor((i - 1) / 2)}`);

export function renderLedger(D, store) {
  const s = store.get();
  const el = $('ledger');
  $('ledger-line').textContent = LINES[s.tab];
  if (s.tab === 'lens') return renderLens(D, store, el);
  if (s.tab === 'spectrum') return renderSpectrum(D, store, el);
  const L = store.layerCount();
  if (s.model === 'me5-small') {
    const p = D.models[s.model].postnorm, raw = encoderRawSurvival(D);
    const series = s.encoderSplit
      ? [{ name: 'Attention, after normalising', color: SERIES.blue, values: p.per_layer.true_attn_surv }, { name: 'Normalising alone', color: SERIES.orange, values: p.per_layer.ln1_shrink_surv }, { name: 'Attention, swapped prompt', color: SERIES.control, values: p.per_layer.true_attn_surv_sw, dash: true }]
      : [{ name: 'Raw attention write', color: SERIES.blue, values: rawEncoder(D, 'survival') }, { name: 'Raw, swapped prompt', color: SERIES.control, values: rawEncoder(D, 'survival_swapped'), dash: true }];
    el.innerHTML = seg('Encoder view', 'encoderSplit', s.encoderSplit, [[false, 'Raw'], [true, 'Normalising split out']]) + legend(series) + chart('led', 'Survival of attention writes')
      + `<div class="stats">${stat('Raw median', signed(raw.own, 2))}${stat('Normalising alone', signed(p.median_ln1_shrink_surv, 2))}${stat('Attention itself', signed(p.median_true_attn_postln_surv, 2))}${stat('MLP itself', signed(p.median_true_mlp_postln_surv, 2))}${stat('MLP, swapped prompt', signed(p.median_true_mlp_postln_surv_sw, 2))}</div>`
      + note('Raw attention writes look erased (below zero). Split out the normalising step and attention survives; normalising did the shrinking.');
    layerChart($('led'), { label: 'Survival of attention writes', count: L, series, marker: s.layer, zero: true, onPick: pick(store) });
    return;
  }
  if (isBig(s.model)) {
    const q = D.models[s.model].suites[s.suite].layers;
    const series = [{ name: 'Attention', color: SERIES.blue, values: q.attn_survival }, { name: 'MLP', color: SERIES.orange, values: q.mlp_survival }, { name: 'MLP, swapped prompt', color: SERIES.control, values: q.mlp_survival_swapped, dash: true }];
    el.innerHTML = legend(series) + chart('led', 'Survival of each layer’s writes (1 = kept as written, above 1 = reinforced)');
    layerChart($('led'), { label: 'Write survival by layer', count: L, series, marker: s.layer, zero: true, ref: { value: 1, name: 'Kept as written' }, height: 230, onPick: pick(store) });
    return;
  }
  if (s.model !== FLOW_MODEL) { el.innerHTML = note(`The write ledger was not captured for ${modelName(s.model)}.`) + `<div><button data-set="model:${FLOW_MODEL}">Show ${modelName(FLOW_MODEL)}</button></div>`; return; }
  const scene = store.scene();
  if (!scene.paths) { el.innerHTML = note('The ledger was captured for the 16-word sentence, not for this prompt.') + '<div><button data-set="scene:sentence">Show the 16-word sentence</button></div>'; return; }
  const F = D.flow, n = F.n, t = s.token;
  el.innerHTML = `<h3>“${esc(word(scene.tokens[t]))}”: do any two writes reinforce or cancel?</h3><canvas class="map" id="gram" role="img" aria-label="Cosine between every pair of writes"></canvas>
    <div class="scale"><span>−1 cancels</span><i style="background:${gradient(iceAmber)}"></i><span>+1 reinforces</span></div><div class="stats" id="gram-read"></div>`;
  const canvas = $('gram');
  const size = Math.min(420, Math.max(240, el.clientWidth));
  const c = fitCanvas(canvas, size, size);
  const k = size / n;
  const cos = (i, j) => (i === j ? 1 : F.cos[(t * n + i) * n + j]);
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { c.fillStyle = css(iceAmber(0.5 + 0.5 * Math.sign(cos(i, j)) * Math.sqrt(Math.abs(cos(i, j))))); c.fillRect(j * k, i * k, k + 0.4, k + 0.4); }
  c.strokeStyle = '#fff';
  c.lineWidth = 1.5;
  const a = 2 * s.layer + 1;
  c.strokeRect(0.75, a * k, size - 1.5, 2 * k);
  c.strokeRect(a * k, 0.75, 2 * k, size - 1.5);
  const cell = (e) => { const r = canvas.getBoundingClientRect(); return [e.clientY - r.top, e.clientX - r.left].map((v) => Math.min(n - 1, Math.max(0, Math.floor(v / k)))); };
  canvas.onpointermove = (e) => { const [i, j] = cell(e); tip.show(tipRows(`${writeName(i)} × ${writeName(j)}`, [['Cosine', signed(cos(i, j), 2)]]), e); };
  canvas.onpointerleave = tip.hide;
  canvas.onclick = (e) => { const j = cell(e)[1]; if (j) store.set({ layer: Math.floor((j - 1) / 2) }); };
  $('gram-read').innerHTML = `<p>Layer ${s.layer}: how much of each write is in the final state, over all 16 words. 1 is kept as written, above 1 is reinforced by later layers, below 0 is reversed.</p>`
    + stat('Attention', signed(F.survival[a], 2)) + stat('Attention, swapped', signed(F.survivalNull[a], 2)) + stat('MLP', signed(F.survival[a + 1], 2)) + stat('MLP, swapped', signed(F.survivalNull[a + 1], 2))
    + '<p class="note">Colours use a square-root scale so that weak overlaps stay visible.</p>';
}
const rawEncoder = (D, key) => {
  const r = D.models['me5-small'].raw_ledger;
  const rows = r[key].filter((_, i) => r.condition[i] === 'natural');
  return Array.from({ length: 12 }, (_, l) => rows.reduce((a, x) => a + x[2 * l + 1], 0) / rows.length);
};

function renderLens(D, store, el) {
  const s = store.get();
  const scene = store.scene();
  if (s.model !== FLOW_MODEL || !scene.replay) {
    el.innerHTML = note(`Head removal was captured for three short prompts in ${modelName(FLOW_MODEL)}.`)
      + `<div class="bar">${[['france', 'France'], ['algebra', 'Algebra'], ['horse', 'Horse']].map(([id, n]) => `<button data-story-set='${JSON.stringify({ model: FLOW_MODEL, scene: id })}'>${n}</button>`).join('')}</div>`;
    return;
  }
  const r = scene.replay, R = r.layers, [cl, ch] = r.ablation;
  const L = R.top.length, from = s.lensRange === 'late' ? Math.min(cl - 2, 22) : 0;
  const name = (i) => word(r.text[i]);
  const rows = [];
  for (let l = from; l < L; l++) {
    const lost = R.altTop[l][0] !== R.top[l][0][0];
    rows.push(`<tr data-layer="${l}" class="${l === s.layer ? 'on' : ''}"><td>${l}</td><td>${esc(name(R.top[l][0][0]))} ${pct(R.prob[l][0][0], 0)}</td>${s.knock ? `<td class="${lost ? 'lost' : ''}">${l < cl ? '' : esc(name(R.altTop[l][0]))}</td>` : ''}<td>${R.top[l][0].slice(1, 4).map((i, k) => `${esc(name(i))} ${pct(R.prob[l][0][k + 1], 0)}`).join(', ')}</td></tr>`);
  }
  el.innerHTML = `<p>“${esc(r.prompt)} …”</p><div class="bar"><label class="check"><input type="checkbox" data-key="knock" ${s.knock ? 'checked' : ''}> Show with layer ${cl}, head ${ch} removed</label>${seg('Layers shown', 'lensRange', s.lensRange, [['late', 'Late layers'], ['all', 'All']])}<button id="lens-table">All values</button></div>
    <div class="scroll"><table><thead><tr><th>Layer</th><th>Best guess</th>${s.knock ? '<th>With head removed</th>' : ''}<th>Runners-up</th></tr></thead><tbody>${rows.join('')}</tbody></table></div>${chart('gain', 'MLP reaction to what attention just wrote')}
    ${note('Below zero, the MLP pushes against attention. The runners-up are from the intact model.')}`;
  const gain = R.gain.map((g) => g[0][0]);
  layerChart($('gain'), { label: 'MLP reaction gain', count: L, height: 130, zero: true, marker: s.layer, onPick: pick(store), series: [{ name: 'Reaction gain', color: SERIES.orange, values: gain, kind: 'bar', colorAt: (v) => (v >= 0 ? SERIES.orange : SERIES.blue) }], fmt: (v) => signed(v, 2) });
  $('lens-table').onclick = () => openTable(`Layer by layer: “${r.prompt}”`, ['Layer', 'Top five words', 'With head removed', 'Size of the change', 'State size', 'Reaction gain'],
    R.top.map((x, l) => [l, x[0].map((i, k) => `${name(i)} ${pct(R.prob[l][0][k])}`).join(', '), name(R.altTop[l][0]), num(R.deltaNorm[l][0]), num(R.residual[l][0]), signed(gain[l])]));
}

const BANDS = [['top_band', 'Read most', SERIES.orange], ['mid_band', 'Middle', SERIES.control], ['bot_band', 'Read least', SERIES.blue]];
function renderSpectrum(D, store, el) {
  const s = store.get();
  const get = (id) => D.models[id].spectrum ?? D.models[id].suites[s.suite].spectrum;
  const sp = get(s.model), b = sp.bands;
  el.innerHTML = `<h3>Where the final state’s energy sits</h3>${legend(BANDS.map(([, n, c]) => ({ name: n, color: c, kind: 'bar' })))}`
    + MODELS.map(({ id, name }) => `<div class="split-row ${id === s.model ? 'on' : ''}"><span>${esc(name)}</span>${splitBar(BANDS.map(([k, n, c]) => ({ name: n, v: get(id).bands[k].final_energy_share, color: c })), 18)}</div>`).join('')
    + `<h3>${esc(modelName(s.model))}</h3><div class="stats">${stat('Eight largest channels in the least-read tenth', pct(sp.top8_in_bot10pct_unemb))}${stat('Expected by chance', pct(sp.null_10pct))}${stat('MLP write survival, read most', num(b.top_band.mlp_survival_med, 2))}${stat('MLP write survival, read least', num(b.bot_band.mlp_survival_med, 2))}</div>`
    + note(`Directions are ordered by how strongly the output layer reads them. The most-read and least-read groups hold ${b.top_band.k_dims} directions each, the middle ${b.mid_band.k_dims}.`);
}

// ---------- tuning and ablation ----------
const SHIFTS = {
  attn: ['Attention survival', 'delta_attn_survival', null], mlp: ['MLP survival', 'delta_mlp_survival', null],
  spread: ['Spread', 'delta_content_lateral', 'cone_layers'], curvature: ['Curvature', 'delta_plaq_content_tot', 'plaq_layers'],
  weights: ['Weights', null, null],
};
export function renderTuning(D, store) {
  const s = store.get();
  const el = $('tuning'), controls = $('tuning-controls');
  if (s.study === 'tuning') {
    $('tuning-line').textContent = 'What did instruction tuning change in Qwen2.5-1.5B, and when does it show?';
    controls.innerHTML = seg('Prompts', 'suite', s.suite, [['prose', 'Prose'], ['instruct', 'Instructions']]) + seg('Change in', 'shift', s.shift, Object.entries(SHIFTS).map(([k, v]) => [k, v[0]]));
    const [name, key, at] = SHIFTS[s.shift];
    const read = (suite) => {
      if (!key) return D.tuning.layer_total_rel_frob;
      const p = D.tuning.live[suite].per_layer_shifts;
      if (!at) return p[key];
      const out = Array(28).fill(null);
      p[at].forEach((l, i) => { out[l] = p[key][i]; });
      return out;
    };
    const other = s.suite === 'prose' ? 'instruct' : 'prose';
    const label = { prose: 'Prose', instruct: 'Instructions' };
    const now = read(s.suite);
    const series = key ? [{ name: label[s.suite], color: SERIES.orange, values: now }, { name: label[other], color: SERIES.control, values: read(other), dash: true }] : [{ name: 'Relative weight change', color: SERIES.orange, values: now, kind: 'bar' }];
    const t = tuningShift(D, s.suite);
    const c = D.tuning.components;
    const share = (test) => Object.entries(c).filter(([k]) => test(k)).reduce((a, [, v]) => a + v.share_of_total_layer_delta_energy, 0);
    const mlp = share((k) => k.startsWith('mlp')), attn = share((k) => k.startsWith('self_attn')), ln = share((k) => k.includes('layernorm'));
    const enrich = Object.values(c).map((v) => v.median_subspace_enrichment_k16).filter((v) => v !== undefined);
    const norms = ['input_layernorm.weight', 'post_attention_layernorm.weight'].map((k) => c[k].median_rel_frob);
    el.innerHTML = legend(series) + chart('tune', `${name}: Instruct minus Base`.replace('Weights: Instruct minus Base', 'Size of the weight change')) + note('The shaded band marks layers 15 to 20.')
      + (key && !at ? `<div class="stats">${stat('Layers 15–20, prose', signed(meanOver(read('prose'), 15, 20), 2))}${stat('Layers 15–20, instructions', signed(meanOver(read('instruct'), 15, 20), 2))}</div>` : '')
      + `<h3>Typical layer (median over all layers), ${label[s.suite].toLowerCase()}</h3><div class="stats">${stat('Spread', signedPct(t.spread))}${stat('Curvature', signedPct(t.curvature))}${stat('Attention survival', signed(t.attn, 3))}${stat('MLP survival', signed(t.mlp, 3))}</div>`
      + `<h3>Where the weights moved</h3>${splitBar([{ name: 'MLP', v: mlp, color: SERIES.orange }, { name: 'Attention', v: attn, color: SERIES.blue }, { name: 'Normalising', v: ln, color: SERIES.aqua }])}${legend([{ name: 'MLP', color: SERIES.orange, kind: 'bar' }, { name: 'Attention', color: SERIES.blue, kind: 'bar' }])}`
      + `<div class="stats">${stat('Word embeddings moved', pct(D.tuning.embed.rel_frob, 2))}${stat('Normalising moved', pct(Math.max(...norms), 2))}${stat('Overlap with Base’s main directions, vs chance', `${num(Math.min(...enrich), 2)}–${num(Math.max(...enrich), 2)}×`)}</div>`;
    layerChart($('tune'), { label: `${name}, Instruct minus Base`, count: 28, series, marker: s.layer, zero: true, band: [15, 20], onPick: pick(store), fmt: key ? (v) => signed(v, 4) : (v) => pct(v, 2), tick: key ? undefined : (v) => pct(v, 1) });
    return;
  }
  if (s.study === 'parallel') {
    $('tuning-line').textContent = 'Which layers can run attention and MLP at the same time without changing the output?';
    const m = D.parallel[s.studyModel];
    const sizes = Object.keys(m.arms);
    const k = sizes.includes(s.studySize) ? s.studySize : sizes[0];
    const prot = s.protect ? 'bos_protected' : 'bos_unprotected';
    controls.innerHTML = seg('Model', 'studyModel', s.studyModel, Object.keys(D.parallel).map((id) => [id, modelName(id)])) + seg('Layers', 'studySize', k, sizes.map((x) => [x, `${x} layers`]))
      + `<label class="check"><input type="checkbox" data-key="protect" ${s.protect ? 'checked' : ''}> Protect the first word</label>`;
    const a = m.arms[k][prot], dm = a.depth_matched_safe_vs_low_xkl, e = m.endpoints, w = parallelWins(D, prot);
    const row = (name, x, color) => ({ name, dots: [{ v: x.mean_kl, color, label: 'Divergence', more: [['Same top word', pct(x.mean_top1, 0)], ['Layers', x.layers.join(', ')]] }] });
    el.innerHTML = `<h3>Layer 1 alone, run in parallel</h3><div class="stats">${stat('Divergence', num(e.only_L1[prot].mean_kl))}${stat('Same top word', pct(e.only_L1[prot].mean_top1, 0))}${stat('Rescue from protection', `${num(e.only_L1.bos_unprotected.mean_kl / e.only_L1.bos_protected.mean_kl, 2)}×`)}${stat('Last layer alone', num(e.only_Llast[prot].mean_kl))}</div>`
      + chart('par', `${k} layers in parallel: how far the output drifts`)
      + `<div class="stats">${stat('This choice beats matched controls', `${dm.ref_beats_kl_count} of ${dm.n_sets}`)}${stat('Both models and sizes', `${w.wins} of ${w.total}`)}</div>`
      + note(`Measured on ${m.n_test} test prompts. Lower is better. The chosen sets leave out the first and last layers, so protection hardly affects them. Nothing here has been retrained, and speed was not measured.`);
    dotRows($('par'), { label: 'Divergence by layer choice', axis: 'Divergence from the original output (KL)', zero: true, left: 150, rows: [row('Chosen set', a.low_xkl_safe, SERIES.blue), { name: 'Matched-depth controls', dots: [], soft: dm.set_kl }, row('Latest layers', a.late_safe, SERIES.aqua), row('Highest order error', a.high_all, SERIES.orange)] });
    return;
  }
  $('tuning-line').textContent = 'Can some layers of the diffusion model stop reading backward?';
  const k = ['7', '14', '21'].includes(s.studySize) ? s.studySize : '7';
  controls.innerHTML = seg('Layers cut', 'studySize', k, [['7', '7 layers'], ['14', '14 layers'], ['21', '21 layers']]);
  const w = cutWins(D, k);
  const rows = Object.entries(D.diffusion.cut).map(([p, x]) => {
    const y = x[k];
    return { name: `${pct(D.diffusion.mask[p].p_mask, 0)} of words hidden`, dots: [{ v: y.low_backward.all_kl, color: SERIES.blue, label: 'Chosen backward cut', more: [['Beats controls', `${y.depth_matched_backward.low_beats_all_kl_count} of ${y.depth_matched_backward.n_sets}`]] }, { v: y.depth_matched_backward.median_all_kl, color: SERIES.control, label: 'Matched-depth control, median' }, { v: y.same_low_layers_forward_cut.all_kl, color: SERIES.orange, label: 'Forward cut, same layers' }] };
  });
  const g = D.diffusion.cut.p25[k].low_backward;
  el.innerHTML = legend([{ name: 'Chosen backward cut', color: SERIES.blue, kind: 'bar' }, { name: 'Matched-depth controls', color: SERIES.control, kind: 'bar' }, { name: 'Forward cut', color: SERIES.orange, kind: 'bar' }]) + '<div id="cut"></div>'
    + `<div class="stats">${stat('Beats matched controls', `${w.wins} of ${w.total}`)}${stat('Hidden-word accuracy, 25% hidden', `${pct(g.masked_gt_acc_base, 0)} → ${pct(g.masked_gt_acc_cut, 0)}`)}</div>`
    + note(k === '21' ? 'This size failed: the chosen layers do little better than chance against matched controls. The idea was dropped at 21 layers.' : 'The choice of layers clearly matters, but the cut still costs accuracy, so it is not a drop-in change.');
  dotRows($('cut'), { label: 'Divergence after cutting', rows, axis: 'Divergence from the original output (KL)', zero: true, left: 150 });
}
