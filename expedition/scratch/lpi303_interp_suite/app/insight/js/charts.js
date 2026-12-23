// Colour scales, number formats, tooltips and the small set of chart forms the panel uses.

export const INK = { text: '#e6ebf0', soft: '#a3b0bd', faint: '#7f8d9b', line: '#27303b', base: '#3b4754', panel: '#10151b' };
export const SERIES = { blue: '#338ced', orange: '#e76624', aqua: '#00a888', control: '#8895a3' };

const VIRIDIS = ['#440154', '#472d7b', '#3b528b', '#2c728e', '#21918c', '#28ae80', '#5ec962', '#addc30', '#fde725'];
const CIVIDIS = ['#00224e', '#123570', '#3b496c', '#575d6d', '#707173', '#8a8678', '#a59c74', '#c3b369', '#e1cc55', '#fee838'];
const ICE_AMBER = ['#a9dcff', '#6fb8ea', '#3f86b8', '#2b5877', '#262e38', '#6d4a1f', '#ad7122', '#e79c34', '#ffd084'];
const parse = (h) => [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16));
const ramp = (hexes) => {
  const stops = hexes.map(parse);
  return (t) => {
    const x = Math.min(1, Math.max(0, t)) * (stops.length - 1);
    const i = Math.min(stops.length - 2, Math.floor(x));
    return stops[i].map((a, k) => a + (stops[i + 1][k] - a) * (x - i));
  };
};
export const viridis = ramp(VIRIDIS);
export const cividis = ramp(CIVIDIS);
export const iceAmber = ramp(ICE_AMBER); // 0 = ice, 0.5 = neutral, 1 = amber
export const css = ([r, g, b], a = 1) => `rgba(${r | 0},${g | 0},${b | 0},${a})`;
export const gradient = (scale) => `linear-gradient(90deg,${Array.from({ length: 11 }, (_, i) => css(scale(i / 10))).join(',')})`;

export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
/** A token as readable text. A leading space is dropped, and whitespace tokens get a name. */
export const word = (t) => {
  if (t === '') return '(empty)';
  if (/^\n+$/.test(t)) return '(new line)';
  return t.trim() === '' ? '(space)' : t.trim();
};
export function num(v, digits = 3) {
  if (v === null || v === undefined || !Number.isFinite(v)) return 'not measured';
  const a = Math.abs(v);
  if (a >= 1000) return v.toLocaleString('en-US', { maximumFractionDigits: 0 }).replace('-', '−');
  if (a > 0 && a < 10 ** -digits) return v.toExponential(1).replace('-', '−');
  return v.toFixed(a >= 100 ? 0 : a >= 10 ? Math.min(1, digits) : digits).replace('-', '−');
}
export const signed = (v, d = 3) => (v > 0 ? '+' : '') + num(v, d);
export const pct = (v, d = 1) => (v === null ? 'not measured' : `${(v * 100).toFixed(d)}%`.replace('-', '−'));
export const signedPct = (v, d = 1) => (v > 0 ? '+' : '') + pct(v, d);

// ---------- tooltip ----------
let tipEl;
export const tip = {
  show(html, e) {
    tipEl ??= document.getElementById('tip');
    tipEl.innerHTML = html;
    tipEl.hidden = false;
    const { width: w, height: h } = tipEl.getBoundingClientRect();
    const x = e.clientX + 14 + w > innerWidth ? e.clientX - w - 14 : e.clientX + 14;
    const y = e.clientY + 14 + h > innerHeight ? e.clientY - h - 14 : e.clientY + 14;
    tipEl.style.transform = `translate(${Math.max(4, x)}px,${Math.max(4, y)}px)`;
  },
  hide() { if (tipEl) tipEl.hidden = true; },
};
export const tipRows = (title, rows) =>
  `<b>${esc(title)}</b><dl>${rows.map(([k, v]) => `<dt>${esc(k)}</dt><dd>${esc(v)}</dd>`).join('')}</dl>`;

// ---------- data table dialog ----------
export function openTable(title, head, rows) {
  const d = document.getElementById('table-dialog');
  d.querySelector('h2').textContent = title;
  d.querySelector('.table-wrap').innerHTML =
    `<table><thead><tr>${head.map((h) => `<th scope="col">${esc(h)}</th>`).join('')}</tr></thead><tbody>${rows
      .map((r) => `<tr>${r.map((c) => `<td>${esc(c)}</td>`).join('')}</tr>`).join('')}</tbody></table>`;
  d.showModal();
}

// ---------- shared bits ----------
function niceTicks(lo, hi, count = 4) {
  const span = hi - lo || 1;
  const raw = span / count;
  const mag = 10 ** Math.floor(Math.log10(raw));
  const step = [1, 2, 2.5, 5, 10].map((m) => m * mag).find((s) => span / s <= count) ?? 10 * mag;
  const out = [];
  for (let v = Math.ceil(lo / step - 1e-9) * step; v <= hi + step * 1e-6; v += step) out.push(Math.abs(v) < step * 1e-6 ? 0 : v);
  return out;
}
const tickText = (v) => {
  const a = Math.abs(v);
  return (a >= 1000 ? v.toLocaleString('en-US') : String(+v.toPrecision(3))).replace('-', '−');
};

/** Fit a canvas to its CSS box at device resolution and return a context in CSS pixels. */
export function fitCanvas(canvas, w, h) {
  const dpr = Math.min(2, devicePixelRatio || 1);
  canvas.width = Math.round(w * dpr);
  canvas.height = Math.round(h * dpr);
  canvas.style.width = `${w}px`;
  canvas.style.height = `${h}px`;
  const ctx = canvas.getContext('2d');
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, w, h);
  return ctx;
}

/**
 * Per-layer chart. series: [{ name, color, values, kind: 'line' | 'bar' | 'dots', dash, soft }].
 * Click picks a layer. The vertical hairline marks the layer selected across the panel.
 */
export function layerChart(el, o) {
  const W = Math.max(260, el.clientWidth);
  const H = o.height ?? 170;
  const m = { l: 44, r: 12, t: 10, b: 32 };
  const n = o.count;
  const vals = o.series.flatMap((s) => s.values).filter((v) => v !== null && Number.isFinite(v));
  if (o.ref) vals.push(o.ref.value);
  if (o.zero) vals.push(0);
  let [lo, hi] = o.domain ?? [Math.min(...vals), Math.max(...vals)];
  if (!o.domain) {
    const pad = (hi - lo) * 0.07 || 0.1;
    if (lo !== 0) lo -= pad;
    if (hi !== 0) hi += pad;
  }
  const slot = (W - m.l - m.r) / n;
  const x = (i) => m.l + slot * (i + 0.5);
  const y = (v) => m.t + (H - m.t - m.b) * (1 - (Math.min(hi, Math.max(lo, v)) - lo) / (hi - lo));
  const parts = [];
  if (o.band) {
    const [a, b] = o.band;
    parts.push(`<rect x="${x(a) - slot / 2}" y="${m.t}" width="${slot * (b - a + 1)}" height="${H - m.t - m.b}" class="band"/>`);
  }
  for (const v of niceTicks(lo, hi)) {
    parts.push(`<line x1="${m.l}" x2="${W - m.r}" y1="${y(v)}" y2="${y(v)}" class="${v === 0 ? 'base' : 'grid'}"/>`,
      `<text x="${m.l - 6}" y="${y(v) + 3.5}" class="tick end">${o.tick ? o.tick(v) : tickText(v)}</text>`);
  }
  const every = n > 26 ? 4 : n > 14 ? 3 : 1;
  for (let i = 0; i < n; i += every) parts.push(`<text x="${x(i)}" y="${H - 17}" class="tick mid">${i}</text>`);
  parts.push(`<text x="${m.l + (W - m.l - m.r) / 2}" y="${H - 3}" class="tick mid">Layer</text>`);
  if (o.marker !== undefined && o.marker !== null) parts.push(`<line x1="${x(o.marker)}" x2="${x(o.marker)}" y1="${m.t}" y2="${H - m.b}" class="cursor"/>`);
  if (o.ref) parts.push(`<line x1="${m.l}" x2="${W - m.r}" y1="${y(o.ref.value)}" y2="${y(o.ref.value)}" class="ref"/>`);
  for (const s of o.series) {
    const pts = s.values.map((v, i) => (v === null || !Number.isFinite(v) ? null : [x(i), y(v), i]));
    const op = s.soft ? 0.45 : 1;
    if (s.kind === 'bar') {
      const bw = Math.min(16, slot - 2);
      const base = y(Math.max(lo, Math.min(hi, 0)));
      for (const p of pts) if (p) parts.push(`<rect x="${p[0] - bw / 2}" y="${Math.min(p[1], base)}" width="${bw}" height="${Math.max(1, Math.abs(p[1] - base))}" rx="1.5" fill="${s.colorAt ? s.colorAt(s.values[p[2]]) : s.color}" opacity="${op}"/>`);
      continue;
    }
    const have = pts.filter(Boolean); // gaps between measured layers are bridged; dots mark the measurements
    const path = have.map((p, i) => `${i ? 'L' : 'M'}${p[0].toFixed(1)} ${p[1].toFixed(1)}`).join('');
    parts.push(`<path d="${path}" fill="none" stroke="${s.color}" stroke-width="${s.dash ? 1.5 : 2}" stroke-linejoin="round" ${s.dash ? 'stroke-dasharray="5 4"' : ''} opacity="${op}"/>`);
    if (have.length < n - 1) for (const p of have) parts.push(`<circle cx="${p[0]}" cy="${p[1]}" r="3" fill="${s.color}" opacity="${op}"/>`);
    const sel = pts[o.marker];
    if (sel) parts.push(`<circle cx="${sel[0]}" cy="${sel[1]}" r="4.5" fill="${s.color}" stroke="${INK.panel}" stroke-width="2"/>`);
  }
  el.innerHTML = `<svg width="${W}" height="${H}" role="img" aria-label="${esc(o.label)}">${parts.join('')}<rect class="hit" x="${m.l}" y="0" width="${W - m.l - m.r}" height="${H}"/></svg>`;
  const at = (e) => Math.min(n - 1, Math.max(0, Math.floor((e.clientX - el.firstChild.getBoundingClientRect().left - m.l) / slot)));
  const hit = el.querySelector('.hit');
  const fmt = o.fmt ?? num;
  hit.onpointermove = (e) => {
    const i = at(e);
    tip.show(tipRows(`Layer ${i}`, [...o.series.map((s) => [s.name, s.values[i] === null || s.values[i] === undefined ? 'not measured' : fmt(s.values[i])]), ...(o.ref ? [[o.ref.name, fmt(o.ref.value)]] : [])]), e);
  };
  hit.onpointerleave = tip.hide;
  if (o.onPick) hit.onclick = (e) => o.onPick(at(e));
}

export const legend = (items) =>
  `<div class="legend">${items.map((s) => `<span><i class="${s.dash ? 'dash' : s.kind === 'bar' ? 'box' : ''}" style="--c:${s.color}"></i>${esc(s.name)}</span>`).join('')}</div>`;

/** Horizontal strip of dots on one shared axis. rows: [{ name, dots: [{ v, color, label, big }], soft: [v…] }] */
export function dotRows(el, o) {
  const W = Math.max(260, el.clientWidth);
  const rowH = o.rowHeight ?? 34;
  const m = { l: o.left ?? 150, r: 16, t: 6, b: 34 };
  const H = m.t + m.b + rowH * o.rows.length;
  const vals = o.rows.flatMap((r) => [...r.dots.map((d) => d.v), ...(r.soft ?? [])]).concat(o.zero ? [0] : [], o.ref ? [o.ref.value] : []);
  let [lo, hi] = o.domain ?? [Math.min(...vals), Math.max(...vals)];
  const pad = (hi - lo) * 0.06;
  if (lo !== 0) lo -= pad;
  hi += pad;
  const x = (v) => m.l + ((v - lo) / (hi - lo)) * (W - m.l - m.r);
  const parts = [];
  for (const v of niceTicks(lo, hi, 5)) parts.push(`<line x1="${x(v)}" x2="${x(v)}" y1="${m.t}" y2="${H - m.b}" class="${v === 0 ? 'base' : 'grid'}"/><text x="${x(v)}" y="${H - 19}" class="tick mid">${tickText(v)}</text>`);
  parts.push(`<text x="${(m.l + W - m.r) / 2}" y="${H - 4}" class="tick mid">${esc(o.axis)}</text>`);
  if (o.ref) parts.push(`<line x1="${x(o.ref.value)}" x2="${x(o.ref.value)}" y1="${m.t}" y2="${H - m.b}" class="ref"/>`);
  o.rows.forEach((r, k) => {
    const cy = m.t + rowH * (k + 0.5);
    parts.push(`<text x="${m.l - 10}" y="${cy + 4}" class="row-label end">${esc(r.name)}</text>`);
    if (r.link) parts.push(`<line x1="${x(r.dots[0].v)}" x2="${x(r.dots.at(-1).v)}" y1="${cy}" y2="${cy}" stroke="${INK.base}" stroke-width="2"/>`);
    for (const v of r.soft ?? []) parts.push(`<circle cx="${x(v)}" cy="${cy}" r="4" fill="${SERIES.control}" opacity="0.4"/>`);
    for (const d of r.dots) parts.push(`<circle cx="${x(d.v)}" cy="${cy + (d.dy ?? 0)}" r="${d.dy ? 4.5 : 5.5}" fill="${d.color}" stroke="${INK.panel}" stroke-width="2" data-t="${esc(tipRows(r.name, [[d.label, num(d.v)], ...(d.more ?? [])]))}"/>`);
  });
  el.innerHTML = `<svg width="${W}" height="${H}" role="img" aria-label="${esc(o.label)}">${parts.join('')}</svg>`;
  el.onpointermove = (e) => (e.target.dataset.t ? tip.show(e.target.dataset.t, e) : tip.hide());
  el.onpointerleave = tip.hide;
}

/** One whole split into parts. parts: [{ name, v, color }] */
export function splitBar(parts, height = 22) {
  const total = parts.reduce((s, p) => s + p.v, 0);
  return `<div class="split" style="height:${height}px">${parts.map((p) => {
    const share = p.v / total;
    return `<span style="flex:${share};background:${p.color}" title="${esc(p.name)}: ${pct(share)}">${share > 0.11 ? pct(share, 0) : ''}</span>`;
  }).join('')}</div>`;
}
