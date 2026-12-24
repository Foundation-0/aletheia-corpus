export const esc = (s) => String(s ?? '').replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
/** One bar per layer, one scale, with the peak named. */
export function ripple(el, v, L, color = '#ffa45c', h = 54) {
  const n = Math.max(1, L), m = Math.max(1e-9, ...v), w = 400 / n, k = v.indexOf(Math.max(...v)), any = m > 1e-6;
  el.innerHTML = `<svg viewBox="0 0 400 ${h + 16}" role="img" aria-label="Value by layer"><line x1="0" x2="400" y1="${h}" y2="${h}" stroke="#3b4754"/>${v.map((x, i) => `<rect x="${i * w + 1}" width="${Math.max(1, w - 2)}" y="${h - (any ? x / m : 0) * (h - 12)}" height="${(any ? x / m : 0) * (h - 12)}" rx="1.5" fill="${color}"><title>Layer ${i}: ${x.toFixed(4)}</title></rect>`).join('')}<text x="0" y="${h + 13}">L0</text><text x="400" y="${h + 13}" text-anchor="end">L${n - 1}</text><text x="200" y="${h + 13}" text-anchor="middle">${any ? `peak ${m.toFixed(3)} at L${k}` : 'no change yet'}</text></svg>`;
}
