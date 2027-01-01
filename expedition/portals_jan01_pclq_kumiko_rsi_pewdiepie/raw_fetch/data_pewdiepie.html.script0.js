
// Per benchmark: stock = base in stock OpenClaw harness (null = run pending), ours = base in our harness, ajax = Ajax in our harness.
const BENCH = [
  { name: "GAIA", metric: "accuracy", stock: 26.2, ours: 39.7, ajax: 54.7, note: "" },
  { name: "BrowseComp", metric: "accuracy", stock: 8.0, ours: 13.0, ajax: 31.0, note: "" },
  { name: "WideSearch", metric: "item F1", stock: 32.3, ours: 44.3, ajax: 51.3, note: "" }
];
const SHADE = { stock: "#d9d6cc", harness: "#8b8e8a", train: "#16191b" };
function drawGain() {
  const box = document.getElementById("gainChart"), tip = document.getElementById("gainTip");
  const old = box.querySelector("svg"); if (old) old.remove();
  const W = Math.max(280, box.clientWidth), H = 300, padL = 34, padB = 52, padT = 26, max = 60;
  const plotH = H - padB - padT, y = v => padT + plotH - (v / max) * plotH;
  const NS = "http://www.w3.org/2000/svg";
  const svg = document.createElementNS(NS, "svg"); svg.setAttribute("viewBox", "0 0 " + W + " " + H); svg.setAttribute("height", H);
  const el = (n, a) => { const e = document.createElementNS(NS, n); for (const k in a) e.setAttribute(k, a[k]); return e; };
  const txt = (s, a) => { const t = el("text", Object.assign({ "font-size": 14, fill: "#686a66" }, a)); t.textContent = s; svg.appendChild(t); return t; };
  [0, 20, 40, 60].forEach(t => {
    svg.appendChild(el("line", { x1: padL, x2: W, y1: y(t), y2: y(t), stroke: t ? "#e6e3da" : "#b9b6ac", "stroke-width": 1 }));
    txt(t, { x: padL - 8, y: y(t) + 5, "text-anchor": "end" });
  });
  const colW = (W - padL) / BENCH.length, bw = Math.min(70, colW * 0.36);
  const fmt = v => (Math.round(v * 10) / 10).toFixed(1);
  BENCH.forEach((b, i) => {
    const cx = padL + colW * (i + 0.5), x0 = cx - bw / 2;
    const segs = [];
    if (b.stock == null) segs.push({ from: 0, to: b.ours, kind: "pending", tip: b.name + ": base in the Odysseus harness " + fmt(b.ours) + " — stock-harness run in progress" });
    else {
      segs.push({ from: 0, to: b.stock, kind: "stock", tip: b.name + ": base, stock harness " + fmt(b.stock) });
      segs.push({ from: b.stock, to: b.ours, kind: "harness", tip: b.name + ": Odysseus harness " + (b.ours >= b.stock ? "+" : "") + fmt(b.ours - b.stock) + " (" + fmt(b.stock) + " → " + fmt(b.ours) + ")" });
    }
    segs.push({ from: b.ours, to: b.ajax, kind: "train", tip: b.name + ": training " + (b.ajax >= b.ours ? "+" : "") + (Math.abs(b.ajax - b.ours) < 0.1 ? (b.ajax - b.ours).toFixed(2) : fmt(b.ajax - b.ours)) + " (" + fmt(b.ours) + " → " + fmt(b.ajax) + ")" + b.note });
    segs.forEach((s, k) => {
      const lo = Math.min(s.from, s.to), hi = Math.max(s.from, s.to);
      const yTop = y(hi) + (k < segs.length - 1 ? 0 : 0), yBot = y(lo) - (k ? 1 : 0), h = Math.max(0, yBot - yTop - (k < segs.length - 1 ? 1 : 0));
      const neg = s.to < s.from;
      let shape;
      if (s.kind === "pending") shape = el("rect", { x: x0, y: yTop, width: bw, height: h, fill: "none", stroke: "#8b8e8a", "stroke-width": 1.5, "stroke-dasharray": "4 3" });
      else if (neg) shape = el("rect", { x: x0, y: yTop, width: bw, height: h, fill: "none", stroke: SHADE[s.kind], "stroke-width": 1.5, "stroke-dasharray": "4 3" });
      else if (k === segs.length - 1 && h > 0) { const r = Math.min(4, h); shape = el("path", { d: "M" + x0 + "," + (yTop + h) + "V" + (yTop + r) + "Q" + x0 + "," + yTop + " " + (x0 + r) + "," + yTop + "H" + (x0 + bw - r) + "Q" + (x0 + bw) + "," + yTop + " " + (x0 + bw) + "," + (yTop + r) + "V" + (yTop + h) + "Z", fill: SHADE[s.kind] }); }
      else shape = el("rect", { x: x0, y: yTop, width: bw, height: h, fill: SHADE[s.kind] });
      svg.appendChild(shape);
      const side = false; // side labels collided with the next bar; values sit inside the bars, the legend names the shades
      if (side) {
        const mid = yTop + h / 2;
        const name = { stock: "Base model, stock harness", harness: "Harness + inference", train: "Training", pending: "Base model, Odysseus harness" }[s.kind];
        const val = s.kind === "stock" || s.kind === "pending" ? fmt(s.to) : (s.to >= s.from ? "+" : "") + fmt(s.to - s.from);
        const ly = Math.max(padT + 8, Math.min(mid + 5, H - padB - 4));
        svg.appendChild(el("line", { x1: x0 + bw + 3, x2: x0 + bw + 9, y1: mid, y2: mid, stroke: "#b9b6ac", "stroke-width": 1 }));
        txt(name + " " + val, { x: x0 + bw + 12, y: ly, "text-anchor": "start", "font-size": 13, fill: s.kind === "stock" || s.kind === "pending" ? "#16191b" : "#4b4e4b" });
        if (s.kind === "pending") txt("stock-harness run pending", { x: x0 + bw + 12, y: ly + 16, "text-anchor": "start", "font-size": 12 });
      }
      if (!side && h >= 15 && s.kind !== "pending") txt((s.kind === "stock" ? "" : (s.to >= s.from ? "+" : "")) + fmt(s.to - s.from), { x: cx, y: yTop + h / 2 + 5, "text-anchor": "middle", fill: s.kind === "stock" ? "#16191b" : "#faf9f5", "font-size": 14 });
      if (!side && s.kind === "pending" && h >= 34) txt("pending", { x: cx, y: yTop + h / 2 + 5, "text-anchor": "middle", "font-size": 13 });
      const hit = el("rect", { x: x0 - 8, y: yTop - 2, width: bw + 16, height: Math.max(h, 10) + 4, fill: "transparent", tabindex: 0 });
      hit.setAttribute("aria-label", s.tip);
      const show = () => { tip.textContent = s.tip; tip.style.left = Math.min(Math.max(cx, 150), W - 150) + "px"; tip.style.top = (yTop - 6) + "px"; tip.style.opacity = 1; };
      const hide = () => { tip.style.opacity = 0; };
      hit.addEventListener("mouseenter", show); hit.addEventListener("mouseleave", hide); hit.addEventListener("focus", show); hit.addEventListener("blur", hide);
      svg.appendChild(hit);
    });
    {
      // One bracket framing harness + training together (drawn once the stock-harness base is known)
      if (b.stock != null && W >= 560) {
        const yLo = y(b.stock), yHi = y(Math.max(b.ajax, b.ours)), bx = x0 - 10;
        svg.appendChild(el("path", { d: "M" + (bx + 6) + "," + yLo + "H" + bx + "V" + yHi + "H" + (bx + 6), fill: "none", stroke: "#16191b", "stroke-width": 1.5 }));
        const gain = b.ajax - b.stock;
        txt((gain >= 0 ? "+" : "") + fmt(gain), { x: bx - 6, y: (yLo + yHi) / 2 + 5, "text-anchor": "end", fill: "#16191b", "font-size": 15 });
        txt("harness + training", { x: bx - 6, y: (yLo + yHi) / 2 + 21, "text-anchor": "end", "font-size": 12 });
      }
    }
    txt(fmt(b.ajax) + (b.metric === "accuracy" ? "%" : ""), { x: cx, y: y(Math.max(b.ajax, b.ours)) - 8, "text-anchor": "middle", fill: "#16191b", "font-size": 16 });
    txt(b.name, { x: cx, y: H - padB + 22, "text-anchor": "middle", fill: "#16191b", "font-size": 16 });
    txt(b.metric, { x: cx, y: H - padB + 40, "text-anchor": "middle", "font-size": 13 });
  });
  box.insertBefore(svg, tip);
}
drawGain();
window.addEventListener("resize", drawGain);
