// Toxic browser demo: UI glue around the published SDK. The SDK downloads the
// model from the Hub, tokenizes, reads long text in windows and applies the
// shipped thresholds; this file draws the result. Nothing typed here leaves
// the page.
import { Toxic } from "../lib/toxic/index.js";
import { loader } from "../lib/brand/js/mark.js";
import { SAMPLES } from "./samples.js";
import { VERSION } from "./version.js";

// The brand's pixelate effect redraws the message on a canvas and hands back to
// the real text. Canvas text and page text must agree on every glyph position,
// so both run without kerning: the stylesheet turns it off for the message, and
// every 2d context made on this page starts with kerning off too.
// Safari reports a word that starts a soft-wrapped line with two client rects:
// a zero-width caret rect at the end of the line above, then the word itself.
// The pixelate effect merges words into lines by the bounding rect's top, so
// that word lands on the wrong line and the canvas text no longer matches the
// page text. For a range inside one text node, answer with the widest rect.
const boundingRect = Range.prototype.getBoundingClientRect;
Range.prototype.getBoundingClientRect = function () {
  const rects = this.getClientRects();
  if (rects.length > 1 && this.startContainer === this.endContainer && this.startContainer.nodeType === 3) {
    let best = rects[0];
    for (const r of rects) if (r.width > best.width) best = r;
    if (best.width > 0) return best;
  }
  return boundingRect.call(this);
};

const getContext = HTMLCanvasElement.prototype.getContext;
HTMLCanvasElement.prototype.getContext = function (kind, ...rest) {
  const ctx = getContext.call(this, kind, ...rest);
  if (kind === "2d" && ctx && "fontKerning" in ctx) ctx.fontKerning = "none";
  return ctx;
};

const $ = (id) => document.getElementById(id);
const input = $("input"), msg = $("msg"), statusEl = $("status"), readEl = $("read"), aimEl = $("aim"), vhead = $("vhead"), verdictEl = $("verdict");
const chipsEl = $("chips"), resetBtn = $("reset");
$("ver").textContent = VERSION.weights;

const HEADS = ["HATEFUL", "ABUSIVE", "THREAT"];
const WORDS = { HATEFUL: "hateful", ABUSIVE: "abusive", THREAT: "threatening" };
const TARGETS = {
  RACE: "race", RELIGION: "religion", NATIONAL_ETHNIC_ORIGIN: "national or ethnic origin",
  SEXUAL_ORIENTATION: "sexual orientation", GENDER: "gender", DISABILITY: "disability", AGE: "age", OTHER: "other",
};
const list = (xs) => xs.length < 2 ? xs.join("") : xs.length === 2 ? `${xs[0]} and ${xs[1]}` : `${xs.slice(0, -1).join(", ")} and ${xs[xs.length - 1]}`;

let toxic = null, shipped = null, last = null;
const overrides = {};
let seq = 0, timer = null, fxTimer = null;

// --- status --------------------------------------------------------------------
function setStatus(text, { busy = false, error = false, action = null } = {}) {
  statusEl.innerHTML = "";
  statusEl.classList.toggle("is-error", error);
  if (busy) statusEl.insertAdjacentHTML("afterbegin", loader("fill-spiral", "loader--inverse loader--sm"));
  const span = document.createElement("span");
  span.textContent = text;
  statusEl.append(span);
  if (action) {
    const b = document.createElement("button");
    b.type = "button"; b.className = "ctl"; b.textContent = action.label;
    b.addEventListener("click", action.run);
    statusEl.append(b);
  }
}

// --- samples ---------------------------------------------------------------------
for (const s of SAMPLES) {
  const b = document.createElement("button");
  b.type = "button"; b.className = "sample"; b.dataset.id = s.id;
  b.innerHTML = `${s.label}<span class="lang">${s.lang}</span>`;
  b.addEventListener("click", () => { input.value = s.text; markSample(s.id); unpixelate(); classifyNow(); });
  chipsEl.append(b);
}
function markSample(id) { for (const c of chipsEl.children) c.classList.toggle("is-on", c.dataset.id === id); }

// --- gauges: the score as the arc, the threshold as a tick; tap one for its slider ---
const ARC = 201.06;                       // the 240 degree arc's length at r 48
const heads = {};
const tickDeg = (t) => -120 + 240 * t;     // the arc runs from 7 o'clock, through 12, to 5 o'clock
for (const btn of readEl.querySelectorAll(".gauge")) {
  const head = btn.dataset.head, range = btn.querySelector("input"), at = btn.querySelector(".at");
  heads[head] = { btn, range, at, gat: btn.querySelector(".g-at"), n: btn.querySelector(".g-n"), fill: btn.querySelector(".g-fill"), tick: btn.querySelector(".g-tick") };
  btn.addEventListener("click", (e) => {
    if (e.target === range) return;
    const open = btn.getAttribute("aria-expanded") !== "true";
    for (const b of readEl.querySelectorAll(".gauge")) b.setAttribute("aria-expanded", "false");
    btn.setAttribute("aria-expanded", String(open));
    if (open) range.focus();
  });
  range.addEventListener("input", () => {
    overrides[head] = Number(range.value);
    at.textContent = `at ${Number(range.value).toFixed(2)}`;
    heads[head].gat.textContent = `at ${Number(range.value).toFixed(2)}`;
    heads[head].tick.style.transform = `rotate(${tickDeg(Number(range.value))}deg)`;
    btn.classList.add("is-moved");
    resetBtn.hidden = false;
    classifySoon(80);
  });
  range.addEventListener("keydown", (e) => { if (e.key === "Escape") btn.setAttribute("aria-expanded", "false"); });
}
document.addEventListener("pointerdown", (e) => {
  if (!e.target.closest(".gauge")) for (const b of readEl.querySelectorAll(".gauge")) b.setAttribute("aria-expanded", "false");
});
resetBtn.addEventListener("click", () => {
  for (const k of Object.keys(overrides)) delete overrides[k];
  showThresholds(shipped);
  for (const h of HEADS) heads[h].btn.classList.remove("is-moved");
  resetBtn.hidden = true;
  classifyNow();
});
function showThresholds(t) {
  for (const h of HEADS) {
    heads[h].range.value = t[h];
    heads[h].at.textContent = `at ${Number(t[h]).toFixed(2)}`;
    heads[h].gat.textContent = `at ${Number(t[h]).toFixed(2)}`;
    heads[h].tick.style.transform = `rotate(${tickDeg(Number(t[h]))}deg)`;
  }
}

// --- the pixelated message (the brand's pixelate effect, held) ---------------------
function pixelate(text) {
  if (!window.DALEffects) return;
  const el = document.createElement("div");
  el.className = "msg-fx"; el.id = "fx"; el.setAttribute("aria-hidden", "true");
  el.setAttribute("data-effect", "pixelate"); el.setAttribute("data-fx-hold", "");
  el.textContent = text;
  el.addEventListener("pointerdown", () => { unpixelate(); input.focus(); });
  $("fx").replaceWith(el);
  msg.classList.add("is-fx");
  window.DALEffects.boot(msg);
}
function unpixelate() {
  clearTimeout(fxTimer);
  const el = $("fx");
  if (!msg.classList.contains("is-fx") && el.hidden) return;
  const fresh = document.createElement("div");
  fresh.className = "msg-fx"; fresh.id = "fx"; fresh.hidden = true; fresh.setAttribute("aria-hidden", "true");
  el.replaceWith(fresh);
  msg.classList.remove("is-fx");
}

// --- render --------------------------------------------------------------------------
function render(a, ms) {
  last = a;
  for (const h of HEADS) {
    heads[h].n.textContent = a.scores[h].toFixed(2);
    heads[h].fill.style.strokeDashoffset = (ARC * (1 - a.scores[h])).toFixed(2);
    heads[h].btn.classList.toggle("is-on", a.content.includes(h));
  }
  verdictEl.classList.toggle("is-clean", !a.isToxic);
  const cap = (s) => s.charAt(0).toUpperCase() + s.slice(1);
  if (!a.isToxic) {
    vhead.textContent = "Nothing flagged";
    aimEl.textContent = "Every score is under its threshold.";
  } else {
    const fired = a.content.map((k) => WORDS[k]);
    vhead.textContent = cap(fired.length === 3 ? fired.join(", ") : list(fired));
    if (a.content.includes("HATEFUL")) {
      const t = a.targets.map((k) => TARGETS[k] || k.toLowerCase());
      const named = t.length > 3 ? `${t[0]}, ${t[1]} and ${t.length - 2} more` : list(t);
      aimEl.textContent = t.length ? `Aimed at ${named}.` : "No target over its threshold.";
    } else {
      aimEl.textContent = "Targets are read only when hate fires.";
    }
  }
  setStatus(`Ready · ${ms.toFixed(0)}ms`);
  if (!readEl.contains(document.activeElement)) showThresholds(a.thresholds);
  // flagged text pixelates once the writer pauses, the way the mouth is in the photo
  clearTimeout(fxTimer);
  if (a.isToxic) fxTimer = setTimeout(() => pixelate(input.value), 700);
  else unpixelate();
}
function clear() {
  for (const h of HEADS) { heads[h].n.textContent = "–"; heads[h].fill.style.strokeDashoffset = ARC; heads[h].btn.classList.remove("is-on"); }
  verdictEl.classList.remove("is-clean");
  vhead.textContent = ""; aimEl.textContent = "Write, or pick a sample below. Tap a gauge to set its threshold."; last = null;
  setStatus("Ready");
  unpixelate();
}

// --- classify ------------------------------------------------------------------------
async function classifyNow() {
  const text = input.value.trim();
  if (!toxic) return;
  if (!text) { clear(); return; }
  const my = ++seq;
  try {
    const t0 = performance.now();
    const a = await toxic.analyze(text, Object.keys(overrides).length ? { thresholds: { ...overrides } } : undefined);
    const ms = performance.now() - t0;
    if (my !== seq) return;
    render(a, ms);
  } catch (e) {
    if (my !== seq) return;
    console.error(e);
    setStatus(`Could not score this text: ${e && e.message || e}`, { error: true });
  }
}
function classifySoon(delay = 250) { clearTimeout(timer); timer = setTimeout(classifyNow, delay); }
input.addEventListener("input", () => {
  const on = [...chipsEl.children].find((c) => c.classList.contains("is-on"));
  if (on && SAMPLES.find((s) => s.id === on.dataset.id).text !== input.value) markSample(null);
  unpixelate();
  classifySoon();
});
input.addEventListener("focus", unpixelate);

// --- load ----------------------------------------------------------------------------
async function load() {
  setStatus("Loading the model", { busy: true });
  try {
    toxic = await Toxic.load({
      litertWasmDir: new URL("../lib/litert/", import.meta.url).href,
      onProgress: (f) => setStatus(`Downloading ${Math.round(f * 100)}%, once`, { busy: true }),
    });
    const first = await toxic.analyze("ok");   // reads the shipped thresholds, warms the runtime
    shipped = { ...first.thresholds };
    showThresholds(shipped);
    setStatus("Ready");
    if (input.value.trim()) classifyNow();
  } catch (e) {
    console.error(e);
    setStatus("The model did not load", { error: true, action: { label: "Try again", run: load } });
  }
}
if (navigator.connection && navigator.connection.saveData) {
  setStatus("Data saver is on, the model is 100 MB", { action: { label: "Load", run: load } });
} else {
  load();
}
