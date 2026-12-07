// gist demo glue: pick a language sample, show the post, and render the topics
// the on-device model tags it with — each with its confidence. The examples and
// their scores are the real gist v15 output, captured ahead of time so the page
// is instant; in an app the same call runs live on device via the SDK:
//
//   import { Gist } from '@desert-ant-labs/gist';
//   const gist = await Gist.load();
//   await gist.classify(text);  // -> [{ slug, name, score }, ...]

const $ = (id) => document.getElementById(id);
const samplesEl = $('samples');
const postEl = $('post');
const resultEl = $('result');
const statusEl = $('status');

const esc = (s) => s.replace(/[&<>]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));

let examples = [];
let current = -1;

// ── Rendering ───────────────────────────────────────────────────────────────
function render(ex) {
  postEl.textContent = ex.text;
  postEl.setAttribute('lang', ex.code);
  const rows = ex.topics.map((t, i) => {
    const pct = Math.round(t.score * 100);
    return `<div class="topic${i === 0 ? ' top' : ''}">
      <span class="t-name">${esc(t.name)}</span>
      <span class="t-bar"><span class="t-fill" style="width:${pct}%"></span></span>
      <span class="t-score">${(t.score).toFixed(2)}</span>
    </div>`;
  }).join('');
  resultEl.innerHTML = rows;
  statusEl.textContent = `${ex.topics.length} topics · on device · one pass`;
}

function select(i) {
  if (i === current) return;
  current = i;
  samplesEl.querySelectorAll('button').forEach((b, j) => b.classList.toggle('active', j === i));
  render(examples[i]);
}

// ── Boot ──────────────────────────────────────────────────────────────────────
(async function boot() {
  try {
    examples = await (await fetch('examples.json')).json();
  } catch (e) {
    statusEl.textContent = 'Could not load examples.';
    return;
  }
  examples.forEach((ex, i) => {
    const b = document.createElement('button');
    b.textContent = ex.lang;
    b.setAttribute('lang', ex.code);
    b.onclick = () => select(i);
    samplesEl.appendChild(b);
  });
  select(0);   // stays on the first language (English); the user clicks to explore others
})();
