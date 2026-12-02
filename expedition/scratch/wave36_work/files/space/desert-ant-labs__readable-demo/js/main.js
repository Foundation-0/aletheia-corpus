import { applyTags, renderWord, PUNCT_LABELS, PUNCT_BEFORE_LABELS } from "./applier.js";
import { ReadableModel } from "./infer.js";
import { SAMPLES } from "./samples.js";
import { previewBanner, hero, sectionCard, brandFooter } from "../kit/components/shell.js";
import { inputPane, outputPane, controlsRow, runButton, ghostButton, statusLine } from "../kit/components/panes.js";
import { mountSamples } from "../kit/components/samples.js";
import { createSession, fetchJSON } from "../kit/js/session.js";

const MODEL_URL = new URL("../models/model_int8.onnx", import.meta.url);
const TOKENIZER_URL = new URL("../models/tokenizer.json", import.meta.url);
const ORT_URL = new URL("../kit/vendor/onnxruntime-web/", import.meta.url);

const WORD_RE = /[\p{L}\p{N}\p{M}]+(?:(?:['-]|(?<=[\p{N}])[.,](?=[\p{N}]))[\p{L}\p{N}\p{M}]+)*/gu;

const app = document.getElementById("app");

const input = inputPane({ label: "Raw transcript", id: "transcript" });
const out = outputPane({ label: "Formatted", placeholder: "formatted text appears here" });
const statusUI = statusLine();
const runBtn = runButton("Format transcript");

const chipsLabel = document.createElement("span");
chipsLabel.className = "chips-label";
chipsLabel.textContent = "Load sample";
const chips = document.createElement("div");
chips.className = "chips";
input.root.append(controlsRow(chipsLabel, chips), controlsRow(runBtn, statusUI.root));

const editsToggle = document.createElement("input");
editsToggle.type = "checkbox";
const editsSwitch = document.createElement("label");
editsSwitch.className = "switch";
editsSwitch.append(editsToggle, " show edits");
const copyBtn = ghostButton("copy");
copyBtn.hidden = true;
out.actions.append(editsSwitch, copyBtn);

function statBlock(label) {
  const root = document.createElement("div");
  root.className = "stat";
  const num = document.createElement("span");
  num.className = "num";
  num.textContent = "0";
  const caption = document.createElement("span");
  caption.className = "label";
  caption.textContent = label;
  root.append(num, caption);
  return { root, num };
}

const stats = document.createElement("div");
stats.className = "stats";
stats.hidden = true;
const statWords = statBlock("words in");
const statCut = statBlock("fillers cut");
const statWindows = statBlock("model windows");
const statMs = statBlock("inference");
stats.append(statWords.root, statCut.root, statWindows.root, statMs.root);

const demo = sectionCard({ eyebrow: "Try it · transcript to text", id: "demo" });
const grid = document.createElement("div");
grid.className = "demo-grid";
grid.append(input.root, out.root);
demo.append(grid, stats);

const headsCard = sectionCard({ eyebrow: "Model · six heads per word" });
headsCard.insertAdjacentHTML(
  "beforeend",
  `<h2 class="display-md">Six small decisions per word.</h2>
  <p class="lead">
    For every spoken word the model answers six questions, and the formatted text is
    rebuilt from those answers alone. Toggle <em>show edits</em> above to see the
    decisions on your own transcript: cut fillers struck through, attached punctuation
    in cobalt.
  </p>
  <div class="table-scroll">
    <table class="heads">
      <tr><th scope="row">punct</th><td class="classes">&empty; . , ? ! : ; &hellip;</td><td class="what">punctuation appended after the word</td></tr>
      <tr><th scope="row">punct_before</th><td class="classes">&empty; &iquest; &iexcl;</td><td class="what">inverted mark rendered before the word</td></tr>
      <tr><th scope="row">case</th><td class="classes">lower &middot; initial &middot; upper</td><td class="what">casing applied to the word</td></tr>
      <tr><th scope="row">delete</th><td class="classes">keep &middot; delete</td><td class="what">disfluency to cut: fillers, repeats, false starts</td></tr>
      <tr><th scope="row">break</th><td class="classes">none &middot; break</td><td class="what">paragraph ends after this word</td></tr>
      <tr><th scope="row">contract</th><td class="classes">keep &middot; restore</td><td class="what">apostrophe restored from a closed dictionary: were &rarr; we&rsquo;re, dont &rarr; don&rsquo;t</td></tr>
    </table>
  </div>`,
);

const privacyCard = sectionCard({ eyebrow: "Privacy · local inference" });
privacyCard.insertAdjacentHTML(
  "beforeend",
  `<h2 class="display-md">Nothing leaves this device.</h2>
  <p class="lead">
    Inference runs entirely in your browser: the page loads its weights and fonts from
    this site and makes no other network requests. Your transcript is processed by ONNX
    Runtime (WebAssembly) inside this tab. <span class="accent">No upload, no analytics,
    no logging.</span>
  </p>`,
);

app.append(
  previewBanner({
    text: "Research-preview weights, a multilingual checkpoint with all six heads trained, including apostrophe restoration (were becomes we're, dont becomes don't). Vocab trimmed to eight Latin-script languages. Quality is still improving, so treat the output as a preview.",
  }),
  hero({
    name: "Readable",
    lead: "Raw speech recognition output in, readable text out: punctuation, capitals, paragraph breaks, fillers cut. The model tags words, it never rewrites them, so every output word maps back to a source word and its timestamp.",
    accent: "Everything runs in this page.",
  }),
  demo,
  headsCard,
  privacyCard,
  brandFooter(),
);

mountSamples({ container: chips, textarea: input.textarea, samples: SAMPLES });
if (!input.textarea.value) input.textarea.value = SAMPLES[0].text;

const state = { model: null, loading: null, text: "" };

function parseWords(text) {
  const cleaned = text.normalize("NFC").replace(/[’‘ʼ]/g, "'").toLowerCase();
  return Array.from(cleaned.matchAll(WORD_RE), (m) => m[0]);
}

async function loadModel() {
  if (state.model) return state.model;
  if (!state.loading) {
    state.loading = (async () => {
      statusUI.set("loading runtime", true);
      const tokenizerJSON = await fetchJSON(TOKENIZER_URL);
      const { ort, session, modelData } = await createSession(
        { runtime: ORT_URL, model: MODEL_URL },
        {
          onProgress: (loaded, total) => {
            statusUI.set(`loading weights · ${Math.round((loaded / total) * 100)}%`, true);
          },
        },
      );
      const model = new ReadableModel({ ort, session, tokenizerJSON });
      const mb = (modelData.length / 2 ** 20).toFixed(1);
      state.model = model;
      statusUI.set(`model resident · ${mb} MB int8 · runs locally`);
      return model;
    })().catch((err) => {
      state.loading = null;
      throw err;
    });
  }
  return state.loading;
}

function renderOutput(words, tags) {
  out.out.replaceChildren();
  let sep = null;
  let anyKept = false;
  let capitalizeNext = true;
  for (let i = 0; i < words.length; i += 1) {
    if (tags.delete[i]) {
      const cut = document.createElement("del");
      cut.className = "cut";
      cut.textContent = words[i];
      out.out.append(cut);
      continue;
    }
    if (anyKept) out.out.append(document.createTextNode(sep));
    anyKept = true;
    const word = document.createElement("span");
    word.className = "w";
    const before = tags.punct_before ? PUNCT_BEFORE_LABELS[tags.punct_before[i]] : "";
    const punct = PUNCT_LABELS[tags.punct[i]];
    const caseOverride = capitalizeNext && tags.case[i] === 0 ? 1 : null;
    const body = renderWord(words, tags, i, caseOverride);
    capitalizeNext = [1, 3, 4, 7].includes(tags.punct[i]) || Boolean(tags.break[i]);
    const core = punct ? body.slice(before.length, body.length - punct.length) : body.slice(before.length);
    if (before) {
      const mark = document.createElement("span");
      mark.className = "mark";
      mark.textContent = before;
      word.append(mark);
    }
    word.append(document.createTextNode(core));
    if (punct) {
      const mark = document.createElement("span");
      mark.className = "mark";
      mark.textContent = punct;
      word.append(mark);
    }
    out.out.append(word);
    sep = tags.break[i] ? "\n\n" : " ";
  }
}

async function run() {
  const words = parseWords(input.textarea.value);
  if (words.length === 0) {
    statusUI.set("type or load a transcript first");
    return;
  }
  runBtn.disabled = true;
  try {
    const model = await loadModel();
    statusUI.set("formatting", true);
    await new Promise((resolve) => requestAnimationFrame(() => setTimeout(resolve, 0)));
    const t0 = performance.now();
    const { tags, windows } = await model.predictTags(words);
    const ms = Math.max(1, Math.round(performance.now() - t0));
    const { text } = applyTags(words, tags, true);
    state.text = text;
    renderOutput(words, tags);
    const cut = tags.delete.reduce((n, d) => n + d, 0);
    statWords.num.textContent = String(words.length);
    statCut.num.textContent = String(cut);
    statWindows.num.textContent = String(windows);
    statMs.num.textContent = `${ms} ms`;
    stats.hidden = false;
    copyBtn.hidden = false;
    statusUI.set(`formatted ${words.length} words in ${ms} ms · on this device`);
  } catch (err) {
    console.error(err);
    statusUI.set(`${err.message} (for local runs, see site/models/README.md)`);
  } finally {
    runBtn.disabled = false;
  }
}

runBtn.addEventListener("click", run);
editsToggle.addEventListener("change", () => {
  out.out.classList.toggle("edits", editsToggle.checked);
});
copyBtn.addEventListener("click", async () => {
  await navigator.clipboard.writeText(state.text);
  copyBtn.textContent = "copied";
  setTimeout(() => { copyBtn.textContent = "copy"; }, 1400);
});
statusUI.set("model loads on first run · ~28 MB int8, cached by the browser");
