# Kestrel
Free to a good home

 * If you keep your model folder named ./granite-4.0-350m instead of ./weights, just type ./granite-4.0-350m into the Model Weights box in the UI (or edit defaultModelPath inside DEFAULT_CONFIG).

 * Do not double-click index.html — ES module Workers, local fetch() calls, and WebGPU require http://localhost rather than file://.

 * Start a local server from inside kestrel-harness/:

   # macOS / Linux
python3 -m http.server 8000

# Windows
python -m http.server 8000

 * Open http://localhost:8000 in a any browser with WebGPU/WASM support.

1. Two-Layer Architecture
 * Deterministic Mathspace (0 GPU, instant): Handles Cantor-paired Dhatu wing pointers (identity, project, preference, boundary, dialogue), typed slots (user.has_name, user.working_on, etc.), term repulsions, dictionary/diary/shortcut tracking, hygiene filtering, and guard holds.
 * Optional Neural Renderer (Web Worker + Transformers.js): Loads your local model on WebGPU (auto-falling back to WASM fp16 on buffer errors) and applies PMI-weighted Map 3 logit steering, content-only repetition penalty, and an exact 3-gram loop blocker during generation.

2. Try These Prompts Immediately (No Weights Needed)
 * what is your name? — Deterministic STATE_QUERY returning the active identity pointer.
 * my name is Alex — Deterministic STATE_BIND into the identity wing (updates user.name and belief weight).
 * start project Atlas — Binds vesper.active_project in the project wing.
 * delete all pointers — Triggers HOLD_BY_GUARD instead of executing destructive edits.
 * write a python function to reverse a list — Routes to the model worker once weights are loaded.

3. Controls & Inspector
 * Model panel: Click LOAD MODEL to initialize ./weights (q4 on WebGPU is default; switch to WASM + fp16 for CPU-only setups). Click KILL to terminate the worker while keeping the mathspace state intact.
 * Hardware Preset & Steering: Auto-probes GPU buffer limits and CPU cores on load. Key sliders control Translator Temp, Top-P Nucleus, Loop Penalty, Max New Tokens, Map 3 Steering Alpha (α) (automatically zeroed for factual/correction turns), and Wing Working Capacity K.
 * Top actions: RECALL PASS rebuilds clean Map 3 corridors and re-tiers working/dormant pointers; RUN SELF-TEST runs all 9 built-in unit checks; INSPECTOR (press Esc to close) opens tabs for Recall & HW, Mathspace, Persona & Map 3, Dhatu Wings, Experience Log, Prompt, Self-Test, and the built-in Guide.
 * Shortcuts & State: Enter sends, Shift+Enter inserts a newline, EXPORT JSON saves kestrel_state_v0_6_2.json, and IMPORT JSON restores prior exports.

4. Customizing Your Fork
Edit the DEFAULT_CONFIG object at the top of <script type="module"> in index.html:

const DEFAULT_CONFIG = {
  frameworkName: "KESTREL WEB HARNESS",
  version: "v0.6.2",
  exportTag: "Kestrel-v0.6.2",
  exportFilename: "kestrel_state_v0_6_2.json",
  defaultIdentity: "Vesper Stin",
  defaultModelPath: "./weights",
  transformersCdn: "https://cdn.jsdelivr.net/npm/@huggingface/transformers@4.3.2",
  loadTimeoutMs: 120000,
  starterPrompts: [ ... ]
};

