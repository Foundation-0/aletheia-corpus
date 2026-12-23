# LPI-303 Interp-Suite v2 — Unified Backend + Touch-First Frontend Protocol (`PROTOCOL_V2`)

Workspace root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`
Static + Live Server: `http://127.0.0.1:8766` (100% pure Python stdlib `ThreadingHTTPServer` + SSE + JSON REST; zero extra pip deps; zero external CDNs).

## 1. Product Separation (Two Lazy-Mounted Tabs in One Unified App)
1. **Tab 1 — `Interp-Interface` (NEW, Touch-First Live Geometric Steering):**
   - **ONLY TWO SURFACES** (zero tangential charts/tables cluttering it):
     1. **Weights & Geometry Viewport (~72–78% of screen, WebGL2):** renders real weight-space objects (attention head $W_O$ write directions, top-energy MLP SwiGLU $w_{\text{down}}$ neuron columns, massive scratchpad channels, and optional `Base→Instruct` $\Delta W$ spectral modes) arranged in their shared 3D residual/layer geometry, plus live activation glow, **Ghost (baseline) vs. Live (steered)** token trajectories, and downstream causal ripple glow.
     2. **Live Feedback Loop Dock (~22–28%, thumb-friendly `>=48px` touch targets):**
        - Model picker (`SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen3-0.6B-diffusion`, `me5-small`, `Qwen2.5-1.5B` Base/Instruct) + Live/Offline-Demo indicator + VRAM pill.
        - Prompt bar + **Run / Generate / Pause / Step Token / Step Layer / Stop**.
        - **Token-per-Second Speed Limiter** (`0.2`, `0.5`, `1`, `2`, `5`, `10`, `MAX` tok/s + optional `ms/layer` slow-mo `0..250ms`), adjustable **live mid-generation**.
        - **Selected Weight Cluster Surgical Controls** (populated via Touch/Stylus **Lasso**, **Sphere Brush**, or **Tap**):
          - Selected node count + layer/kind breakdown badge.
          - **Electrode Poke / Clamp (`+α`, `-3.0..+3.0`)** (`op: "clamp"` or `"add_vec"`).
          - **Gain (`0.0×..3.0×`)** (`op: "scale"`) + 1-tap **Knockout (`0×`)**.
          - **Solo / Isolate** (`op: "isolate"` — mute non-selected nodes in touched layers).
          - **Cross-Patch (`A → B`)** (`op: "patch"` — snapshot selected cluster's live activation from current run and inject into another prompt/model run).
          - Active Hook stack list (toggle individual hooks on/off, remove, or Reset All).
        - **Live Causal Feedback Readout:** compact Baseline vs. Steered generated token stream (highlighting diverged tokens), top-5 Baseline vs. Steered next-token probability bars + live KL divergence, and a compact per-layer **Downstream Causal Ripple sparkbar** (`|h_steered - h_baseline|`).
        - One-tap **"Save -> Open in Interp-Insight"** button (saves full capture + computes Insight metrics and jumps straight to Tab 2 loaded with that exact experiment).
2. **Tab 2 — `Interp-Insight` (PRESERVED v1 `Transformer flow scope` + Live Capture Ingestion):**
   - Preserves `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/app/` functionality **100% intact** (all 5 synchronized views, 6 models, 5 guided stories / 18 steps).
   - Lazy-pauses inactive tab's `requestAnimationFrame` / WebGL loop so two tabs never fight for GPU/CPU.
   - Adds a **"Conducted Experiments"** dropdown/banner at the top of `Interp-Insight` populated from `GET /api/captures`. Selecting any capture from `Interp-Interface` loads its real trajectories, hook program summary, baseline-vs-steered per-layer ripple & KL curves, head/SwiGLU metrics, and deep probe telemetry right into `Interp-Insight`'s views!

## 2. Phase-Agnostic Intervention Schema (`hook_program_v1` — Training-Ready!)
Every steering operation uses a clean operator graph that works identically for inference today and backward-gradient / optimizer-step sculpting in a future Training-Interface:
```json
{
  "schema": "hook_program_v1",
  "phase": "inference",
  "ops": [
    {
      "id": "hook_1",
      "label": "L18-L22 SwiGLU cluster",
      "enabled": true,
      "op": "scale | clamp | add_vec | isolate | patch",
      "value": 0.0,
      "target": {
        "layer": 18,
        "module": "attn_head | mlp_neuron | resid_channel | delta_mode",
        "indices": [3, 7, 11],
        "node_ids": ["L18:mlp:3", "L18:mlp:7", "L18:mlp:11"]
      },
      "patch_vector": null
    }
  ]
}
```
- **Zero disk mutation:** All hooks execute strictly at runtime inside PyTorch forward hooks. Disk weights are NEVER modified (`WEIGHTS_DISK_UNMODIFIED=TRUE`).
- **Mid-generation hot update:** `POST /api/hooks` atomically replaces the active `HookProgram` between layers/tokens while generation is paused OR running in slow-mo!

## 3. Weight-Space Geometry Payload (`GET /api/geometry`)
Returns deterministic 3D coordinates of real clickable/lassoable weight objects for the loaded model (`<=4,500` nodes for smooth 60fps touch interaction):
```json
{
  "schema": "weight_geometry_v1",
  "model_id": "smollm2-360m",
  "n_layers": 32,
  "d_model": 960,
  "n_heads": 15,
  "d_mlp": 2560,
  "basis": {"method": "global_svd_plus_depth", "var3": 0.68},
  "nodes": [
    {
      "id": "L18:head:4",
      "layer": 18,
      "module": "attn_head",
      "index": 4,
      "xyz": [0.42, -0.18, 0.25],
      "norm": 1.34,
      "scratchpad_frac": 0.12,
      "label": "L18 H4"
    }
  ]
}
```
- Nodes include ALL attention heads (`n_layers * n_heads`), top-energy MLP SwiGLU neuron columns per layer (e.g., `64`–`96` per layer ranked by `||w_down|| * ||w_up||`, deterministic), massive residual/scratchpad channels (top `32`–`64`), and `delta_mode` nodes when `qwen2.5-1.5b-instruct` vs `base` diff is enabled.
- Every coordinate is normalized to `[-1, 1]^3` (x, y from shared SVD/PCA of write directions, z = normalized layer depth `[-1, 1]` with toggleable pure-3D PCA coordinates `pca_xyz` so the user can inspect either **Layered Flow Geometry** or **Pure Unfolded 3D Weight Cloud**!). Include both `xyz` (pure 3D SVD/PCA of weight directions) and `layer_xyz` (2D SVD + layer depth axis)!

## 4. Exact HTTP REST + SSE API (`http://127.0.0.1:8766`)
All JSON responses include `{"ok": true, ...}` (or `{"ok": false, "error": "..."}`).
- `GET /` and `/assets/*` -> serves `app/` static files (`index.html`, `styles.css`, `js/*`, `data/*`, plus v1 `panel_bundle.json`).
- `GET /api/health` -> `{ok, mode: "live", loaded_model, device, vram_mib, state, active_hooks, pace}`
- `GET /api/models` -> list of supported local checkpoints (`smollm2-360m`, `qwen2.5-0.5b`, `qwen3-0.6b-diffusion`, `me5-small`, `qwen2.5-1.5b-base`, `qwen2.5-1.5b-instruct`) with estimated VRAM & availability.
- `POST /api/model/load` -> body `{model_id, device?: "auto"|"cuda"|"cpu"}` -> loads model under `heavy_model_loader.lock`, extracts `weight_geometry_v1`, returns summary.
- `POST /api/model/unload` -> cleanly frees GPU VRAM (`torch.cuda.empty_cache()`, `<50 MiB`).
- `GET /api/geometry` -> returns full `weight_geometry_v1` JSON for currently loaded model (also ships precomputed `app/data/demo_geometry_smollm2.json` so offline demo mode works even with zero server!).
- `POST /api/hooks` -> body `{hook_program}` -> updates live active hooks immediately; if `recompute_current: true` and a prompt is active, triggers immediate single-pass baseline-vs-steered diff re-evaluation!
- `POST /api/patch/snapshot` -> body `{node_ids: [...], label}` -> captures current live activations of those nodes as a reusable `Cross-Patch (A->B)` buffer and returns `{patch_id, label, dim, norm}`.
- `POST /api/pace` -> body `{tok_per_sec: float|null, ms_per_layer: int, step_mode: "stream"|"step_token"|"step_layer"}` -> takes effect immediately mid-run!
- `POST /api/run` -> body `{prompt, max_new_tokens: 24, run_baseline_diff: true, temperature: 0.0}` -> starts async paced generation/forward pass.
- `POST /api/control` -> body `{action: "pause"|"resume"|"step_token"|"step_layer"|"stop"}`.
- `GET /api/events` -> `text/event-stream` (SSE) streaming real-time JSON events:
  - `event: status` -> `{state, loaded_model, device, vram_mib, pace, step_mode, active_hook_count}`
  - `event: layer_frame` -> `{run_id, token_idx, layer, n_layers, resid_xyz, baseline_xyz, resid_layer_xyz, baseline_layer_xyz, node_energies: [[node_idx, energy], ...], ripple_by_layer: [...], layer_kl, top_logits: [[tok, prob], ...], baseline_top_logits: [[tok, prob], ...], elapsed_ms}`
  - `event: token_emitted` -> `{run_id, token_idx, token_str, baseline_token_str, diverged: bool, top_probs, baseline_top_probs, total_kl, actual_tok_per_sec, target_tok_per_sec, generated_text, baseline_text}`
  - `event: run_done` -> `{run_id, tokens_generated, mean_kl, max_ripple_layer, elapsed_s}`
- `POST /api/capture/save` -> body `{label, run_deep_probes?: true}` -> writes `captures/<capture_id>.json` containing full `interp_capture_v2` record (prompt, hook_program, baseline vs steered per-layer trajectories, ripple, KL, head/SwiGLU summaries, logit lens, optional JVP/plaquette deep probes) compatible with `Interp-Insight`.
- `GET /api/captures` -> lists saved captures (`id, label, ts_utc, model_id, prompt, hook_count, mean_kl, tokens_generated`).
- `GET /api/captures/<id>` -> returns full `interp_capture_v2` payload to load straight into `Interp-Insight` (and `POST /api/captures/<id>/replay` to restore its `hook_program` back into `Interp-Interface`!).

## 5. Touch-First Ergonomics Requirements (`LPI-303B`)
- Target hardware: **3840x2160 touchscreen + stylus** (and mouse/keyboard fallback).
- Viewport canvas uses `touch-action: none; user-select: none;` with full `PointerEvent` multi-touch state machine:
  - **1-finger in Orbit mode:** smooth trackball orbit.
  - **2-finger (any mode):** simultaneous pinch-to-zoom + 2-finger pan!
  - **1-finger in Lasso mode (or Stylus `pointerType === 'pen'` in ANY mode!):** draws glowing freehand screen-space lasso loop; on `pointerup`, projects visible weight nodes into 2D screen coords and selects all nodes inside polygon (point-in-polygon raycast), supporting Add / Replace / Subtract toggle!
  - **1-finger in Brush mode:** paints a variable-radius glowing circle over the 3D cloud, selecting every weight node within the screen-space brush (with optional layer-range filter slider so you can slice a single layer band effortlessly!).
  - **Tap on node:** selects/inspects node (`>=48px` effective touch hit tolerance via nearest-node search).
- All buttons/pills `>=48px` tall; sliders have thick `36px+` thumb tracks; zero hover-only dependencies; crisp high-contrast dark-slate geometry aesthetic where weight energy, selected clusters, ghost baseline, and live causal ripples pop visually without visual clutter.
