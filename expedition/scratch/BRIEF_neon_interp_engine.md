# Brief: `@neon-interp-engine` (`LPI-303A` — Live PyTorch Weight-Cloud Steering & Pacing Backend)

## Mission
Build and verify the **100% NON-CLAUDE (`H4` strict) Python/PyTorch live weight-cloud geometry, surgical steering hook engine, paced SSE/REST server, and Capture-to-Insight exporter** for **Interp-Suite v2** in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/PROTOCOL_V2.md` first and implement EVERY endpoint, schema, and invariant exactly as specified.

## Hard Constraints & Resource Rules (`SOP-20` / `K-06`)
1. **ZERO mutation of checkpoint files on disk:** Verify full checkpoint digest / mtime-size-header integrity (`WEIGHTS_DISK_UNMODIFIED=TRUE`). Every intervention (`scale`, `clamp`, `add_vec`, `isolate`, `patch`) runs strictly via PyTorch forward hooks in memory and is cleanly removed after each pass (`try/finally` hook handles).
2. **Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`** (`HF_HUB_OFFLINE=1`). Pure Python stdlib for HTTP/SSE (`http.server.ThreadingHTTPServer`, `threading`, `queue`, `json`, `time`) — ZERO `pip install` or external network calls!
3. **GPU Hygiene (`K-06`):** Wrap GPU test runs with `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle` (or acquire `heavy_model_loader.lock`), use `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, load models in `torch.bfloat16`/`float16` on `cuda:0` (RTX 3080 8 GiB VRAM) with clean CPU fallback, and **release GPU to `<50 MiB` (`torch.cuda.empty_cache()`) when self-tests finish!** NEVER leave a running server daemon behind when you finish!
4. **Reuse proven model paths & helpers** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/run_deep_gap_lab.py` and `deep_interp_instruments.py` (do NOT modify files in `lpi301_neon_interp_gaps/` or `lpi302_interp_panel_v1/`!).
5. **R4 Hygiene:** ZERO bare `assert` statements anywhere; verifier must pass in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`
1. **`geometry_extractor.py`**:
   - Extracts deterministic `weight_geometry_v1` for all 6 local models (`smollm2-360m`, `qwen2.5-0.5b`, `qwen3-0.6b-diffusion`, `me5-small`, `qwen2.5-1.5b-base`, `qwen2.5-1.5b-instruct`):
     - ALL attention heads (`L*H` nodes, using each head's $W_O$ slice write direction in $\mathbb{R}^{d_{\text{model}}}$),
     - Top-energy MLP SwiGLU neurons (`64` per layer ranked deterministically by `||w_down[:,i]||_2 * ||w_up[i,:]||_2`, storing exact neuron `index`),
     - Top-`48` massive residual/scratchpad channels (with exact `scratchpad_frac` = energy share in bottom-10% unembedding subspace $V_{\text{eff}}$!),
     - Optional `delta_mode` top-`32` SVD directions of `W_instruct - W_base` when running `qwen2.5-1.5b-instruct`.
   - Computes shared deterministic 3D coordinates (`xyz` = pure 3D SVD of write vectors, `layer_xyz` = 2D SVD + normalized layer depth `z in [-1, 1]`, plus exact `var3`), normalized cleanly to `[-1, 1]^3`, and caches per-model geometry JSON in `cache/geom_<model_id>.json` so reloads are instant!
   - Also exports **`app/data/demo_geometry_smollm2.json`** and **`app/data/demo_capture_smollm2.json`** (real GPU-captured baseline-vs-steered SmolLM2 run!) so the frontend works both live AND in realistic offline/headless mode!
2. **`hook_engine.py`**:
   - Implements the phase-agnostic **`hook_program_v1`** (`phase="inference"`, forward-compatible metadata slot for future `backward_grad`/`optimizer_step` sculpting).
   - Implements ALL 5 real surgical operators cleanly & compositionally on exact tensor slices:
     - `scale` (`0.0..3.0` gain / knockout on selected attention head outputs before $W_O$, MLP SwiGLU intermediate channels before $W_{\text{down}}$, or residual channels),
     - `clamp` (forcibly clamp selected head/MLP intermediate activations or residual channels to `value` — real "electrode poke"!),
     - `add_vec` (inject `+value * unit_write_dir` along the selected weight slice's write direction into residual stream),
     - `isolate` (solo mode: mute all non-selected heads/neurons in the targeted layer(s) while keeping selected indices live!),
     - `patch` (cross-patch `A -> B`: inject snapshotted activation vector from a prior prompt/run into the selected nodes!).
   - Guarantees **exact zero-hook parity** (`max_abs_diff == 0.0` when `ops == []` or all disabled!).
3. **`live_interp_server.py`**:
   - Pure stdlib `ThreadingHTTPServer` + SSE (`GET /api/events`) + all REST endpoints in `PROTOCOL_V2.md` on `127.0.0.1:8766` (configurable `--port`, `--preload`, `--device`).
   - Serves static files from `./app/` (and proxies `/data/panel_bundle.json` cleanly from `./app/data/panel_bundle.json`).
   - **Real Pacing Controller:**
     - `tok_per_sec` (`0.2` to `10.0` or `null` = max speed) enforced accurately between tokens via interruptible `threading.Event.wait(...)` so changing speed or clicking Pause/Stop mid-sleep responds in `<15 ms`!
     - `ms_per_layer` (`0..250 ms`) optional layer-by-layer slow-mo!
     - `step_mode`: `"stream"`, `"step_token"`, `"step_layer"` + `"pause"`/`"resume"`/`"step_next"`.
     - **Mid-generation hot hook updates:** `POST /api/hooks` updates the active `HookProgram` atomically so you can slow a model to `0.5 tok/s`, lasso a cluster mid-sentence, crank Gain/Poke, and watch the VERY NEXT token steer live!
   - **Baseline vs. Steered Live Diff:** On each token/layer, runs clean baseline + steered passes (reusing KV cache cleanly when hooks haven't changed or running aligned step passes so baseline-vs-steered `layer_frame` and `token_emitted` diffs, `KL`, and `ripple_by_layer` are 100% real and fast — target `<120ms/tok` on `SmolLM2-360M` RTX 3080!).
   - **Capture-to-Insight Exporter (`POST /api/capture/save`):** Saves full `interp_capture_v2` JSON to `captures/<id>.json` with baseline vs steered trajectories, ripple profile, head/SwiGLU stats, logit lens, hook program, and optional fast JVP/resonance probe metrics so `Interp-Insight` can immediately inspect any conducted experiment!
4. **`launch_suite.sh`** (executable, syntax-checked, NEVER launches browser, starts `live_interp_server.py` cleanly inside `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).
5. **`verify_backend_v2.py`** + **`FINDINGS.md`**:
   - Runs full automated self-tests on real **RTX 3080 GPU** (under `heavy_model_loader.lock`):
     1. Geometry extraction on `SmolLM2-360M` AND `Qwen2.5-0.5B` (verifying real coordinates, finite norms, exact index bounds, non-trivial `var3`).
     2. Zero-hook exact parity (`max_abs_diff == 0.0`, `kl == 0.0`).
     3. Real causal verification of ALL 5 surgical ops (`scale=0.0` knockout, `scale=2.5` amplify, `clamp=+3.0` poke, `add_vec`, `isolate`, and `patch` A→B): confirms deterministic non-zero downstream ripple & logit KL shift, reproducible across repeated calls.
     4. Real mid-generation hot-hook steering + pacing accuracy test (`tok_per_sec=2.0` -> measured mean interval inside `[0.45s, 0.65s]`, interruptible pause/step verified!).
     5. Live HTTP/SSE integration test on ephemeral port: `GET /api/health`, `POST /api/model/load`, `GET /api/geometry`, `POST /api/hooks`, `POST /api/pace`, `POST /api/run`, SSE stream receipt (`layer_frame` + `token_emitted` + `run_done`), `POST /api/capture/save`, `GET /api/captures`, `POST /api/model/unload` (confirming GPU VRAM returns `<50 MiB`!).
     6. R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_backend_v2.py --offline-unit` (and full GPU verification run logged with SHA-256s in `FINDINGS.md`, `<=35L`).
   - Clean up ALL server sockets and GPU memory before finishing!

## Final Turn Protocol (`SOP-17`)
Write concise `<=35L` `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/FINDINGS.md` with exact SHAs, GPU timing/VRAM numbers, pacing accuracy, causal hook KL diffs, and R4 verdicts. Post a `<=8L` (`<=1,500 B`) `[done]` message to `@coordinator` + call `swarm_wait` in the same turn.
