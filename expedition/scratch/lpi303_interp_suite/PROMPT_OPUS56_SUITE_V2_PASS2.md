# LPI-303B Pass 2 — Interp-Suite v2 Frontend Final Polish, Real Demo-Data Binding & Full 3-Mode R4 Verification

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`

## HARD CONSTRAINTS (ZERO EXCEPTIONS)
1. **PURE FRONTEND / UI SCOPE ONLY (`--scope ui`):** NEVER run `live_interp_server.py`, NEVER import `torch`/`transformers`, NEVER load or touch any model weights or GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **NEVER open any visible browser/GUI window, and NEVER leave any background server or Chromium process running.**
3. **DO NOT edit** `geometry_extractor.py`, `hook_engine.py`, `live_interp_server.py`, `launch_suite.sh`, `verify_backend_v2.py`, `FINDINGS.md`, or anything in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`.
4. **ZERO bare `assert`s** in `verify_suite_v2.py`. ZERO external CDN/network links.

## WHAT'S NEW ON DISK FOR YOU
The backend track just landed real extracted weight geometry and a real baseline-vs-steered capture in:
- `app/data/demo_geometry_smollm2.json` (`2,576` real SmolLM2 weight nodes — heads, SwiGLU neurons, massive scratchpad channels!)
- `app/data/demo_capture_smollm2.json` (real baseline-vs-steered SmolLM2 capture with `mean_kl=0.2524`!)
- Also check `PROTOCOL_V2.md` vs `app/js/api_client.js` & `app/js/insight_tab.js` to make sure the live API client cleanly supports `--live-url <url>` in `smoke_suite_headless.mjs` (optional CLI arg so the coordinator can also run your exact `smoke_suite_headless.mjs` against a live server afterward!).

## EXACT STEPS TO COMPLETE (TARGET <=200s)
1. **Verify real `demo_geometry_smollm2.json` & `demo_capture_smollm2.json` load cleanly in `sim_backend.js` & `cloud_view.js` & `insight_tab.js`:**
   - Ensure `sim_backend.js` loads `app/data/demo_geometry_smollm2.json` (all 2,576 real nodes!) and seeds `app/data/demo_capture_smollm2.json` as an inspectable capture in Tab 2 (`Interp-Insight`) when offline, with zero 404s or schema mismatches (inspect the exact JSON keys of both files first!).
   - Make sure `smoke_suite_headless.mjs` accepts an optional `--url http://127.0.0.1:<port>` flag (if omitted, it starts its own ephemeral static server as before; if passed, it connects directly to that URL without starting a static server!).
   - Fix any timeout budget in `verify_suite_v2.py` so running each mode (`-I -B`, `-I -O -B`, `-I -B -W error`) runs comfortably to completion (`RC=0`, byte-identical stdout across all 3 modes!), covering:
     - All static & hygiene checks (`0` bare asserts, `0` external URLs, `lpi302_interp_panel_v1/` untouched by SHA-256),
     - `smoke_suite_headless.mjs` (full Tab 1 touch/orbit/2-finger-pinch/lasso/stylus-pen/brush/tap + all 5 hook ops + speed limiter + Save & Open in Tab 2 `Interp-Insight` + `0` console/page/404/external errors + `>=44px` touch target check),
     - `insight_regression.mjs` on `app/insight/` (full v1 5-view / 6-model / 5-story regression PASS, `0` empty canvases/charts, `0` console/page/404 errors).
2. **Run ALL 3 R4 modes of `verify_suite_v2.py` sequentially (NOT competing in parallel!):**
   - `python3 -I -B verify_suite_v2.py`
   - `python3 -I -O -B verify_suite_v2.py`
   - `python3 -I -B -W error verify_suite_v2.py`
   Verify all 3 exit `RC=0` with **byte-identical stdout**!
3. **Confirm `0` stray processes** (`pgrep -fa "http.server|chromium|chrome|playwright"` shows none of yours).
4. **Update `SUITE_V2_GUIDE.md`** (plain, clear reviewer guide reflecting real `demo_geometry_smollm2.json` + live server `./launch_suite.sh` on `:8766` + touch/stylus controls + v1 preserved inside Tab 2) and **`RECEIPT_SUITE_V2_UI.md`** (`Verdict: PASS`, exact SHA-256 table, 3-mode R4 stdout hash & check counts, v1 regression counts, touch smoke test counts, `GUI_OPENED=FALSE`, `STRAY_SERVER=FALSE`, `WEIGHTS_TOUCHED=FALSE`, `EXTERNAL_CDN=0`).
