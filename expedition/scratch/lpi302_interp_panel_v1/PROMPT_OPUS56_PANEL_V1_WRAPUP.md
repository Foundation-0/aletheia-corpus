# Interpretability Panel v1 — Final Headless Verification & Wrap-Up Pass

You are finishing your own `LPI-302A` Interpretability Panel v1 build in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1/`

All core app, bundle, launcher, and test files are ALREADY written on disk (`build_panel_bundle.py`, `panel_provenance.json`, `app/data/panel_bundle.json`, `app/index.html`, `app/styles.css`, `app/js/{state,data,charts,cloud3d,presets,main,views}.js`, `launch_panel.sh`, `smoke_headless.mjs`, `verify_panel_v1.py`). Your previous pass timed out at 480s right after updating those files, before running the final verification & writing `PANEL_V1_GUIDE.md` and `RECEIPT_PANEL_V1.md`.

## HARD CONSTRAINTS (ZERO EXCEPTIONS)
1. **NEVER open any interactive browser or desktop GUI window.** The PI is away and will ask us to open it on his return.
2. **NEVER leave any background HTTP server, Node, or headless Chromium process running** when you exit. Every server started inside tests must be cleanly killed in a `finally` / `trap` block.
3. **NEVER load or touch any neural network checkpoint / weights** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Pure UI / data-bundle verification only.
4. **ZERO external network fetches or CDN links** in `app/` (100% self-contained offline local app).
5. **ZERO bare `assert`s** in `build_panel_bundle.py` and `verify_panel_v1.py` (R4 parity across `-I -B`, `-I -O -B`, `-I -B -W error`).

## EXACT STEPS (EXECUTE IN ORDER — TARGET <=180s)
1. **Run `verify_panel_v1.py` in all 3 R4 modes:**
   - `python3 -I -B verify_panel_v1.py`
   - `python3 -I -O -B verify_panel_v1.py`
   - `python3 -I -B -W error verify_panel_v1.py`
   Fix any bug/failure/warning if encountered (without rewriting working code unnecessarily), and re-run all 3 modes until 100% PASS (`RC=0`) with deterministic output.
2. **Run `smoke_headless.mjs` (strictly headless, ephemeral localhost port, clean teardown):**
   - Confirm `0` JS console errors, `0` uncaught page errors, `0` failed/404 local network requests, non-zero canvas/SVG dimensions across all views & guided presets, clean preset switching, clean model/layer/token/play-scrub controls, and clean process teardown.
   - If `smoke_headless.mjs` catches any runtime/DOM/WebGL/canvas issue, fix the exact bug, re-run both `smoke_headless.mjs` AND all 3 R4 modes of `verify_panel_v1.py`.
3. **Verify zero stray processes** (`pgrep -fa "http.server|launch_panel|chromium|chrome"` shows none of yours running) and `chmod +x launch_panel.sh` works syntactically (`bash -n launch_panel.sh`).
4. **Write `PANEL_V1_GUIDE.md`** (clear, plain, concrete guide for the human reviewer):
   - Exact one-command launch (`./launch_panel.sh` — noting it was NOT opened yet)
   - What each synchronized view shows and how the controls work (model selector across all 6 checkpoints, layer/token/play scrubber, live 3D activation/weight-cloud trajectories, JVP 3-way split, live interaction plaquettes, SwiGLU resonance & massive-channel scratchpad, Base-vs-Instruct delta & BD3LM denoising steps)
   - The guided presets / "first 5 things to look at"
   - Honest scope & limitations of v1 (pre-captured real trajectories vs future live-prompt streaming backend, what is measured vs projected into 3D, exact variance explained `var3` / quantization fidelity)
   - Concrete collaborative iteration questions for the human reviewer on layout, visual encoding, and what to add in v2.
5. **Write `RECEIPT_PANEL_V1.md`** (compact `<=45L`):
   - Exact SHA-256 table of all files in `lpi302_interp_panel_v1/` (including `app/data/panel_bundle.json`, `panel_provenance.json`, `app/index.html`, `app/styles.css`, `app/js/*.js`, `launch_panel.sh`, `verify_panel_v1.py`, `smoke_headless.mjs`, `PANEL_V1_GUIDE.md`)
   - Exact 3-mode R4 verification counts & verdict (`PASS`)
   - Exact headless smoke check metrics (views tested, presets tested, console errors = `0`, page errors = `0`, 404s = `0`, stray processes = `0`)
   - Explicit confirmation: `GUI_OPENED=FALSE`, `STRAY_SERVER=FALSE`, `WEIGHTS_TOUCHED=FALSE`, `EXTERNAL_CDN=0`.
