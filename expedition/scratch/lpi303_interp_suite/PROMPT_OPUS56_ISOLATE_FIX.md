Fix a genuine live-vs-simulation parity bug in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/` and update `SUITE_V2_GUIDE.md`.

### Context (exact bug found by live E2E test)
When running `smoke_suite_headless.mjs --live-url http://127.0.0.1:8779` against the real `SmolLM2-360M` backend:
- 26/26 earlier checks passed with 0 errors, 0 failed requests, 0 outside requests.
- Line 78 timed out in `changed(true)`:
  `await reset(); await click('[data-v=attn_head]'); await drag(everything); await click('#solo'); await changed(true); ok('hook_isolate', await one('isolate'));`
- Root cause:
  1. `drag(everything)` selects **100% of all `attn_head` nodes** in the active layer slice (layers 8..12).
  2. Per `PROTOCOL_V2.md`, `op: "isolate"` keeps the selected nodes and zeroes all *other* nodes in the **same `(layer, module)`**. When 100% of `attn_head` nodes in layers 8..12 are selected, 0 heads are zeroed — an exact mathematical no-op (`ripple === 0`, `layer_kl === 0`) on the real model!
  3. `app/js/sim_backend.js` (`effects(l)` / `layer(...)`, lines 69–80) had `solo` as a flat layer-wide boolean instead of scoping per `(layer, module)` — so in offline sim mode it zeroed `mlp_neuron` and `resid_channel` too, masking the bug.

### Scope (strictly UI/JS + guide — do NOT modify any `.py` files outside `verify_suite_v2.py` if needed, and do NOT touch `app/insight/` or `lpi302_interp_panel_v1/`)
1. **`app/js/sim_backend.js`**:
   - Scope `op === 'isolate'` per `(layer, module)` (e.g., `soloMods = new Set()` of modules that have an enabled `isolate` op on layer `l`, and `keep = new Set()` of targeted node IDs; only zero `n` if `fx.soloMods.has(n.module) && !fx.keep.has(n.id)`).
   - Also check `scale` / `clamp` / `add_vec` / `patch` in `sim_backend.js` for any similar scope discrepancy against `PROTOCOL_V2.md`.
2. **`smoke_suite_headless.mjs`**:
   - At line 78 (`hook_isolate`), select a **proper non-empty subset** of `attn_head` nodes in the active slice (for example, `drag(loop)` or a half-canvas drag, and confirm `0 < selected < visible_attn_heads_in_slice`, falling back to tapping 3 visible `attn_head` nodes if needed) so `#solo` genuinely isolates a strict subset of attention heads and zeroes the remaining heads on BOTH offline sim and live servers.
   - Check the rest of `smoke_suite_headless.mjs` (lines 79–147, especially `hook_patch`, `output_diverges`, and `weightGroups()` including `attached_run_is_current`, `landmark_pin`, `group_persists`) for any other subtle live-mode timing or behavior pitfalls (remember: in live mode, `POST /api/hooks` runs a 1-token probe, `POST /api/run` runs full generation, and `GET /api/groups` persists on disk).
3. **`SUITE_V2_GUIDE.md`**:
   - Update `SUITE_V2_GUIDE.md` cleanly to document the new Saved Weight Groups & Experiment Lab Notebook workflow (saving selections with name + color + SHA-256 fingerprint, 3D landmark pins, exact re-select across filters / Add-Subtract mode, logging contrast notes with auto-attached live metrics, tag filtering, editing/deleting notes, 1-tap `Re-apply Op`, exporting the Weight Cloud Atlas as `.md` and `.json`, browsing saved groups + trials inside Tab 2 `Interp-Insight`, and launching via `./launch_suite.sh`).
   - Keep prose direct, concrete, plain-spoken, and free of internal project/track codes (`LPI-*`, `SOP-*`, `Track *`, etc.) or filler hype.
4. **Verify offline**:
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/verify_suite_v2.py` and confirm `RC=0` with `0` errors and every check passing (including `hook_isolate` under the fixed per-module `sim_backend.js`!).
   - Do NOT leave any server or browser process running. Do NOT open any GUI window.
   - Return a concise summary of exact files changed and verification counts.
