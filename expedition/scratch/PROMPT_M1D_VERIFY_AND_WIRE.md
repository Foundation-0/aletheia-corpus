# Task: M1d Verify & Wire Live OS Integration — `aletheia-homing-cx` (`ext_worker_run.py` + `aletheion-worker-radar`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT retrain models or edit `build_dataset.py`.

## Step 1 — Run Full Mechanical Gate Verification on M1 (MUST PASS BEFORE WIRING!)
1. Run `test_homing_cx.py` **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — fix ONLY tiny bugs if any test fails; NEVER fake or weaken a check!
2. Verify zero-dep pure-stdlib execution: `python3 -I -S -B track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py --log scratch/M2A_VACUITY_CORPUS_qwen.log` (verify valid JSON output, `<10 ms`, exit 0!).
3. Verify `sha256sum -c SHA256SUMS` inside `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` and confirm `WEIGHTS=0` inside `track-s254-aletheia-micromodels/m1_homing_cx/`.
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — MUST PASS!

## Step 2 — Wire `aletheia-homing-cx` Live into `ext_worker_run.py` & `aletheion-worker-radar` (Fail-Safe, Pure-Stdlib, Zero Overhead!)
ONLY if Step 1 passes cleanly (and `KG-1..KG-3` in `STAGE_M1_VERDICT.json` passed!):
1. **`$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`**:
   - Add a lightweight, fail-safe post-run & optional periodic homing score helper calling `homing_infer.py`'s pure-stdlib loader (or importing via `importlib` from `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py` when both code and `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` exist; cleanly skipped with zero error if absent!).
   - Append a compact 1-line summary to the `[ext_worker_run]` receipt header (e.g., `homing=CONVERGING p_fail=0.12 score=+0.74`) without increasing receipt line count beyond 18 lines!
2. **`$HOME/.local/bin/aletheion-worker-radar`**:
   - For each active external worker with an observable `--log <path>` (or matching open log file), optionally score its live log in `<2 ms` via `aletheia-homing-cx` (fail-safe: `None` if unavailable/unreadable, `0` crashes, pure stdlib `-I -S -B` preserved!) and add compact fields `homing_state`, `homing_p_fail`, `homing_score` to each worker entry in `--json` output (and terse badge suffix in tooltip/HUD when `ORBITING`/`DRIFTING`!).
3. **Re-Verify ALL Existing Plugin & Radar Test Suites (`3x -I` + `agy plugin validate --strict`):**
   - Run `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` **`3x -I`** (must stay `54/54` PASS!)
   - Run `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (must stay `0` errors, `0` warnings!)
   - Run `$HOME/Projects/expedition/tests/test_worker_radar.py` (or wherever `test_worker_radar.py` lives — check `$HOME/.local/bin` / `$HOME/Projects/`) **`3x -I`** (must stay `52/52`+ PASS!)
   - Run live `~/.local/bin/aletheion-worker-radar --json` smoke test confirming valid JSON!

## Step 3 — Update Ledgers (M1 Ship Entry) & Emit `<= 18 line` Receipt
- Append M1 (`aletheia-homing-cx`) completion entry with exact metrics & SHA-256s to `verification/AUDIT_LOG.md` and mark M1 status in `cartography/EXPERIMENTATION_QUEUE.md`.
- Write `scratch/M1_SHIP_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
  - Exact 4-model test metrics (`t=8`, `t=20`, `STALL_TIMEOUT` slice) from `STAGE_M1_VERDICT.json`.
  - Promoted model params, INT8 KiB, pure-stdlib p50/p99 ms, parity err, `KG-1..KG-3` verdicts.
  - Step 1 (`3x -I`, `-I -S -B`, `audit-check`, `SHA256SUMS`) & Step 2 (`ext_worker_run.py`, `aletheion-worker-radar --json`, `54/54` hygiene, `52/52` radar, `agy plugin validate --strict`) results + SHA-256s.
