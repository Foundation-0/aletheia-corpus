# Task: M1-v2 Live OS Wiring & Ledger Commit — `aletheia-homing-cx` (`ext_worker_run.py` + `aletheion-worker-radar`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, zero raw `/home/` paths, `WEIGHTS=0` & `ELF=0` in `expedition/`, do NOT retrain M1 or touch `build_dataset.py`.

## Context
M1-v2 (`aletheia-homing-cx`) PASSED ALL kill gates (`KG-1 PASS`, `KG-2 PASS`, `KG-3 PASS`, `45/45` `3x -I`, ASan+UBSan PASS, `audit-check` PASS, `86.57 KiB` INT8, `0.210 ms` p99 full-20 / `0.019 ms` single-step pure-stdlib `python3 -I -S -B` C11+ctypes; honest `B2_gru` promotion `t8=0.7288 / t20=0.7918`, with honest disclosure that deterministic `B0_heur` catches `0.850` of rare `STALL_TIMEOUT` runs so both signals complement each other as advisory telemetry behind Tier-0 guards!).

## Steps (<= 14 turns!)
1. **Wire fail-safe live advisory telemetry into `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:**
   - Add a lightweight fail-safe helper that loads `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py` (when both script and `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/model_int8.json` exist; cleanly returns `None` with zero error if absent!) to score the run's `--log` in `<1 ms` (`0` external deps, `0` GPU!).
   - Append a compact 1-line summary in the `[ext_worker_run]` receipt header (e.g., `homing=CONVERGING p_fail=0.14 score=+0.72 (0.2ms)`) while keeping receipt strictly `<= 18 lines`!
2. **Wire fail-safe live advisory telemetry into `$HOME/.local/bin/aletheion-worker-radar`:**
   - For each detected active worker whose cmdline includes `--log <path>` (or known log path), optionally score the live log via `homing_infer.py` (fail-safe: `None` if unavailable/unreadable, `0` crashes, `<= 2 ms`, pure stdlib `-I -S -B` preserved!) and include compact advisory fields `homing_state`, `homing_p_fail`, `homing_score` in `--json` output (and concise tag in HUD/tooltip when `ORBITING`/`DRIFTING`).
3. **Verify ALL Existing Test Suites Stay 100% Green:**
   - Run `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` **`3x -I`** (`54/54` PASS!)
   - Run `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (`0` errors, `0` warnings!)
   - Locate & run `test_worker_radar.py` **`3x -I`** (`52/52`+ PASS! Add 1–2 unit tests verifying fail-safe homing attachment + graceful fallback when checkpoint missing!)
   - Run live `~/.local/bin/aletheion-worker-radar --json` smoke test confirming valid JSON and `<200 ms` total runtime!
4. **Update Shared Ledgers (Append-Only):**
   - Append M1-v2 (`aletheia-homing-cx`) verified ship entry with exact 4-model metrics, `STALL_TIMEOUT` honest caveat, `86.57 KiB` / `0.210 ms` p99, and SHA-256s to `verification/AUDIT_LOG.md`, and mark M1 status `VERIFIED_WIRED_R2_AUDIT_PENDING` in `cartography/EXPERIMENTATION_QUEUE.md`.
5. **Write `<= 18 line` Receipt `scratch/M1_LIVE_WIRE_RECEIPT.md`** summarizing:
   - Exact changes & SHA-256s of `ext_worker_run.py` & `aletheion-worker-radar`.
   - Exact test results (`test_context_hygiene.py` `3x -I`, `agy plugin validate --strict`, `test_worker_radar.py` `3x -I`, live `aletheion-worker-radar --json` output sample).
   - Updated ledger SHA-256s (`AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`).
