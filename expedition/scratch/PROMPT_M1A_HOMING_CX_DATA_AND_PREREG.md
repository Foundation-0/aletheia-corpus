# Task: Stage M1a — Preregister 6-Model Micro-Model Fleet (Track S254 / EXP-Q122) & Build Leak-Free Numeric Trajectory Dataset for M1 (`aletheia-homing-cx`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero multi-GB weight loads, zero raw `/home/` paths in any file.

## Speed Discipline (CRITICAL — finish in <180s)
Write and run Python scripts for batch scanning/parsing instead of inspecting log files turn-by-turn.

## 1. Create Track Directory & Freeze Full 6-Model Preregistration
Create `track-s254-aletheia-micromodels/PREREG_M1_M6.md` preregistering our 6-model Apache-2.0 clean-room micro-model roadmap (strictly ordered M1 → M6, every model CPU-only at inference, `0` GPU contention, Tier-0 formal invariants never replaced by neural inference, honest Law-3 null baselines & strict `KG-1..KG-4` kill gates):
- **M1 `aletheia-homing-cx`**: `~50K–250K` params, `<=1.0 MiB` INT8, `<0.5–2.0 ms` pure-stdlib CPU inference (`0` PyTorch/NumPy at runtime). Continuous-time `SO(2)` ring-phase + gated vector path integrator predicting early-warning `P(stall / RC=53 / RC=55 / timeout / error)` and `homing_state` (`CONVERGING`, `ORBITING`, `DRIFTING`, `UNCERTAIN`) from live worker telemetry streams. Wires into `ext_worker_run.py` + `aletheion-worker-radar`.
- **M2 `aletheia-vacuity-radar`**: `~15M–23M` i8, `<=20 MiB`, `<15 ms` CPU. Pre-council code/diff span detector for 12 adversarial vacuity classes + explicit `CLEAN/UNCERTAIN` abstention head (trained on `AUDIT_LOG.md` catches + `aletheia mutate` mutants + prover escapes).
- **M3 `aletheia-operator-fingerprint`**: `~15M–20M` i8, `<=20 MiB`, `<10 ms` CPU. Domain-stripped contrastive mathematical operator embedder adversarially anti-aligned to Law-5 vocabulary smuggling (`SOP-19` & `SOP-22`).
- **M4 `aletheia-steelman-lens`**: `~20M` i8, `<=22 MiB`, `<20 ms` CPU. Dual-head `(claim, excerpt)` classifier separating `PROTOTYPE_FRICTION` vs `REAL_OBSTRUCTION` + `SCOPE_INFLATION`.
- **M5 `aletheia-lean-triage`**: `~10M–20M` i8, `<=18 MiB`, `<10 ms` CPU. Lean 4 goal-state router paired with existing local `aletheia-prover-0.5b` (`lake env lean + #print axioms`, `0` false accepts) for `S244`/`S246`/`S250` + `discopy-next`.
- **M6 `aletheia-harness-oracle`**: `~5M–15M` i8, `<=15 MiB`, `<5 ms` CPU. Multi-CLI router + turn/timeout/batch-script predictor + semantic H4 risk scorer strictly vetoed by Tier-0 `hooks/hygiene_core.py`.

## 2. Build Real, Privacy-Clean, Chronological Trajectory Dataset for M1 (`aletheia-homing-cx`)
Write `track-s254-aletheia-micromodels/m1_homing_cx/build_dataset.py` (stdlib-only, `3x -I` clean, `0` bare `assert`s, `O_NOFOLLOW`/safe reads) and run it with `python3 -I -B`:
1. Discover ALL completed worker run logs across:
   - `$HOME/Projects/expedition/scratch/*.log`
   - `$HOME/.gemini/antigravity-cli/brain/*/.system_generated/tasks/task-*.log` (filter strictly to external worker / harness runs or long-running command tasks `>= 10s` or `>= 1 KiB` with an unambiguous terminal exit code / outcome; exclude trivial `<2s` shell one-liners!).
2. For EVERY qualifying run, parse ONLY **anonymized numeric time-series windows** (NEVER emit raw prompts, code snippets, file paths, or secrets — 100% Apache-2.0 publishable!):
   - Extract exact ground-truth outcome from log headers/footers/exit codes:
     - `outcome_class`: `OK` (`rc=0` and no timeout/max-turns/abort), `STALL_TURNS` (`rc=53` / max session turns), `STALL_WALL` (`rc=55` / wall-clock timeout / killed), `FAIL_OTHER` (`rc not in {0, 53, 55}` / error / 429 / OOM / deferred).
     - Binary target `y_stall_or_fail` (1 if `STALL_TURNS` or `STALL_WALL` or `FAIL_OTHER`, 0 if `OK`) AND binary target `y_stall` (1 if `STALL_TURNS` or `STALL_WALL`, 0 otherwise).
     - Exact run timestamp (from file header `Created At:` or mtime) so we enforce a **strictly chronological split**: oldest `65%` train, next `15%` val, newest `20%` held-out test (ZERO future leakage!).
   - Slice each log into `T = 20` sequential prefix bins (5%, 10%, ..., 100% of logged lines/events — plus early-prefix slices `<= 40%` for early-warning evaluation!) computing **strictly causal prefix-only numeric features** (zero future normalization or global length leakage! Use raw observable rate/ratio/entropy/delta features that exist LIVE while a task is still running!):
     - `cum_bytes_log1p`, `delta_bytes_log1p`, `cum_lines_log1p`, `delta_lines_log1p`
     - `tool_call_delta`, `tool_call_cum_log1p`, `write_event_delta`, `read_event_delta`, `shell_event_delta`
     - `unique_line_ratio` (novelty vs repetition in window), `bigram_repeat_ratio` (loop/thrash detector!), `char_entropy` (Shannon entropy of window), `line_len_mean_log1p`, `line_len_std_log1p`
     - `error_token_delta` (timeouts/retries/tracebacks/429s/errors in window), `json_struct_ratio`, `bytes_per_line_ratio`, `velocity_ratio` (current window bytes / running mean window bytes — detects deceleration/stall!), `burstiness`
     - IMPORTANT: Double-check ZERO target leakage! Do NOT include any terminal footer line (`Command exited with code`, `Run aborted`, `Reached max session turns`, `[ext_worker_run]`) inside ANY feature window (`t = 1..20`)! Strip terminal wrapper lines BEFORE slicing into causal trajectory windows!
3. Write clean anonymized dataset to `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories.jsonl` (keep large data outside `expedition/` so `expedition/` stays lean) and write compact summary & SHA-256 manifest to `track-s254-aletheia-micromodels/m1_homing_cx/dataset_manifest.json`!
4. Write unit tests `track-s254-aletheia-micromodels/m1_homing_cx/test_build_dataset.py` verifying:
   - Strict causality (no footer/exit-code token leakage into any window — real R5 negative control!)
   - Strict chronological split monotonicity (`max(train_ts) <= min(val_ts) <= max(val_ts) <= min(test_ts)`)
   - Zero raw paths / zero text strings in exported JSONL (`schema` strictly numeric + anonymized SHA ID + enum labels)
   - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!

## 3. Update Ledgers (Append-Only)
- Append `M1..M6` breakdown under `EXP-Q122` (`Track S254`) in `cartography/EXPERIMENTATION_QUEUE.md` and timestamped `PREREG-S254-M1-M6` SHA-256 entry in `verification/AUDIT_LOG.md`.

## 4. Required Final Receipt (`<= 18 lines`)
Write `scratch/M1A_HOMING_CX_DATA_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Exact `N_runs` mined, source breakdown (`scratch/*.log` vs `tasks/*.log`), class distribution (`OK`, `STALL_TURNS`, `STALL_WALL`, `FAIL_OTHER`), chronological split counts (`train/val/test`) & date boundaries.
- Causal anti-leakage & `3x -I` test results (`PASS/FAIL`, exact test count).
- Assessment of statistical power for M1b training (whether `N_runs` & positive class count are strong enough for `KG-1` + any data augmentation or additional log sources on disk like `transcript.jsonl` / `swarm` logs if needed).
- SHA-256s of `PREREG_M1_M6.md`, `build_dataset.py`, `dataset_manifest.json`, and `trajectories.jsonl`.
