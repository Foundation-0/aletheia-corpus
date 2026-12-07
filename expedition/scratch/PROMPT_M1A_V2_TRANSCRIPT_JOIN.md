# Task: Stage M1a-v2 — Recover Ground-Truth Exit Codes via `transcript.jsonl` Join for `aletheia-homing-cx`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero multi-GB weight loads, zero raw `/home/` paths in any file.

## Context (Exact Law-2 Prototype Friction Caught in M1a)
In M1a (`track-s254-aletheia-micromodels/m1_homing_cx/build_dataset.py`), 7,117 `tasks/task-*.log` files were excluded because raw stdout `task-*.log` files do NOT print `"Command exited with code 0"` — only tracebacks appeared in stdout, skewing the dataset to `537 FAIL_OTHER / 19 OK / 12 STALL`.

The exact ground-truth exit codes (`Command exited with code 0`, `code 53`, `code 55`, `code 1`, `429`, `OOM`, `killed`, etc.) live in each brain directory's `transcript.jsonl` (and `transcript_full.jsonl` when truncated) as system messages (`Task id "<conv>/task-<id>" finished with result: Command exited with code <N>` or `ext_worker_run` `rc=<N>` lines) AND in `scratch/*_RECEIPT.md`!

## 1. Upgrade `track-s254-aletheia-micromodels/m1_homing_cx/build_dataset.py` (Single Fast Batch Script)
Upgrade `build_dataset.py` (pure Python stdlib, `0` bare `assert`s, `O_NOFOLLOW`/safe reads) to:
1. Scan ALL `$HOME/.gemini/antigravity-cli/brain/*/.*/*.jsonl` — specifically `$HOME/.gemini/antigravity-cli/brain/*/.system_generated/logs/transcript.jsonl` (streaming line-by-line so peak RAM stays `<100 MiB`!).
   - Build a ground-truth map `task_outcomes[(conv_id, task_id)] = {rc, outcome_class, elapsed_s, has_stall_marker, source}` by parsing:
     - `Task id "<conv>/task-<N>" finished with result:` + `Command exited with code <RC>`
     - `[ext_worker_run] cli=... rc=<RC> elapsed=<E>s log=...` (also maps `scratch/<name>.log` -> exact `rc`, `elapsed_s`!)
     - `Run aborted: wall-clock budget` / `Reached max session turns` / `rc=53` / `rc=55` / `TimeoutExpired` / `DEFERRED_RAM_GUARD` / `OOM` / `429`!
   - Also pair any `scratch/*.log` with its sibling `*_RECEIPT.md` or `transcript.jsonl` `[ext_worker_run]` line so EVERY `scratch/*.log` gets its exact `rc`!
2. Join `task_outcomes` onto ALL `.system_generated/tasks/task-*.log` (`>= 512 B` or `elapsed >= 5s`) and `scratch/*.log`!
   - Categorize cleanly into:
     - `OK`: `rc == 0` AND no abort/stall/error-deferral
     - `STALL_TIMEOUT`: `rc in {53, 55, 124, 137, 143}` OR explicit wall-clock/max-turns/timeout/killed stall marker
     - `FAIL_NONZERO`: `rc not in {0, 53, 55, 124, 137, 143}` (or trailing unhandled exception when no `rc=0`)
   - Emit TWO clear binary targets on EVERY record:
     - `y_fail_or_stall`: `1` if `outcome_class != "OK"` else `0` (predicts ANY non-zero failure or stall early!)
     - `y_stall`: `1` if `outcome_class == "STALL_TIMEOUT"` else `0` (predicts turn/wall-clock stalls specifically!)
   - Also record `is_agent_worker` (`1` if log came from an external CLI / harness / `ext_worker_run` / `scratch/*.log`, `0` if general long background command) so M1b can evaluate BOTH overall AND specifically on agent-worker runs!
3. **Strict Anti-Leakage & Causality (MANDATORY):**
   - Strip ALL terminal wrapper/footer lines (`Command exited with code`, `[ext_worker_run]`, `Run aborted`, `Reached max session turns`, `Completed At:`) BEFORE slicing into `T = 20` strictly causal prefix windows!
   - Compute ONLY raw causal prefix features (19+ numeric features, zero future-length normalization, zero raw text/paths/secrets in exported JSONL).
   - Enforce **strictly chronological split** (`65% train / 15% val / 20% test` by run `timestamp_utc`, strictly monotonic `max(train_ts) <= min(val_ts) <= max(val_ts) <= min(test_ts)`).
4. Export to `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories_v2.jsonl` and update `track-s254-aletheia-micromodels/m1_homing_cx/dataset_manifest.json` with full per-split (`train`/`val`/`test`) class counts (`OK`, `STALL_TIMEOUT`, `FAIL_NONZERO`), `is_agent_worker` breakdown, date boundaries, and SHA-256s!

## 2. Re-Verify `test_build_dataset.py` (`3x -I`)
- Update `track-s254-aletheia-micromodels/m1_homing_cx/test_build_dataset.py` to test the `transcript.jsonl` join, footer-strip causality (`R5` negative controls: swapping terminal footer cannot change ANY window feature; altering suffix `t > k` cannot change prefix `<= k`), chronological monotonicity, zero-text/zero-path schema compliance, and deterministic bit-identical rebuilds.
- Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL must PASS!

## 3. Required Final Receipt (`<= 18 lines`)
Write `scratch/M1A_V2_HOMING_CX_DATA_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Exact `N_runs` recovered (vs M1a's 568), breakdown (`tasks/*.log` joined via `transcript.jsonl` vs `scratch/*.log`, and `is_agent_worker` count).
- Exact per-split class counts (`train`, `val`, `test`: `OK` / `STALL_TIMEOUT` / `FAIL_NONZERO`) + date boundaries.
- Statistical power verdict for M1b training (`READY_FOR_M1B` vs `BLOCKED`, stating which target(s) `y_fail_or_stall` and/or `y_stall` have `>=30` positives in train & non-degenerate val/test!).
- `3x -I` test count & result + SHA-256s of `build_dataset.py`, `dataset_manifest.json`, and `trajectories_v2.jsonl`.
