# Task: Stage M1-v2 — Fix All P0/P1/P2 Audit Defects + C11 `<0.2 ms` Pure-Stdlib Kernel for `aletheia-homing-cx`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`), `WEIGHTS=0` in `expedition/` (all weights + compiled `.so` binary or build script artifacts outside `expedition/` or clean build under `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` — remember NO `.elf`/`.so` binaries left in `expedition/` per workspace hygiene!). Zero raw `/home/` paths. Do NOT touch `build_dataset.py` or shared ledgers yet.

## Exact Audit Defects to Fix (Read `verification/reports/M1_COUNCIL_SYNTHESIS.md` First!)
1. **P0 Raw-X Test Evaluation Bug (`train_homing_cx.py` lines ~245 & ~417):**
   - `horizon_table` fed UNSTANDARDIZED `arr[test][X]` into the standardized `B2_gru` and `CX_homing` neural models, corrupting ALL `B2`/`CX` tables, `STALL_TIMEOUT` slice, and `KG-2` lift (`live standardized GRU fixture already jumped to t8=0.7333 / t20=0.7954`, +0.2564 AUROC!).
   - **Fix:** Standardize ALL `train`, `val`, and `test` inputs using strictly **`train`-fit `(mean, std)`** before EVERY neural evaluation (`t=4, 8, 12, 20`, `STALL_TIMEOUT`, and parity export!). Re-train cleanly (3 seeds `[42, 137, 2026]`) and honestly promote whichever verified model (`CX_homing` vs `B2_gru` vs `B1_logreg`) wins on `val`!
2. **P1 Shuffled-Label Null Fix:**
   - Train the R5 shuffled-label null using the **exact same promoted architecture** on shuffled `train` labels (fit strictly on `train` scaler — NEVER test-fit!) and score on `test` (verify AUROC collapses to `~0.50` < `0.58`).
3. **P0 Parity & Stale Export Fix:**
   - Synchronize `train_homing_cx.py` INT8 export + `homing_infer.py` equations so live PyTorch FP32 vs INT8 `homing_infer.py` parity is `max_abs_err <= 0.015` (and INT8 reference vs live INT8 agrees to `<= 1e-5`!), regenerating `model_int8.json`, `config.json`, and `SHA256SUMS` inside `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` cleanly.
4. **KG-3 Latency Fix (`8.2 ms → <= 0.5 ms` p99!) via Clean C11 `ctypes` Kernel (Zero External Python Deps!):**
   - Write a clean, minimal C11 kernel `track-s254-aletheia-micromodels/m1_homing_cx/homing_cx_kernel.c` (strictly `-std=c11 -O3 -Wall -Wextra -Werror`, zero UB!).
   - Compile shared library ONLY to `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/libhoming_cx.so` (NEVER place `.so` / ELF binaries inside `$HOME/Projects/expedition/` — `audit-check` bans `\x7fELF` in workspace!).
   - Also compile & run an ASan+UBSan self-test in `/tmp/` (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `stderr == ""`, delete `/tmp` test binary afterward!).
   - In `homing_infer.py` (100% pure Python stdlib — MUST pass `python3 -I -S -B`!), load `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/libhoming_cx.so` via stdlib `ctypes` (verifying its SHA-256 against `SHA256SUMS` + `O_NOFOLLOW`!), falling back bit-identically (`<= 1e-6`) to pure Python if `.so` is absent!
   - Benchmark p50/p95/p99 latency on 200 real test trajectories (full 20-step AND single-step streaming) under `python3 -I -S -B` — verify **`p99 <= 2.0 ms`** (expect `<0.3 ms`!).
5. **P2 Test & Hygiene Fixes:**
   - Fix `test_13` tautology (`test_homing_cx.py:191-197`) so it runs a genuine domain-valid R5 check; enforce strict chronological `<` gap in `train_homing_cx.py:110-111`; verify `0` bare `assert`s, `0` raw `/home/` paths, `0` ELF/weight files in `track-s254-aletheia-micromodels/m1_homing_cx/`.
   - Ensure ALL `STAGE_M1_VERDICT.json` metrics are independently re-derived from saved `test_predictions_aligned.jsonl` inside `test_homing_cx.py` (`<= 1e-4`)!

## Verification Gates (ALL MUST PASS!)
1. `test_homing_cx.py` **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS (`0` fails, `0` skips!).
2. `python3 -I -S -B track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py --log scratch/M2A_VACUITY_CORPUS_qwen.log` — PASS, valid JSON, `<2 ms`!
3. ASan+UBSan C11 kernel test (`-fno-sanitize-recover=all`, `stderr == ""`) — PASS!
4. `sha256sum -c SHA256SUMS` in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` — ALL OK!
5. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — PASS (`0` ELF, `0` bare asserts, `0` leaks)!

## Final Artifacts & Receipt (`<= 18 lines`)
Update `STAGE_M1_VERDICT.json`, `STAGE_M1_REPORT.md`, and write `scratch/M1_V2_REPAIR_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Corrected 4-model test table (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`) at `t=8` and `t=20` (AUROC, PR-AUC, F1, Brier) + unseen `STALL_TIMEOUT` slice.
- Promoted model params, INT8 KiB, C11+ctypes pure-stdlib p50/p95/p99 ms, C11 vs Python & FP32 parity `max_abs_err`, exact `KG-1..KG-3` verdicts.
- `3x -I` + ASan/UBSan + `audit-check` + `SHA256SUMS` results + SHA-256s.
