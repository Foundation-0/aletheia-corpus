# Task: M1-v2 Execute & Verify Finisher — Compile C11 Kernel, Run `train_homing_cx.py`, `3x -I`, & Emit Receipt (<=10 turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`), `WEIGHTS=0` & `ELF=0` in `$HOME/Projects/expedition/` (ALL `.so` / weights live ONLY in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/`!). Zero raw `/home/` paths. Do NOT touch `build_dataset.py` or shared ledgers.

## Context
The prior run ALREADY wrote `homing_cx_kernel.c` (`5,708 B`) and edited M1-v2 files, timing out right before running `train_homing_cx.py` and the tests!

## Steps (STRICT <=10 turns — do NOT rewrite working code!)
1. In ONE command inspect `ls -la track-s254-aletheia-micromodels/m1_homing_cx/ $HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` and verify `train_homing_cx.py` uses standardized `X` for `B2_gru` and `CX_homing` on `test` (`horizon_table` P0 fix) and saves `test_predictions_aligned.jsonl`.
2. Compile `track-s254-aletheia-micromodels/m1_homing_cx/homing_cx_kernel.c` with `gcc -std=c11 -O3 -fPIC -shared -Wall -Wextra -Werror -o $HOME/hf-releases/aletheia-micromodels/m1-homing-cx/libhoming_cx.so ... -lm`, AND run an ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `stderr == ""`) test in `/tmp/test_homing_c11` (delete `/tmp/test_homing_c11` right after!).
3. Run `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B track-s254-aletheia-micromodels/m1_homing_cx/train_homing_cx.py` ONCE synchronously to regenerate `STAGE_M1_VERDICT.json`, `model_int8.json`, `config.json`, `test_predictions_aligned.jsonl`, and `SHA256SUMS` (including `libhoming_cx.so` SHA!).
4. Run ALL verification gates (fix ONLY tiny broken test assertions if needed — NEVER fake or weaken a check!):
   - `test_homing_cx.py` **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS (`0` fails, `0` tautologies)!
   - `python3 -I -S -B track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py --log scratch/M2A_VACUITY_CORPUS_qwen.log` — PASS, valid JSON, `<2.0 ms`!
   - `(cd $HOME/hf-releases/aletheia-micromodels/m1-homing-cx && sha256sum -c SHA256SUMS)` — ALL OK!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — PASS (`0` ELF, `0` bare asserts, `0` leaks)!
5. Update `STAGE_M1_REPORT.md` & write `scratch/M1_V2_REPAIR_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Corrected 4-model test table (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`) at `t=8` and `t=20` (AUROC, PR-AUC, F1, Brier) + unseen `STALL_TIMEOUT` slice.
   - Promoted model params, INT8 KiB, C11+ctypes `python3 -I -S -B` p50/p95/p99 ms, C11 vs Python & FP32 parity `max_abs_err`, honest `KG-1..KG-3` verdicts.
   - `3x -I` + ASan/UBSan + `audit-check` + `SHA256SUMS` PASS + SHA-256s.
