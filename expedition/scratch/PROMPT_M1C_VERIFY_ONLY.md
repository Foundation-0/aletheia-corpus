# Task: Fast M1c Verification & Receipt — `aletheia-homing-cx` (<180s, <=10 turns)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`. Do NOT retrain models or touch `build_dataset.py` or shared ledgers.

## Context
The prior run already trained all 4 models and exported:
- `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_VERDICT.json` (`16,447 B`)
- `track-s254-aletheia-micromodels/m1_homing_cx/homing_infer.py` (`16,383 B`)
- `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` INT8 weights + `SHA256SUMS`

## Steps (<=10 turns!)
1. Inspect `track-s254-aletheia-micromodels/m1_homing_cx/` & `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` and read `STAGE_M1_VERDICT.json`.
2. Ensure `test_homing_cx.py` exists (`0` bare `assert`s) covering parity (`max_abs_err <= 0.02`), `R5` shuffled-label null, `R5` 1-byte corrupted checkpoint SHA fail-closed, `R5` prefix-causality invariance (`t=8` unchanged by suffix mutations), and `python3 -I -S -B` zero-dep stdlib isolation check. Run **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` + `sha256sum -c SHA256SUMS` in `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` — ALL PASS!
4. Write/complete `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_REPORT.md` (clean Law-4/Law-5 technical report, zero raw `/home/` paths).
5. Write `scratch/M1B_HOMING_CX_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Exact 4-model held-out chronological `test` (`1,677` runs) table (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`) at `t=8 (40%)` & `t=20 (100%)` (AUROC, PR-AUC, F1, Brier) + unseen `STALL_TIMEOUT` (`20` runs) slice AUROC & Recall@FPR<=10%.
   - Promoted model name, params, INT8 size (`KiB`), pure-stdlib `python3 -I -S -B` p50/p99 latency (`ms`), PyTorch FP32 parity `max_abs_err`, honest `KG-1..KG-3` verdicts.
   - `3x -I` + `R5` + `audit-check` + `SHA256SUMS` results + SHA-256s of `STAGE_M1_VERDICT.json`, `STAGE_M1_REPORT.md`, `homing_infer.py`, and INT8 checkpoint.
