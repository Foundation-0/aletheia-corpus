# Task: Close Final P1 & P2 Test Polish Items on M1-v2 (`test_homing_cx.py`) — <=6 turns, <120s!

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, zero retraining, zero raw `/home/` paths.

## Exact 2 Remaining R2 Audit Items (from `verification/reports/M1_V2_R2_AUDIT_SUMMARY.md`)
1. **P1 (`track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:61`):** Actually read `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/test_predictions_aligned.jsonl` (verifying its SHA-256 against `SHA256SUMS`!) and independently re-derive ALL `STAGE_M1_VERDICT.json` held-out test metrics (`AUROC`, `PR-AUC`, `F1` using stored `val` threshold, `Brier`, and `STALL_TIMEOUT` metrics) within `<= 1e-4`!
2. **P2 (`track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py:192`):** Replace the bounds-only tautology in `test_13` with exact non-vacuous assertions pinning the `STALL_TIMEOUT` (`n=20`) slice metrics (verifying exact re-derivation from `test_predictions_aligned.jsonl` AND verifying `B0_heur` catches `>= 0.80` while `B2_gru` weakness `<= 0.05` is explicitly recorded as `advisory_only` in `STAGE_M1_VERDICT.json`!).

## Verify & Log
1. Run `test_homing_cx.py` **`3x -I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS (`0` bare `assert`s)!
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` — PASS!
3. Append a 1-line `S254-M1-R2-CLOSED` receipt entry to `verification/AUDIT_LOG.md` & write `<= 10 line` receipt `scratch/M1_R2_CLOSED_RECEIPT.md` with exact `3x -I` test count, `audit-check` PASS, and SHA-256 of `test_homing_cx.py`.
