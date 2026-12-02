# Task: Fast M1 Council & Kill-Gate Synthesis (<90s, <=8 turns)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, zero raw `/home/` paths, do NOT retrain or edit M1 code or OS scripts yet.

## Steps (Write ONE short Python parser script and run it in 1 turn!)
1. Parse in ONE Python script (`python3 -I -B`):
   - `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_VERDICT.json` (extract ALL 4-model test metrics at `t=4/8/12/20` + `STALL_TIMEOUT` slice, exact `KG-1..KG-3` pass/fail reasons, promoted model params, INT8 KiB, pure-stdlib p50/p99 ms, parity err).
   - `scratch/M1_BLIND_AUDIT_vibe.log` (JSON array → extract final assistant message text / `AUDIT_VERDICT` & ALL listed P0/P1/P2 defects).
   - `scratch/M1_BLIND_AUDIT_muse.log` (JSONL stream → extract final assistant message text / `AUDIT_VERDICT` & ALL listed P0/P1/P2 defects).
   - Also run `python3 -I -B track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py` & `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` ONCE to capture exact current mechanical test status!
2. Write clean full synthesis to `verification/reports/M1_COUNCIL_SYNTHESIS.md` including:
   - Complete 4-model test table (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`)
   - Exact `KG-1`, `KG-2`, `KG-3` verdicts and why any gate failed/passed
   - Both independent audit verdicts + every P0/P1/P2 defect caught
   - **Law-2 Diagnosis:** Is any M1 kill-gate failure **prototype friction** (repairable architectural/feature/calibration/speed bug) OR a **real structural obstruction** (e.g., linear/heuristic already near Bayes limit on static bin features — requiring real timestamp/delta-t or token-level telemetry)?
3. Write a terse **`<= 18 line`** receipt to `scratch/M1_COUNCIL_SYNTHESIS_RECEIPT.md` summarizing:
   - Exact 4-model `t=8` and `t=20` AUROC/F1 + `STALL_TIMEOUT` slice
   - Exact `KG-1`, `KG-2`, `KG-3` verdicts + exact numbers (size KiB, latency ms, parity err)
   - Both independent audit verdicts (`PASS`/`CONDITIONAL`/`FAIL`) + top P0/P1 defects
   - Mechanical test (`test_homing_cx.py` + `audit-check`) status
   - Crisp Law-2 verdict (`REPAIRABLE_M1_V2` with exact fix vs `HONEST_FALSIFIED_OBSTRUCTION`) + SHA-256 of `verification/reports/M1_COUNCIL_SYNTHESIS.md`.
