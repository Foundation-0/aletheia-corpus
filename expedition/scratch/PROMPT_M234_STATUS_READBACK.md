# Task: Ultra-Fast M2/M3/M4 Audit & Verdict Readback (<= 4 turns, < 90s, ZERO edits!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO code edits, ZERO retraining, zero raw `/home/` paths.

## Step (Write & run ONE short Python script via `python3 -I -B`)
1. Parse `scratch/M4_BLIND_AUDIT_vibe.log` (JSON array → extract final assistant text) and save cleaned audit text to `verification/reports/M4_BLIND_AUDIT_SUMMARY.md` (normalizing raw home paths to `$HOME`).
2. Read:
   - `verification/reports/M2_V2_BLIND_AUDIT_SUMMARY.md`
   - `verification/reports/M3_BLIND_AUDIT_SUMMARY.md`
   - `verification/reports/M4_BLIND_AUDIT_SUMMARY.md`
   - `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json`
   - `track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_VERDICT.json`
   - `track-s254-aletheia-micromodels/m4_steelman_lens/STAGE_M4_VERDICT.json`
3. Run a quick read-only test check (`timeout 30 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <test_file>`) on `m2_vacuity_radar/test_vacuity_radar.py`, `m3_operator_fingerprint/test_operator_fingerprint.py`, and `m4_steelman_lens/test_steelman_lens.py` (if present) to capture exact PASS/FAIL count right now.
4. Write a crisp **`<= 18 line`** consolidated receipt to `scratch/M234_STATUS_RECEIPT.md` (5 lines per model: M2-v2, M3, M4):
   - Exact held-out `test` winner numbers vs baselines (`B0`, `B1`, `B2`, `M*`) + params / INT8 MiB / p99 ms / `KG-1..KG-3`
   - Exact blinded audit verdict (`PASS | CONDITIONAL | FAIL`) + every open P0/P1/P2 defect (or `NONE`)
   - Exact current `test_*.py` PASS/FAIL status & SHA-256 of `M4_BLIND_AUDIT_SUMMARY.md`.
