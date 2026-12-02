# Task: 2-Turn Pure-Python Extraction of M2/M3/M4/M5 Blinded Audit Logs (< 60s, ZERO code edits!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO code/verdict edits, zero raw `/home/` paths.

## STRICT 2-TURN PLAN
- **Turn 1:** Write and run ONE short Python script (`python3 -I -B`) parsing these 4 blinded audit logs (handling both JSON-array and JSONL formats cleanly, normalizing any raw home path to `$HOME`):
  1. `scratch/M2_V2_R2_AUDIT_vibe.log` → `verification/reports/M2_V2_R2_AUDIT_SUMMARY.md`
  2. `scratch/M3_R2_AUDIT_vibe.log` → `verification/reports/M3_R2_AUDIT_SUMMARY.md`
  3. `scratch/M4_R2_AUDIT_vibe.log` → `verification/reports/M4_R2_AUDIT_SUMMARY.md`
  4. `scratch/M5_BLIND_AUDIT_muse.log` → `verification/reports/M5_BLIND_AUDIT_SUMMARY.md`
  Print the final verdict block of each of the 4 files to stdout.
- **Turn 2:** Write ONE crisp **`<= 18 line`** consolidated receipt to `scratch/M2345_R2_AUDITS_RECEIPT.md` listing for each of **M2-v2, M3, M4, M5**:
  - Exact verdict (`PASS | CONDITIONAL | FAIL`)
  - Exact check statuses (`consistency`, `zero_leakage`, `aligned_rederivation`, `int8_safety`, `r5_controls`, `doc_rigor`)
  - Exact list of EVERY remaining P0/P1/P2 defect (`file:line`) or `DEFECTS: NONE`
  - SHA-256 of each of the 4 saved `verification/reports/*_SUMMARY.md` files.
