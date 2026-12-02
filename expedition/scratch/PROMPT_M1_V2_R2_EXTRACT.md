# Task: Extract M1-v2 R2 Blinded Audit Verdict (<60s, <=3 turns)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. Zero raw `/home/` paths.

1. Run ONE short Python script (`python3 -I -B`) parsing `scratch/M1_V2_R2_AUDIT_muse.log` (JSONL stream) to extract the complete final assistant audit message verbatim.
2. Save the full cleaned audit text to `verification/reports/M1_V2_R2_AUDIT_SUMMARY.md` (replace any raw home paths with `$HOME`).
3. Write a terse **`<= 12 line`** receipt to `scratch/M1_V2_R2_AUDIT_RECEIPT.md` with:
   - Exact `R2_AUDIT_VERDICT` (`PASS | CONDITIONAL | FAIL`)
   - Exact status of each R1 fix (`P0_raw_X`, `P1_null`, `P2_tautology`, `C11_safety`, `parity`, `KG-1..KG-3`)
   - Any remaining defects (P0/P1/P2 + file:line) or `DEFECTS: NONE`
   - SHA-256 of `verification/reports/M1_V2_R2_AUDIT_SUMMARY.md`.
