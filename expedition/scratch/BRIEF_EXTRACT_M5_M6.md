# Task: Extract Completed M5 R2 & M6 Blinded Audit Logs (Read-Only, Zero Source Edits)

Work strictly as ONE agent. Do NOT edit any files inside `$HOME/Projects/expedition/track-s254-aletheia-micromodels/`.
Use `PYTHONDONTWRITEBYTECODE=1`. Never write raw user home paths into any markdown or JSON outputs (use `$HOME/...` or relative paths).

## Objectives
1. Write and run a single fast pure-Python parser script `$HOME/Projects/expedition/scratch/parse_m5_m6_audits.py` to inspect:
   - `$HOME/Projects/expedition/scratch/M5_R2_AUDIT_vibe.log`
   - `$HOME/Projects/expedition/scratch/M6_BLIND_AUDIT_vibe.log`
   - `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json`
   - Directory listings & sizes of `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/` and `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/` (if present).
   Note: The `.log` files may contain a JSON array, JSONL messages, or plain text wrapped with tool/assistant blocks. Robustly extract the final assistant response text (and wall time / RC if recorded), preserving ALL findings verbatim.
2. Write `$HOME/Projects/expedition/verification/reports/M5_R2_AUDIT_SUMMARY.md`:
   - Full verdict (`PASS` / `CONDITIONAL` / `FAIL`), rigor gate statuses, exact counts and descriptions of any P0/P1/P2 findings, and source log SHA-256.
3. Write `$HOME/Projects/expedition/verification/reports/M6_BLIND_AUDIT_SUMMARY.md`:
   - Full verdict, rigor gate statuses, EVERY P0/P1/P2 finding with exact `file:line` references and remediation checklist, plus key `STAGE_M6_VERDICT.json` metrics (winner, baselines, KG-1..KG-3, param count, INT8 size, latency, honest caveats) and source SHAs.
4. Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/M5_M6_AUDIT_READBACK_RECEIPT.md` containing:
   - M5 R2 final verdict + P0/P1/P2 counts
   - M6 R1 final verdict + P0/P1/P2 counts + terse 1-line-per-defect list (if any)
   - M6 winner, test metrics, INT8 size, latency, and KG-1..KG-3 status
   - Files present in `m6_harness_oracle/` (checking whether `STAGE_M6_REPORT.md` or `SHA256SUMS` exists yet)
   - Exact SHA-256 (12+ hex chars) of all 3 written files.
5. Verify zero raw home paths in all 3 written files, then finish immediately.
