You are finalizing a BLINDED European independent audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/` and writing:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_blind_audit_cm_asd_receipt.txt` (compact `<= 14`-line receipt)

FAST COMPLETION INSTRUCTION (MUST FINISH IN <= 2 MINUTES — DO NOT RE-DO SLOW AUDITS!):
- Your own independent verification script `/var/tmp/blind_eu_cm_asd_check.py` (`7,369 B`) is ALREADY written on disk, and `/var/tmp/qwen_cm_asd_checker.out` ALREADY holds `leanchecker RC=0`.
- Step 1 (5s): Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /var/tmp/blind_eu_cm_asd_check.py` to capture the exact independent probe outputs.
- Step 2 (5s): Read ONLY `scratch/track1a_cm_asd/FINDINGS.md` (heading/key lines) + `lean.log` / `replay.log` if needed for exact line anchors. Do NOT run `lake build`, `leanchecker`, or slow Python loops!
- Step 3 (IMMEDIATE): Write the complete blinded audit report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md` and receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_blind_audit_cm_asd_receipt.txt`.

STRICT BLINDING & HYGIENE:
- ZERO AI model, vendor, tier, CLI, or agent names anywhere in `BLIND_AUDIT_CM_ASD_ALLR.md`.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`) in `BLIND_AUDIT_CM_ASD_ALLR.md` (use relative paths like `track1a_cm_asd/FINDINGS.md`).
- Include:
  - Overall Verdict (`PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`)
  - Explicit BLOCKING issues (or `NONE`) and MINOR / SCOPE NOTES (including exact Lean `CmAsdCore.lean` vs prose proof boundary, e.g., `7 [] + 5 [propext]`, `poisson` constant-mode numerator identity vs full $PF=-4y$, and noting that the inert-prime staircase `floor(5r/2)-2` + `Q_a^(2) Q_a^(1) >= 3r-4` in `probe_inert_digit.py` are clearly labeled empirical conjectures, not proved theorems)
  - Exact output summary from `/var/tmp/blind_eu_cm_asd_check.py`
  - Honest Law-4 novelty & scope rating (`N0`/`N1`/`N2`) and exact prerequisites before Paper v3 or Palomar submission.
