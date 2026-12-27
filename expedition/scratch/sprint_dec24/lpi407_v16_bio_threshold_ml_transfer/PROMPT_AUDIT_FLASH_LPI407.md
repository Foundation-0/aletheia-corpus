# Independent Blinded Technical & Formal Verification Audit

You are performing a strict, independent, blinded verification audit of the research deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/deliverable`

Write your final verdict report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/AUDIT_FLASH_LPI407_VERDICT.md`

## Mandatory Isolation & Hygiene Rules
- **DO NOT** modify anything inside the source `deliverable/` directory.
- Copy the entire `deliverable/` directory (excluding `.lake/` and `__pycache__/`) to an isolated SSD work directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi407`
  with `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi407/tmp` (NEVER use `/tmp`).
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- NEVER run `leanchecker --help`, `pkill`, or `killall`.
- At the end of the audit (after writing the verdict file), remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi407` cleanly (`chmod -R u+w ... && rm -rf ...`).

## 7 Required Verification Gates (ALL MUST PASS FOR `PASS` VERDICT)
1. **Manifest & Artifact Integrity:**
   - Run `(cd <work>/deliverable && sha256sum -c SHA256SUMS)` — confirm 100% `OK` and exact file count.
   - Verify `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Confirm zero `.html` files, zero `__pycache__`, and zero `/home/` paths anywhere in shipped deliverable files.
2. **Clean-Room Lean 4 Build & Independent Axiom Audit:**
   - Inside `<work>/deliverable/lean`, run `lake build` (RC=0, zero warnings/errors) and run `./check.sh` (or `$HOME/.local/bin/leanchecker --fresh` on library modules — NEVER pass `--help` to `leanchecker`!).
   - Run an independent `#print axioms` verification across all theorems in `Transfer.lean`, `Transfer/*.lean`, and `Transfer/Source/*.lean` confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms (report exact new-theorem count, total-theorem count, and axiom-free count, checking against `FINDINGS.md` and `lean_replay.txt`).
3. **Independent Zero-Shared-Code Statistical & Oracle Recomputation (R4 Parity):**
   - Run `check_modes.py`, `replay.py`, and `verify_exact_oracle.py` across all three Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming RC=0, zero warnings, zero bare `assert` statements in production/check scripts, and byte-identical CSV/replay outputs vs shipped CSVs (`contrasts.csv`, `pairs.csv`, `routing.csv`, `drift.csv`, `sequence.csv`, `groups.csv`, `modules.csv`, `oracle_replay.txt`, `mode_checks.json`).
   - Write your OWN independent short Python script (`<work>/indep_check.py`, stdlib `csv`/`fractions`/`math` only) to recompute directly from the raw CSVs ALL 20 contrasts' win/loss/tie counts, exact two-sided sign-test p-values, exact Holm-Bonferroni adjusted p-values across the preregistered family, domain totals (`62/2/16`, `55/0/25`, `49/15/16`, `48/0/32`, `214/17/89`), and every numerical fraction quoted in `FINDINGS.md` and `BIO_THRESHOLD_ML_TRANSFER_REPORT.md` (e.g., `91/100`, `900/109`, `10/19`, step 18 vs 19, `44` vs `37`, `229` vs `230`, `15/16`, `0 -> 242/2048`, `1/12`, `9/16`, `6,144`).
4. **Claim-to-Evidence & Anchor Audit:**
   - Check EVERY numerical claim, table entry, Lean theorem citation, and directional statement in `FINDINGS.md`, `BIO_THRESHOLD_ML_TRANSFER_REPORT.md`, and `README.md` against the raw CSVs, Lean files, and `PREREGISTRATION.json`.
   - Flag ANY discrepancy, rounded-vs-exact mismatch, swapped direction, or broken link (`file:line` exact!).
5. **External Prose & Hygiene Gate (`apros`):**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/BIO_THRESHOLD_ML_TRANSFER_REPORT.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/README.md --dupes --strict
     ```
   - Confirm `0` failures and `0` warnings on all three files.
   - Scan all deliverable files for zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero em-dashes (U+2014), and zero `/home/` paths.
6. **Honest Scope, Novelty (`N0`/`N1`) & Boundary Accounting:**
   - Confirm that negative, reversed, and missed-forecast results are honestly stated (two-block saturation defeat of hub cut, missed saturation forecast, noisy-coupling timing 7/9 reversal, finite-batch 15/16 wipeout at 229/230, mixing/40%-cost reversal of group rescue, synthetic-only scope, accurate `N0`/`N1` tags).
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi407` cleanly.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/AUDIT_FLASH_LPI407_VERDICT.md` (`<= 45` lines) with:
     - Top line: `VERDICT: PASS` (only if 7/7 gates pass with 0 defects) or `VERDICT: FAIL` (with exact defect list & `file:line`).
     - Concise 7-row gate summary table with exact counts.
