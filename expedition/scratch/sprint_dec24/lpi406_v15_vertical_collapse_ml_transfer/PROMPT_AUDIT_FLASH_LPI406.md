# Independent Blinded Technical & Formal Verification Audit

You are performing a strict, independent, blinded verification audit of the research deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/deliverable`

Write your final verdict report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/AUDIT_FLASH_LPI406_VERDICT.md`

## Mandatory Isolation & Hygiene Rules
- **DO NOT** modify anything inside the source `deliverable/` directory.
- Copy the entire `deliverable/` directory (excluding `.lake/` and `__pycache__/`) to an isolated SSD work directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi406`
  with `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi406/tmp` (NEVER use `/tmp`).
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- NEVER run `leanchecker --help`, `pkill`, or `killall`.
- At the end of the audit (after writing the verdict file), remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi406` cleanly (`chmod -R u+w ... && rm -rf ...`).

## 7 Required Verification Gates (ALL MUST PASS FOR `PASS` VERDICT)
1. **Manifest & Artifact Integrity:**
   - Run `(cd <work>/deliverable && sha256sum -c SHA256SUMS)` — confirm 100% `OK` and exact file count.
   - Verify `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Confirm zero `.html` files, zero `__pycache__`, and zero `/home/` paths anywhere in deliverable text/code.
2. **Clean-Room Lean 4 Build & Axiom Verification:**
   - Inside `<work>/deliverable/lean`, run `lake build` (RC=0, zero errors/warnings).
   - Run `$HOME/.local/bin/leanchecker --fresh` (via the package's `check.sh` or directly on root modules `Transfer` and `Check` — NEVER pass `--help` to `leanchecker`!).
   - Run an independent `#print axioms` verification across all main theorems in `Transfer.lean` and `RigidityCollapse/*.lean` confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms (standard kernel axioms only; report exact total theorem/lemma count and axiom-free count).
3. **Independent Zero-Shared-Code Statistical & Oracle Recomputation (R4 Parity):**
   - Run `check_modes.py`, `verify_exact_oracle.py`, and `replay.py` in `<work>/deliverable` across all three Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming RC=0, zero warnings, zero bare `assert` statements in production/check scripts, and byte-identical CSV/replay outputs vs shipped CSVs.
   - Write your OWN independent short Python script in `<work>/indep_check.py` (using only stdlib `csv`, `fractions.Fraction`, `math`) to recompute directly from the raw CSVs (`primary.csv`, `cuts.csv`, `rank.csv`, `sign.csv`, `cusp.csv`, `column.csv`, `spread.csv`, `pairs.csv`, `residual.csv`, `controls.csv`, `channels.csv`, `inputs.csv`, `thresholds.csv`) every single paired-seed win/loss/tie count, exact two-sided sign-test p-value, exact Holm-Bonferroni adjusted p-value across the preregistered family, and every numerical fraction quoted in `FINDINGS.md` and `VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md` (e.g., `9/16384`, `1/4`, `221/256`, `71/256`, `169/256`, `10/6`, `16/16`, `6/16`, `9/16`, `2 -> 4`, `3` and `3/2`, `> 3r`).
4. **Claim-to-Evidence & Anchor Audit:**
   - Check EVERY numerical claim, theorem citation, table entry, and directional statement in `FINDINGS.md`, `VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md`, and `README.md` against the actual CSVs, Lean files, and `PREREGISTRATION.json`.
   - Flag ANY discrepancy, rounded-vs-exact mismatch, swapped direction, missing negative result, or broken internal link (`file:line` exact!).
5. **External Prose & Hygiene Gate (`apros`):**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/README.md --dupes --strict
     ```
   - Confirm `0` failures and `0` warnings on all three files.
   - Scan all deliverable files for zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero em-dashes (U+2014), and zero `/home/` paths.
6. **Honest Scope, Novelty (`N0`/`N1`) & Boundary Accounting:**
   - Confirm that the deliverable honestly reports synthetic block scope, non-significant / reversed / failed boundaries (ridge beating mirror on task loss, unequal scales breaking exact mirror protection, slanted channels doubling variance, single-edge sign flips causing growth on only 6/16 seeds, strong decay lowering dense accuracy), and accurate `N0`/`N1` novelty tags.
7. **Cleanup & Verdict:**
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi406`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/AUDIT_FLASH_LPI406_VERDICT.md` (`<= 45` lines) with:
     - Top line: `VERDICT: PASS` (only if 7/7 gates pass with 0 defects) or `VERDICT: FAIL` (with exact defect list & `file:line`).
     - Concise 7-row gate summary table with exact counts (SHA256 count, Lean theorem/module/axiom counts, standalone stat check count, mode-parity check, `apros` fail/warn counts, hygiene grep counts).
