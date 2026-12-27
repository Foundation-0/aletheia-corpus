# Independent Blinded Technical & Formal Verification Audit

You are performing a strict, independent, blinded verification audit of the research deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/deliverable`

Write your final verdict report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/AUDIT_FLASH_LPI408_VERDICT.md`

## Mandatory Isolation & Hygiene Rules
- **DO NOT** modify anything inside the source `deliverable/` directory.
- Copy the entire `deliverable/` directory (excluding `.lake/` and `__pycache__/`) to an isolated SSD work directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi408`
  with `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi408/tmp` (NEVER use `/tmp`).
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- NEVER run `leanchecker --help`, `pkill`, or `killall`.
- At the end of the audit (after writing the verdict file), remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi408` cleanly (`chmod -R u+w ... && rm -rf ...`).

## 7 Required Verification Gates (ALL MUST PASS FOR `PASS` VERDICT)
1. **Manifest & Artifact Integrity:**
   - Run `(cd <work>/deliverable && sha256sum -c SHA256SUMS)` — confirm 100% `OK` and exact file count.
   - Verify `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Confirm zero `.html` files, zero `__pycache__`, and zero `/home/` paths anywhere in shipped deliverable files.
2. **Clean-Room Lean 4 Build & Independent Axiom Audit:**
   - Inside `<work>/deliverable/lean`, run `lake build` (RC=0, zero warnings/errors) and run `./check.sh` (or `$HOME/.local/bin/leanchecker --fresh` on library modules — NEVER pass `--help` to `leanchecker`!).
   - Run an independent `#print axioms` check across all theorems in `Transfer.lean`, `Transfer/*.lean`, and `Transfer/Source/*.lean`, confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms (report exact new-theorem count `20`, reused count `372`, total count `392`, and axiom-free count, checking against `FINDINGS.md` and `lean_replay.txt`).
3. **Independent Zero-Shared-Code Statistical & Oracle Recomputation (R4 Parity):**
   - Run `check_modes.py`, `replay.py`, and `verify_exact_oracle.py` (or package's oracle script) across all three Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming RC=0, zero stderr warnings, zero bare `assert` statements in production/check scripts, and byte-identical CSV/replay outputs vs shipped files.
   - Write your OWN independent short Python script (`<work>/indep_check.py`, stdlib `csv`/`fractions`/`math` only) to recompute directly from raw CSVs (`summary.csv`, `pairs.csv`, `routing.csv`, `capacities.csv`, `critics.csv`, `samplers.csv`, `curvature.csv`, `games.csv`, `counts.csv`, `discrete.csv`, `response.csv`) ALL 20 contrasts' win/tie/reversal counts, exact two-sided sign-test p-values, exact Holm-Bonferroni p-values, domain totals (`57/39/0`, `17/34/13`, `48/0/64`, `48/0/0`, total `170/73/77`), and every numerical claim in `FINDINGS.md` and `TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md` (including `48/48` variance drop, `23` slower vs `1` faster mixing, `1/2/13` seed sign test `p_Holm = 45/4096`, `15/16` 2-swap optimality, `1..7` 3-cycle savings, `-2 -> -1/2`, `18/25`, `9/5`, `-1/3` vs `-2/3` and `-7/9` both ways).
4. **Claim-to-Evidence & Anchor Audit:**
   - Check EVERY numerical claim, table row, Lean theorem citation, and directional statement in `FINDINGS.md`, `TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md`, and `README.md` against raw CSVs, Lean sources, and `PREREGISTRATION.json`.
   - Flag ANY mismatch, swapped direction, or broken anchor (`file:line` exact!).
5. **External Prose & Hygiene Gate (`apros`):**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/README.md --dupes --strict
     ```
   - Confirm `0` failures and `0` warnings on all three files.
   - Scan all deliverable files for zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero em-dashes (U+2014), and zero `/home/` paths.
6. **Honest Scope, Novelty (`N0`/`N1`) & Boundary Accounting:**
   - Confirm negative/reversed/surprise results are honestly reported (non-reversible current slowing mixing on 23/48 despite 48/48 variance win, tree transition lock, extragradient losing 16/16 on pure quadratic, concave implicit step raising energy `-2 -> -1/2`, discrete step `< 2` TUR bypass, 2-terminal reciprocity camouflage, finite-problem scope, accurate `N0`/`N1` tags).
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi408` cleanly.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/AUDIT_FLASH_LPI408_VERDICT.md` (`<= 45` lines) with top line `VERDICT: PASS` (only if 7/7 pass with 0 defects) or `VERDICT: FAIL` (with exact defect list & `file:line`), plus a concise 7-row gate table with exact counts.
