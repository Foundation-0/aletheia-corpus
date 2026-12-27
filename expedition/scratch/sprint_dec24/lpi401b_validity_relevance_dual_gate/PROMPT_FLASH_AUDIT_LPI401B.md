Perform a blinded independent verification audit of the sealed deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/deliverable/` and write your structured verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/AUDIT_FLASH_VERDICT.md`.

## Strict Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/deliverable/`.
- Copy the deliverable into an isolated SSD snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401b_dual_gate/pkg/` (NOT `/tmp`) and execute ALL builds, Lean replays, and Python checks ONLY inside that snapshot. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401b_dual_gate` completely before exiting.
- Set `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4` for all commands.
- Check if scripts use pure stdlib Python or NumPy (if NumPy is needed, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`; otherwise system `python3`). Document which interpreter was used.
- **CRITICAL SAFETY RULES:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- Keep verdict prose blinded (ZERO AI model, vendor, or CLI names).

## 7 Mandatory Checks
1. **Pre-Audit Checksums + Isolated Copy:** Run `(cd .../deliverable && sha256sum -c SHA256SUMS)` (must be `31/31 OK`), verify zero `.lake/`, `__pycache__/`, or `.pyc` files exist, and copy to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401b_dual_gate/pkg/`.
2. **Static Hygiene Scan:**
   - AST-check ALL `.py` files (`benchmark.py`, `check_modes.py`, `diagnostics.py`, `replay_modes.py`, `stress.py`, `study.py`, `verify_exact_oracle.py`) for zero bare `assert` (`ast.Assert == 0`).
   - Scan all 31+ files in `pkg/` for forbidden leaks: `/home/`, personal usernames, internal shorthand (`V6`..`V14`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dash (U+2014), or AI model/vendor/CLI names (`leanchecker` in `check.sh`/`lean_replay.txt` is an expected Lean tool reference).
3. **3-Mode Python Parity & Oracle Integrity:**
   - Inside `pkg/`, check `README.md` / `reproduce.sh` and run `verify_exact_oracle.py` and `check_modes.py` across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, empty stderr, byte-identical stdout matching `oracle_replay.txt` / `mode_checks.json`, and verify `PREREGISTRATION.sha256` matches `PREREGISTRATION.json`!
   - Confirm matched parameter count (`15` stored numbers per predictor in `parameters.csv` / code) and frozen-backbone weight immutability SHA-256 verification across all 16 seeds, plus confirm zero test-label leakage in relevance gate calibration (`study.py`/`benchmark.py`).
4. **Lean 4 Formal Verification (`Init`-Only + Fresh Kernel + Independent Axiom Audit):**
   - Inspect `pkg/lean/Highway.lean` and `pkg/lean/Audit.lean` to confirm `Init`-only (zero Mathlib) and ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
   - Run `pkg/lean/check.sh` once inside `pkg/lean/` (verify exit 0, zero warnings, `leanchecker --fresh` passes).
   - Write and run your OWN independent `#print axioms` audit script scanning EVERY `theorem` and `lemma` declared in `pkg/lean/Highway.lean` and `pkg/lean/Audit.lean`: confirm total declared == total checked, EVERY theorem uses ONLY standard axioms (`[propext, Classical.choice, Quot.sound]` or subset), zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Statistical & Results Spot-Audit:**
   - Write a standalone Python script (importing NOTHING from `pkg/`) reading `results.json`, `by_seed.csv`, `primary.csv`, `totals.csv`, and `stress.json` from scratch to independently verify:
     - All `35` headline cells in `FINDINGS.md` (`7 predictors x 5 suites`) match `results.json`/`totals.csv` and per-seed sums in `by_seed.csv` exactly;
     - All primary two-sided exact paired seed sign tests (16 paired seeds) and Holm-Bonferroni step-down adjusted p-values (including dual gate `+170` over dense and `+185` over validity-only `16/16` wins each with Holm `p = 1/2,048`, composition `-19` vs validity `p = 7/1,024`, soft mixing tie, joint training `+27` pooled `p = 1`);
     - Neutral conflicting-label Bayes ceiling (`512` neutral pairs containing `252` conflicting labels -> max `772/1,024` vs dual gate `664`);
     - Stress test numbers (`90%` decoys with half neutral: fixed gate `31.57%` error vs dense `17.91%`, `tau = 0.9` gate `17.21%`).
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/VALIDITY_RELEVANCE_DUAL_GATE_REPORT.md --dupes --strict` (must be `0` failures, `0` warnings).
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401b_dual_gate` completely (`ls` confirms gone).
   - Re-run `(cd .../deliverable && sha256sum -c SHA256SUMS)` confirming `31/31 OK` and source untouched.

Write `AUDIT_FLASH_VERDICT.md` starting with `## VERDICT: PASS` or `## VERDICT: FAIL` (or `CONDITIONAL PASS`), a complete 7-row check table with exact counts/exit codes, spot-audit summary, and `## Pre-ship fixes` (`None.` if clean).
