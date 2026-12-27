# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed empirical and formal-verification study deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml/pkg/`, and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Exact Replay:**
   - Check `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Run `check_modes.py` and/or `replay.py` and `verify_exact_oracle.py` across all 3 strict modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Confirm all runs exit `0`, produce 0 bytes stderr, reproduce all 9 CSV tables byte-identically across all 3 modes, and match `mode_checks.json` and `oracle_replay.txt`.
   - Inspect `study.py` for any test-set leakage, unfair hyperparameter/budget asymmetry, or silent tampering.
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `Check.lean`!): parse every `theorem` declaration across `lean/*.lean`, generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (`claimed: 55`), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Statistical & Numerical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes from the raw CSVs (`regression.csv`, `games.csv`, `oscillator.csv`, `allocation.csv`, `training.csv`, `primary.csv`, `calibration.csv`, `fixed_controls.csv`, `mixed_controls.csv`) and checks against `FINDINGS.md`:
     - All 16 primary two-sided exact paired sign tests and Holm-Bonferroni step-down adjusted p-values (verify exact tally: 10 wins, 5 losses, 1 unresolved at alpha = 0.05, zero exact ties).
     - Exact headline metrics in `FINDINGS.md`: alternating tuned error `0.02872` vs diagonal `0.009345` & Nesterov `0.02214`; expansive stationary `0.01330` vs Chebyshev `0.005321`; cyclic LR losing to Polyak on `15/16` seeds; velocity friction `101.19` at step 247 (damping `0.1`); rotating damper `0.007503` in 20 steps (damping `0.5`, rate `-1.5`); concave utility `1/2 -> 1/4`, threshold reward `0 -> 40`, saturating output `2` at `80/120` queries at level 3.
     - Confirm negative results and falsifications are faithfully reported without spinning or hiding.
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file (`FINDINGS.md`, `README.md`, `FLOQUET_ML_TRANSFER_REPORT.md`). Require `0 failures, 0 warnings`.
7. **Cleanup & Post-Audit Integrity:**
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml` completely (`rm -rf`).
   - Re-verify `sha256sum -c SHA256SUMS` inside the untouched source deliverable directory (all lines `OK`, zero leftover build artifacts).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/AUDIT_FLASH_VERDICT.md`

Start line 1 with `## VERDICT: PASS` or `## VERDICT: FAIL`, followed by a compact 7-row summary table, spot-audit numbers, and a `## Pre-ship fixes` section (`None.` if PASS, or exact file:line defects if FAIL).
