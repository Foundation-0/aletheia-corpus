# ASTRA-95 · Second-Look Frontier Meta-Audit (Batch 5: 10 Blinded Audits Served by Sub-Frontier Model)

## Mission
Perform a ruthless adversarial meta-audit across all **10** blinded-audit directories from Dec 27–30 whose auditor ran on a retired sub-frontier model (`opus-5-5`). Because these 10 audits were quality gates on shipped or staged mathematics/physics results, your job is twofold:
1. **Catch any defect the sub-frontier auditor missed** in the audited artifact / theorem / verifier / certificate (`MISSED_P0` = false theorem, vacuity, broken certificate, unsound bound, or uncertified claim that passed; `MISSED_P1` = real gap, float-precision hazard, weak null, missing edge case, or untested boundary; `SHARPENABLE_AUDIT` = minor tightening or stronger theorem sitting untouched in the audited bundle; `VERDICT_CONFIRMED` = original audit was sound and complete).
2. **Verify against primary code/proofs** wherever the audited workspace or repo artifact exists on disk under `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (inspect the audit verdict + the corresponding source/verifier files in `pure_math_physics/` or local repo checkouts — do not rely solely on the prior auditor's summary!).

## Target Directories (10 total)
Base `$P = [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics`:
1. `$P/classical_terwilliger_blinded_audit_r1`
2. `$P/fh3644_blinded_audit_r1`
3. `$P/flag_algebras_blinded_audit_r1`
4. `$P/hr3519_blinded_audit_r1`
5. `$P/kagome_kitaev_blinded_audit_r1`
6. `$P/magnets_3d_blinded_audit_r1`
7. `$P/qec_terwilliger_blinded_audit_r1`
8. `$P/quantum_codes_blinded_audit_r1`
9. `$P/spherical_codes_blinded_audit_r1`
10. `$P/spin_liquids_blinded_audit_r1`

Note: read verdict files, audit receipts, and the underlying source files/verifiers they audited (avoid slurping multi-MB `.log` files wholesale; grep selectively if a verdict file is missing).

## Hard Verification Requirements
- Write all artifacts inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/`:
  1. `ASTRA95_BATCH5_FULL_REPORT.md` — per-audit adversarial verification, exact counterexamples/reproducers for any `MISSED_P0` or `MISSED_P1`, plus any unexploited theorem upgrades.
  2. `verify_batch5_meta_audit.py` — independent exact-arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, stdlib only; zero floats, zero bare `assert`s) verifier re-checking key claims and every `MISSED_P0`/`MISSED_P1` or upgrade found.
- Run `verify_batch5_meta_audit.py` under all three Python modes with `PYTHONDONTWRITEBYTECODE=1`:
  - `python3 -I -B verify_batch5_meta_audit.py`
  - `python3 -I -O -B verify_batch5_meta_audit.py`
  - `python3 -I -B -W error verify_batch5_meta_audit.py`
  Confirm byte-identical stdout, empty stderr, and `PYCACHE=0`.
- Write a crisp `<=30`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA95_OPUS55_BATCH5_RECEIPT.md` containing:
  - Verdict counts (`MISSED_P0` / `MISSED_P1` / `SHARPENABLE_AUDIT` / `VERDICT_CONFIRMED`)
  - Compact 10-row markdown table (`Audit | Prior Verdict | Meta Verdict | Key finding / confirmation`)
  - Urgent errata/PR fixes required (if any `MISSED_P0`/`MISSED_P1` affects a shipped PR)
  - Verifier & stdout SHA-256 hashes + 3-mode replay status.
