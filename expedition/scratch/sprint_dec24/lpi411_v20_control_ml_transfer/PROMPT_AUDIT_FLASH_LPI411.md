# Blinded Pre-PR Verification Audit: Stage-2 Control-to-ML Formal Transfer (`studies/control-ml-transfer/`)

## Role & Blindness Protocol
You are an independent adversarial verifier conducting a strict 7-point pre-PR audit of a completed mathematical and empirical deliverable staged at:
`$HOME/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/deliverable/`

NEVER mutate any file inside the source `deliverable/` directory! Copy everything to a fresh SSD temporary directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi411_control_ml/` (and remove the temp directory cleanly at the end). Run CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`).

## Mandatory 7 Checks (ALL 7 Must Pass Independently!)
1. **Integrity & Hygiene:** Verify `sha256sum -c SHA256SUMS` (69/69 OK) in source AND temp copy; verify 0 forbidden artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`), 0 `/home/` host paths, 0 internal tracking tags, 0 secrets.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Inside the temp copy, run a fresh `lake build --wfail` (zero warnings), verify `0` `sorry`/`admit`/`axiom`, check `#print axioms` across all 840 named theorems (796 reused + 44 new; standard Lean axioms only, 0 custom axioms), AND run `$HOME/.local/bin/leanchecker --fresh Transfer` (`RC=0`, verifying all 41 modules!).
3. **3-Mode Python Determinism & AST Audit:** Run all 4 Python scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`, confirm byte-identical outputs and `RC=0`, and verify AST has 0 bare `assert`s and standard-library imports only.
4. **Independent Spot-Check of Paired Benchmark & Holm Adjustment:** Independently verify from raw CSV tables: 25 contrasts x 16 seeds = 400 pairs, exact 205 W / 130 L / 65 T counts, exact rational two-sided sign test + Holm adjustment rejecting 18/25 at `1/20`, and exact tamper detection on a modified row.
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm `README.md`, `FINDINGS.md`, and `CONTROL_ML_TRANSFER_REPORT.md` match the actual Lean theorems and synthetic CPU-only benchmark scope (no overclaiming GPU wall-clock or pretrained LLM weight results!).
6. **External Prose Gate (`apros`):** Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `CONTROL_ML_TRANSFER_REPORT.md` (must be `0` failures, `0` warnings).
7. **Target PR Repo Readiness:** Verify clean staging readiness for `Moissanite-Labs/weft-loom` under `studies/control-ml-transfer/` (confirm companion checksums intact, clean permissions, no stray files).

## Output
Write your complete verdict report (listing all 7 checks with `PASS`/`FAIL`, exact counts/SHAs, any defects, and final `VERDICT: PASS (7/7)` or `VERDICT: FAIL`) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/AUDIT_FLASH_LPI411_VERDICT.md`
(Then remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi411_control_ml/` before exiting.)
