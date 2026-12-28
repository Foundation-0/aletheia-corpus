You are finishing the final verification, PR #104 packaging (`Foundation-0/math0`: `studies/delta2-segre-tangent-cayley-obstruction/`), and summary reports for `OPUS56_V29` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent`

### What Is ALREADY Done on Disk
- The entire 10-module, 27-theorem `Init`-only Lean 4.37.1 library in `deliverable/lean/` (`lake build --wfail` = 25 jobs, `leanchecker --fresh` = exit 0, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`, all 27 theorems `[propext, Classical.choice, Quot.sound]`). `/tmp/audit_v29_lean` is still present from the prior run — verify its clean logs (or re-run `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta2SegreTangent` there) and delete `/tmp/audit_v29_lean` when done!
- `deliverable/src/solver.py` and `deliverable/results/solver_receipt.json` (5,273 B) are ALREADY complete!
- `deliverable/src/verify_independent.py` (18,551 B) is ALREADY written — the prior run timed out right while running it (`deliverable/results/verifier_receipt.json` is 0 B).

### Exact Steps to Finish Cleanly (< 10 minutes!)
1. **Run & Verify `deliverable/src/verify_independent.py`:**
   - AST-check BOTH `deliverable/src/solver.py` and `deliverable/src/verify_independent.py` for ZERO bare `assert` statements (fix if any exist!).
   - Inspect why `verify_independent.py` took long or stalled at `20:54` (e.g., an inner Python loop that should be vectorized or bounded cleanly while remaining 100% exact & zero-shared-code with `solver.py`), fix cleanly if needed so it finishes in `< 30s`, and run it across ALL THREE flag modes (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout, exit code 0, and non-empty verified `deliverable/results/verifier_receipt.json`!
2. **Clean Lean Packaging (`deliverable/lean/`):**
   - Confirm `/tmp/audit_v29_lean` passes `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta2SegreTangent` (save clean host-path-free logs if desired, or verify axioms), then DELETE BOTH `/tmp/audit_v29_lean` AND `deliverable/lean/.lake` AND any `__pycache__` inside `deliverable/`!
   - Add `deliverable/.gitignore` containing `lean/.lake/` and `__pycache__/`.
3. **Deliverable Docs, Hygiene & `SHA256SUMS`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write crisp, Raz-voice `deliverable/README.md` (zero em dashes, zero internal IDs `OPUS56`/`V29`/`V28`/`V26`/`LPI-`/`SOP-`/`AUDIT-`/`#45xx`, zero `/home/` paths, zero agent/vendor names). Verify via `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` -> MUST pass `0/0`!
   - Write executable `deliverable/reproduce.sh` (using `${PYTHON:-python3}`, zero `/home/` paths!).
   - Scan ALL files in `deliverable/` for internal IDs, `/home/`, binaries, `.lake/`, `__pycache__/`, secrets.
   - Generate `deliverable/SHA256SUMS` covering 100% of files in `deliverable/` and verify `(cd deliverable && sha256sum -c SHA256SUMS)` = 100% OK!
4. **Write the 3 Required Summary Files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/`:**
   - `OPUS56_V29_REPORT.md` (all 27 theorems, exact mathematical novelty including `cayley_mod2_not_criterion` + `isotropic_iff_cayley_square` + `not_secTan_two_iff`, exact `solver_receipt.json` / `verifier_receipt.json` FMM classification results, `SHA256SUMS` hash).
   - `SOP27_WHY_PEEL_OPUS56_V29.md` (explicit `T1`, `T2`, `T3`, `T4` false-bedrock sieve explaining why characteristic 2 splits from odd primes and exact implications for `4×4` FMM & `Δ = 3`).
   - `AUDIT_FLASH_OPUS56_V29_VERDICT.md` (7-gate audit table, PR #104 readiness checklist, and `VERDICT: PASS`).
