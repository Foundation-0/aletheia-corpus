# Task: Formalize, Verify & Ship `studies/scalar-outcome-three-walls` Pure-`Init` Lean `v4.36.0` PR to `Foundation-0/aletheia`

Working directory: `$HOME/.cache/aletheia-work/aletheia_scalar_outcome_walls` (already on branch `feat/scalar-outcome-three-walls-lean`).
Verified Stage-1 exact Python source (read-only): `$HOME/Projects/expedition/scratch/hwi380_scalar_outcome_walls/verify_hwi380_scalar_outcome_walls.py` and `HWI380_SCALAR_OUTCOME_WALLS_CERT.json`.

## Goal
Build a self-contained Pure-`Init` Lean `v4.36.0` (`[]`-axiom, zero external dependencies) formalization and scrubbed exact-$\mathbb{Z}/\mathbb{Q}$ Python verification suite under `studies/scalar-outcome-three-walls/` in `Foundation-0/aletheia`, proving the three exact information-theoretic / verification walls certified by `verify_hwi380_scalar_outcome_walls.py`:
1. **Wall 1 — Scalar-Outcome Query Separation:** exact rational/integer lower bounds showing binary/scalar outcome-only feedback collapses structural identifiability compared to step-level / structured feedback (exact query complexity separation).
2. **Wall 2 — Prefix-Inversion & Rao–Blackwell Variance Collapse:** exact algebraic identities proving conditional expectation / prefix-conditioned estimators strictly dominate noisy scalar-outcome estimators in exact variance (zero-float `Int`/`Rat` proofs of exact variance gap).
3. **Wall 3 — Pass@1 vs. Pass@k Inversion & Coverage-Floor Rescue:** exact rational polynomial inequalities proving that maximizing Pass@1 can strictly degrade Pass@k (exact mode-collapse inversion witness) AND proving the exact coverage-floor rescue condition that restores simultaneous Pass@1 / Pass@k monotonicity.
4. **Honest Boundaries:** exact boundary witnesses showing where each wall is tight / saturates.

## Exact Requirements
1. Read `$HOME/Projects/expedition/scratch/hwi380_scalar_outcome_walls/verify_hwi380_scalar_outcome_walls.py` completely first so every Lean theorem matches the exact rational definitions, witnesses, and inequalities verified in Python.
2. Create `studies/scalar-outcome-three-walls/`:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.toml` (Pure-`Init`, ZERO external dependencies)
   - `lean/ScalarOutcomeThreeWalls.lean` (aim for a thorough, clean suite of `>= 60` substantive, non-trivial Pure-`Init` `[]`-axiom theorems covering all three walls, exact Rao-Blackwell variance gaps, Pass@1 vs Pass@k inversion witnesses, coverage-floor rescue, and sharp boundary witnesses — ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide` or classical axioms; every theorem MUST have `#print axioms` literally `[]`!)
   - `lean/VerifyAxioms.lean` (`#print axioms` on EVERY theorem in `ScalarOutcomeThreeWalls.lean`)
   - `verify_scalar_outcome_three_walls.py` (clean scrubbed version of `verify_hwi380_scalar_outcome_walls.py` — ZERO internal IDs like `HWI-*`/`LPI-*`/`EXP-*`/`Track S*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/CLI names, ZERO bare `assert`s)
   - `README.md` (concise, direct technical prose starting straight with the three exact walls proved—no stock preamble, no internal IDs, exact reproduction commands, honest scope).
3. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/scalar-outcome-three-walls/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh ScalarOutcomeThreeWalls && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on literally `[]` (`AXIOMS_NONEMPTY=0`)**.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_scalar_outcome_three_walls.py` (`FAILURES=0`, capture check count & `CERT_SHA256`).
   - Generate `studies/scalar-outcome-three-walls/SHA256SUMS` covering all committed files in `studies/scalar-outcome-three-walls/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/scalar-outcome-three-walls` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
4. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/scalar-outcome-three-walls-lean`
   - Open PR on `Foundation-0/aletheia` via `gh pr create --repo Foundation-0/aletheia --head feat/scalar-outcome-three-walls-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
5. Write a concise receipt to `$HOME/Projects/expedition/scratch/hwi380_scalar_walls_pr_receipt.txt`:
   ```
   PR_URL=...
   COMMIT_SHA=...
   THEOREM_COUNT=...
   AXIOMS_NONEMPTY=0
   LEANCHECKER_FRESH=RC0
   PY_CHECKS=...
   PY_FAILURES=0
   CERT_SHA256=...
   PY_3X_PARITY=PASS
   SHA256SUMS=PASS
   AUDIT_CHECK=PASS
   ```
   Keep stdout concise.
