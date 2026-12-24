# Task: Formalize, Verify & Ship `studies/vandermonde-curvature-compensation` Pure-`Init` Lean `v4.36.0` PR to `Moissanite-Labs/siliquant`

Working directory: `$HOME/.cache/aletheia-work/siliquant_vandermonde_curvature` (already on branch `feat/vandermonde-curvature-compensation-lean`).
Verified Stage-1 exact Python source (read-only): `$HOME/Projects/expedition/scratch/lpi01_kgho5_pcwsc_transfer/verify_vandermonde_curvature_transfer.py` and `VANDERMONDE_CURVATURE_CERT.json`.

## Goal
Build a self-contained Pure-`Init` Lean `v4.36.0` (`[]`-axiom, zero external dependencies) formalization and scrubbed exact-$\mathbb{Z}/\mathbb{Q}$ Python verification suite under `studies/vandermonde-curvature-compensation/` in `Moissanite-Labs/siliquant`, proving the exact Vandermonde curvature-cancellation laws certified by `verify_vandermonde_curvature_transfer.py`:
1. **Exact 2-Term Linear Compensation Obstruction & Harrison Gridiron Witness:** prove over exact rationals (`Int`/`Rat`) that 2-basis linear compensation (target sum $= 1$, first-order coefficient $= 0$) leaves an exact nonzero quadratic residual proportional to $\alpha_1 \beta_2 - \alpha_2 \beta_1$ (reproducing the exact gridiron Middle-Temperature Error $\mathrm{MTE} = 51/8{,}000{,}000{,}000 > 0$).
2. **Exact 3-Term Vandermonde Moment-Elimination Law:** prove that for any 3-basis system with moment matrix $M = \begin{pmatrix} 1 & 1 & 1 \\ \alpha_1 & \alpha_2 & \alpha_3 \\ \beta_1 & \beta_2 & \beta_3 \end{pmatrix}$ and $\det M \ne 0$, the exact Cramer weights $c_1, c_2, c_3$ enforce $\sum c_i = 1$, $\sum c_i \alpha_i = 0$, and $\sum c_i \beta_i = 0$ identically (`0/1` linear and quadratic drift simultaneously).
3. **Transfer to Damped Hessian `PC-WSC` ($H_a = H + aI$, $a = 3/20$) Post-Norm Quantization:** prove exact rational stability under $a = 3/20$ vs singular blowup at $a = 0$, exact nonzero 2nd-order residual under 2-basis compensation, and exact `0/1` 1st- and 2nd-order residual under 3-basis Vandermonde compensation.
4. **Honest Boundaries — Collinearity Obstruction & Cubic-Dominance Breakdown Radius:** prove exact rank-drop insolvability when $\det M = 0$ (collinear / duplicate scales) AND prove an explicit exact rational witness where large perturbation $|\delta| > \delta^*$ causes ill-conditioned 3-basis weights to suffer cubic overshoot relative to a lower-norm 2-basis compensator.

## Exact Requirements
1. Inspect existing style in `studies/` of `Moissanite-Labs/siliquant` AND read `$HOME/Projects/expedition/scratch/lpi01_kgho5_pcwsc_transfer/verify_vandermonde_curvature_transfer.py` completely first so every Lean theorem matches the exact definitions, witnesses, and boundaries verified in Python.
2. Create `studies/vandermonde-curvature-compensation/`:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.toml` (Pure-`Init`, ZERO external dependencies)
   - `lean/VandermondeCurvatureCompensation.lean` (aim for a thorough, clean suite of `>= 70` substantive, non-trivial Pure-`Init` `[]`-axiom theorems covering all four sections — ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide` or classical axioms; every theorem MUST have `#print axioms` literally `[]`!)
   - `lean/VerifyAxioms.lean` (`#print axioms` on EVERY theorem in `VandermondeCurvatureCompensation.lean`)
   - `verify_vandermonde_curvature_transfer.py` (clean scrubbed version of the Stage-1 verifier — ZERO internal IDs like `LPI-*`/`HWI-*`/`EXP-*`/`KG-*`/`Track S*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/CLI names, ZERO bare `assert`s)
   - `README.md` (concise, direct technical prose starting straight with the exact Vandermonde curvature-cancellation theorems and breakdown boundaries proved—no stock preamble, no internal IDs, exact reproduction commands, honest scope).
3. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/vandermonde-curvature-compensation/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh VandermondeCurvatureCompensation && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on literally `[]` (`AXIOMS_NONEMPTY=0`)**.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_vandermonde_curvature_transfer.py` (`FAILURES=0`, capture check count & `CERT_SHA256`).
   - Generate `studies/vandermonde-curvature-compensation/SHA256SUMS` covering all committed files in `studies/vandermonde-curvature-compensation/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/vandermonde-curvature-compensation` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
4. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__/`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/vandermonde-curvature-compensation-lean`
   - Open PR on `Moissanite-Labs/siliquant` via `gh pr create --repo Moissanite-Labs/siliquant --head feat/vandermonde-curvature-compensation-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
5. Write a concise receipt to `$HOME/Projects/expedition/scratch/lpi01_siliquant_vandermonde_pr_receipt.txt`:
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
