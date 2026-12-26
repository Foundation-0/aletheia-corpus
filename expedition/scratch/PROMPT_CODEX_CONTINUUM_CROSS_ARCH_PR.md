# Task: Formalize, Verify & Ship `studies/cross-arch-gauge-intertwiner` Pure-`Init` Lean `v4.36.0` PR to `Foundation-0/continuum`

Working directory: `$HOME/.cache/aletheia-work/continuum_cross_arch_intertwiner` (already on branch `feat/cross-arch-gauge-intertwiner-lean`).
Verified Stage-1 exact Python source (read-only): `$HOME/Projects/expedition/scratch/hwi340_cross_arch_intertwiner/` (`verify_*.py` and `*.json` — inspect directory first).

## Goal
Build a self-contained Pure-`Init` Lean `v4.36.0` (`[]`-axiom, zero external dependencies) formalization and scrubbed exact-$\mathbb{Z}/\mathbb{Q}$ Python verification suite under `studies/cross-arch-gauge-intertwiner/` in `Foundation-0/continuum`, proving the exact algebraic intertwiner laws certified by the Stage-1 Python verifier:
1. **Pre-Norm Gauge Exact Intertwiner (`PRENORM_GAUGE_DRIFT = 0`):** exact scaling/orthogonal gauge commutation across RMS/pre-norm linear layers over exact rationals (`Int`/`Rat`, zero floats).
2. **Rotary-Bias Linearity & Composition Law (`ROTARY_BIAS_LINEARITY_DRIFT = 0`):** exact algebraic linearity of rotary/orthogonal action on affine projections $R(Wx + b) = R(Wx) + R(b)$ and group composition.
3. **Sandwich-Norm Scale Annihilation & Exact Rescue:** exact witness where unguarded sandwich-norm rescaling annihilates gauge invariance, AND the exact algebraic rescue condition restoring exact commutation.
4. **Rational Soft-Cap Bounds, Monotonicity & Saturation Non-Invertibility:** exact Padé/rational soft-cap envelope bounds, strict monotonicity on the unsaturated interior, and exact algebraic witness of saturation non-invertibility (honest boundary).

## Exact Requirements
1. Inspect `$HOME/Projects/expedition/scratch/hwi340_cross_arch_intertwiner/` and read its verifier script completely first so every Lean theorem matches the exact definitions, witnesses, mutant kills, and boundaries verified in Python.
2. Create `studies/cross-arch-gauge-intertwiner/`:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.toml` (Pure-`Init`, ZERO external dependencies)
   - `lean/CrossArchGaugeIntertwiner.lean` (aim for a thorough, clean suite of `>= 70` substantive, non-trivial Pure-`Init` `[]`-axiom theorems covering all four sections + mutant-kill counterexamples + saturation boundary — ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide` or classical axioms; every theorem MUST have `#print axioms` literally `[]`!)
   - `lean/VerifyAxioms.lean` (`#print axioms` on EVERY theorem in `CrossArchGaugeIntertwiner.lean`)
   - `verify_cross_arch_gauge_intertwiner.py` (clean scrubbed version of the Stage-1 verifier — ZERO internal IDs like `HWI-*`/`LPI-*`/`EXP-*`/`Track S*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/CLI names, ZERO bare `assert`s)
   - `README.md` (concise, direct technical prose starting straight with the exact algebraic intertwiners and saturation boundaries proved—no stock preamble, no internal IDs, exact reproduction commands, honest scope).
3. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/cross-arch-gauge-intertwiner/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh CrossArchGaugeIntertwiner && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on literally `[]` (`AXIOMS_NONEMPTY=0`)**.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_cross_arch_gauge_intertwiner.py` (`FAILURES=0`, capture check count & `CERT_SHA256`).
   - Generate `studies/cross-arch-gauge-intertwiner/SHA256SUMS` covering all committed files in `studies/cross-arch-gauge-intertwiner/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/cross-arch-gauge-intertwiner` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
4. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__/`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/cross-arch-gauge-intertwiner-lean`
   - Open PR on `Foundation-0/continuum` via `gh pr create --repo Foundation-0/continuum --head feat/cross-arch-gauge-intertwiner-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
5. Write a concise receipt to `$HOME/Projects/expedition/scratch/hwi340_cross_arch_pr_receipt.txt`:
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
