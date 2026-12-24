# Task: Formalize, Verify & Ship `studies/haar-spherical-designs` Pure-`Init` Lean `v4.36.0` PR to `Foundation-0/math0`

Working directory: `$HOME/.cache/aletheia-work/math0_haar_spherical_designs` (already on branch `feat/haar-spherical-designs-lean`).
Verified Stage-1 exact Python source (read-only): `$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy/verify_hwi599_isotropy.py` and `HWI599_HAAR_SPHERICAL_ISOTROPY_CERT.json`.

## Goal
Build a self-contained Pure-`Init` Lean `v4.36.0` (`[]`-axiom, zero external dependencies) formalization and scrubbed exact-$\mathbb{Z}/\mathbb{Q}/\mathbb{Q}(\sqrt{5})$ Python verification suite under `studies/haar-spherical-designs/` in `Foundation-0/math0`, proving the exact algebraic & spectral laws certified by `verify_hwi599_isotropy.py`:
1. **Exact Dyadic Haar Parseval Conservation & Octave-Scale $1/f^\alpha$ Spectral Law:** exact orthogonal Haar transform energy conservation (zero Parseval drift), pink-noise ($\alpha=1$) equal-energy-per-octave ratio `= 1`, and general dyadic scaling ratio $2^{1-\alpha}$ across levels.
2. **Exact 24-Cell ($F_4$ root system / Hurwitz unit quaternions on $S^3$) Rational 5-Design Theorem in $\mathbb{Q}$:** exact verification that the 24 vertices of the 24-cell form a spherical 5-design on $S^3 \subset \mathbb{R}^4$ (exact isotropic moments $M_{2k}$ matching the uniform $S^3$ average for all homogeneous degrees $\le 5$, vanishing odd moments, and exact degree-6 anisotropy / sharp 5-design boundary).
3. **Exact 600-Cell ($H_4$ / binary icosahedral group $2I$ on $S^3$) Exact $\mathbb{Q}(\sqrt{5})$ 11-Design & Sharp Degree-12 Excess Theorem:** exact algebraic arithmetic in $\mathbb{Q}(\sqrt{5})$ (pairs `(a, b)` representing `a + b√5` over `Int`/`Rat` without reals or floats!) proving that the 120 vertices of the 600-cell match every uniform $S^3$ moment through degree 11 (`11-design`) AND exhibit the exact nonzero degree-12 sharp excess (proving exact optimality of degree 11, not 12).
4. **Honest Boundaries & Matched-Null Separation:** explicit algebraic contrast against non-isotropic / coordinate-aligned null frames (showing exact defect $> 0$ where the 24-cell and 600-cell vanish identically).

## Exact Requirements
1. Read `$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy/verify_hwi599_isotropy.py` completely first so every Lean theorem matches the exact definitions, constants, and sharp degree boundaries verified in Python.
2. Create `studies/haar-spherical-designs/`:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.toml` (Pure-`Init`, ZERO external dependencies)
   - `lean/HaarSphericalDesigns.lean` (aim for a thorough, well-structured suite of `>= 60` substantive, non-trivial Pure-`Init` `[]`-axiom theorems covering Haar Parseval/octave laws, $\mathbb{Q}(\sqrt{5})$ ring algebra, 24-cell 5-design + degree-6 sharpness, 600-cell 11-design + degree-12 sharpness, and null-frame separation — ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide` or classical axioms; `decide` on finite exact integer/rational identities is fine ONLY when `#print axioms` reports literally `[]`!)
   - `lean/VerifyAxioms.lean` (`#print axioms` on EVERY theorem in `HaarSphericalDesigns.lean`)
   - `verify_haar_spherical_designs.py` (clean scrubbed version of `verify_hwi599_isotropy.py` — ZERO internal IDs like `HWI-*`/`LPI-*`/`EXP-*`/`Track S*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/CLI names, ZERO bare `assert`s)
   - `README.md` (concise, direct mathematical prose, starting straight with the exact theorems proved—no stock preamble, no internal IDs, exact reproduction commands, honest scope).
3. **Mandatory Verification (ALL Lean commands under `flock /tmp/lean_build.lock`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd studies/haar-spherical-designs/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh HaarSphericalDesigns && lake env lean VerifyAxioms.lean'`
   - Confirm: `0` warnings, `0` errors, `leanchecker --fresh` exit `0`, AND **EVERY theorem depends on literally `[]` (`AXIOMS_NONEMPTY=0`)**.
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_haar_spherical_designs.py` (`FAILURES=0`, capture check count & `CERT_SHA256`).
   - Generate `studies/haar-spherical-designs/SHA256SUMS` covering all committed files in `studies/haar-spherical-designs/` (excluding `.lake/`, `__pycache__/`, and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS`.
   - Run `"$HOME/.local/bin/aletheia" audit-check studies/haar-spherical-designs` and confirm `0` failures (`path_findings_count: 0`, `0` bare asserts, `0` leaks).
4. **Commit, Push & Open PR:**
   - Ensure `git status` has ZERO `.lake`, `__pycache__`, or stray files.
   - Commit cleanly (NO `Co-Authored-By` trailers!).
   - Push standalone: `git push -q origin feat/haar-spherical-designs-lean`
   - Open PR on `Foundation-0/math0` via `gh pr create --repo Foundation-0/math0 --head feat/haar-spherical-designs-lean --base main --title "..." --body-file - <<'EOF'` (direct, concrete mathematical prose, zero internal IDs, zero AI mentions, exact verified counts & commands).
5. Write a concise receipt to `$HOME/Projects/expedition/scratch/hwi599_haar_designs_pr_receipt.txt`:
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
