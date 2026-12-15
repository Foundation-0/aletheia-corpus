Formalize, verify, and ship a clean, self-contained Pure-Init Lean 4 (`v4.36.0`) + exact-Z/Q Python certification PR on `Foundation-0/continuum` proving the **Third-Difference ($\Delta^3$) Jerk Principle** (polynomial annihilation, Nyquist spectral selectivity, discrete minimum-jerk $\Delta^6 x = 0$ variational optimality, zero-curvature-bias proximal denoising, and honest Jury stability boundary).

### Source Artifacts Already on Disk (Inspect Both — Re-Verify Everything!)
- Existing Lean v4.36.0 starting point: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/aletheia_d3_principle/ThirdOrderPrinciple.lean` (and `VerifyAxioms.lean`)
- Verified Stage-1 exact-Q verifier (`80/80` checks, `3x -I PASS`, `0` failures): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_principle/verify_d3_jerk_principle.py` and `D3_JERK_PRINCIPLE_CERT.json` (`4eb6c3ac55077ba2675df4214becf543940e0ecdcd0bb33604d3fea8c8f5fe48`).

### Strict Engineering & Hygiene Rules
1. Clone `Foundation-0/continuum` freshly into `/tmp/continuum_d3_jerk` from `main` and create branch `feat/third-difference-jerk-principle`.
2. Place the study cleanly under `studies/third-difference-jerk-principle/` following `continuum`'s exact study/Lean layout (pin `leanprover/lean4:v4.36.0`, Pure-Init ONLY — NO Mathlib!).
3. **Pure-Init Lean 4 (`v4.36.0`, `[]` Axioms)**:
   - ZERO `sorry`, ZERO `axiom`, ZERO custom axioms — `#print axioms` MUST report `[]` (empty — NOT even `propext`, `Classical.choice`, or `Quot.sound`!) for EVERY theorem!
   - Wrap EVERY `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>` inside `flock /tmp/lean_build.lock ...` (NEVER pass `-j 1` to `leanchecker` on `v4.36.0`).
   - ZERO compiler warnings!
4. **Exact-Z/Q Python Verifier (`verify.py`)**:
   - Pure stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`), ZERO floats, ZERO bare `assert`s.
   - Remove any disk-audit references to local `/home/<user>` paths from the public repo version of `verify.py` and `D3_JERK_PRINCIPLE_CERT.json`!
   - MUST pass 3x parity identically: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`failures=0`, bit-identical JSON SHA-256).
5. **External Writing (`apros` / Law 4 / Hygiene)**:
   - Concise, direct mathematical prose (author: Ahraz Arifuddin).
   - ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `HWI-*`, `S39`, `t617`, `Track S*`), ZERO `/home/<user>` paths, ZERO AI/vendor/CLI mentions or `Co-Authored-By` trailers anywhere!
   - Generate `SHA256SUMS` covering all study files (`sha256sum -c SHA256SUMS PASS`) and run `$HOME/.local/bin/aletheia audit-check /tmp/continuum_d3_jerk/studies/third-difference-jerk-principle` (`status=PASS`, `0` leaks, `0` bare asserts, `0` pycache!).

### Mathematical Theorems to Prove in Pure-Init Lean 4 (`[]` Axioms!)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/aletheia_d3_principle/ThirdOrderPrinciple.lean` and strengthen/extend cleanly so ALL 5 pillars are formally certified over `Int`:
1. **Universal Polynomial Annihilation & Cubic Detection**:
   - `∀ a b c t : Int`, `Δ³ (fun s => a*s^2 + b*s + c) t = 0`, whereas `Δ² (fun s => s^2) t = 2` and `Δ³ (fun s => s^3) t = 6` (exact separation of quadratic curvature from cubic jerk!).
2. **Universal Nyquist Spectral Selectivity via Exact Chebyshev Recurrence**:
   - Exact cleared squared transfer response `|H_k(c)|^2 = (2 - 2*c)^k` for `k = 1, 2, 3`, proving at Nyquist `c = -1`: `4, 16, 64`, at low frequency `c = 15/16`: `1/8, 1/64, 1/512`, and exact Nyquist-to-low selectivity ratios `32, 1024, 32768` (`32^1, 32^2, 32^3`!).
3. **Exact Zero-Curvature-Bias Proximal Denoising Theorem**:
   - Prove universally over `Int` that for ANY sequence `q` in `ker(Δ³)` (in particular any quadratic `a*t^2 + b*t + c`), `(I + λ D_3^T D_3) q = q` identically, so proximal smoothing `min_x ||x - (q + p)||^2 + λ ||D_3 x||^2` preserves EVERY quadratic trend with **EXACT ZERO curvature bias** (`x_hat(q + p) = q + x_hat(p)`), contrasting with explicit non-zero bias witnesses for `Δ¹` and `Δ²`!
4. **Exact Discrete Minimum-Jerk Variational Optimality (`Δ⁶ x = 0` Pythagorean Excess)**:
   - Prove the universal discrete summation-by-parts / Pythagorean excess theorem: if `x*` satisfies discrete Euler–Lagrange `D_3^T D_3 x* = 0` on interior nodes (`Δ⁶ x* = 0`) and perturbation `h` vanishes on the 3-point boundary stencils, then `J_3(x* + h) = J_3(x*) + J_3(h) ≥ J_3(x*)`, plus verify the exact discrete quintic (`T=10`) solution from `D3_JERK_PRINCIPLE_CERT.json`!
5. **Honest Jury Stability Boundary (No Overclaiming!)**:
   - Prove the exact degree-4 Jury stability failure witness (`gamma_3 = 3` violates `|a_0| < a_4` -> unstable!), explicitly documenting in `README.md` that additive jerk damping does NOT enlarge the Jury stable step size `eta_max` on quadratic bowls, and that its genuine mathematical advantage is zero quadratic-curvature bias in denoising (`k3 = 0` vs `k2 > 0`, `k1 >> 0`) and `32,768x` Nyquist selectivity.

### Shipping Steps
1. Verify `lake build` (`RC=0`, `0` warnings) + `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>` + `VerifyAxioms` (`RC=0`) + `#print axioms` `[]` for EVERY theorem (under `flock /tmp/lean_build.lock`).
2. Verify `verify.py` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) all `failures=0` and bit-identical JSON.
3. Verify `sha256sum -c SHA256SUMS` PASS and `$HOME/.local/bin/aletheia audit-check` PASS (`0` leaks, `0` bare asserts, `0` pycache; `.lake/` ignored!).
4. Commit cleanly (NO AI trailers!), push `feat/third-difference-jerk-principle` to `Foundation-0/continuum`, and open PR via `gh pr create` (clear `apros` prose, zero internal IDs/AI mentions).
5. Write concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/d3_jerk_continuum_pr_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `LEAN_THEOREM_COUNT`, `AXIOMS`, `LEANCHECKER_RC`, `PY_3X_CHECKS`, `CERT_SHA256`, `AUDIT_CHECK`, and `SHA256SUMS_STATUS`.
