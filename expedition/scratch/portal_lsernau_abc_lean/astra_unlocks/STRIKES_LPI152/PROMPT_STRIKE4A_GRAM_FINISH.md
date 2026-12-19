# STRIKE 4A (LPI-152): Finish & Compile `BrownianGramDirichlet.lean` (Zero `sorry`, Zero Warnings)

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean` (15 KB) is already drafted and only has a few small tactic errors + 1 `sorry`.

1. Inspect `BrownianGramDirichlet.lean` and fix/polish it so it proves cleanly in Lean 4.36.0 (ZERO `sorry`, ZERO warnings, `#print axioms` = `[propext, Classical.choice, Quot.sound]`):
   - For any monotone clock `0 = t_0 < t_1 < ... < t_W` with `δ_i = t_i - t_{i-1} > 0`, the Brownian covariance Gram matrix `G_{ij} = t_{min(i,j)}` satisfies:
     * `det G = ∏ δ_i > 0` (exact determinant & positivity),
     * Explicit tridiagonal inverse `G⁻¹` (`G * G⁻¹ = 1` & `G⁻¹ * G = 1`),
     * Discrete Cameron–Martin / Dirichlet-energy quadratic form: `vᵀ G⁻¹ v = ∑ (v_i - v_{i-1})² / δ_i`,
     * Exact instantiation to the `abc-lean` Eq. `(A)` clock `t_i = (log q) * E(i)` where `δ_i = (log q) * Pr(U ≤ i - 1)` (import `New/Lift/FullNorm/Rules.lean` or `New/Vojta/AuxiliaryPolynomial/Gibbs.lean` where clean, or prove the clean bridge lemma!).
2. Serialize Lean checks from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` via:
   `flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE4A_SUMMARY.md` (STRICTLY <= 25 lines: exact theorems, `#print axioms`, exit code 0 receipt).
