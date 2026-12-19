# STRIKE 4A (LPI-152) — BrownianGramDirichlet.lean

All names below are in `BrownianGram.Clock`. Index `i : Fin W` denotes the step from time i to i+1.
- `gram_eq_L_D_Lt` proves G = L diag(δ) Lᵀ for Gᵢⱼ = t[min(i,j)+1].
- `det_gram` proves det G = ∏ᵢ δᵢ. `det_gram_pos` proves det G > 0 for positive increments.
- `gramInv_apply` gives the entries of B = Δᵀ diag(δ⁻¹) Δ. `gramInv_tridiagonal` proves Bᵢⱼ = 0 when |i−j| > 1.
- For positive increments, `gram_mul_gramInv`, `gramInv_mul_gram`, and `inv_gram` prove GB = I, BG = I, and G⁻¹ = B.
- Under the same hypothesis, `dirichlet_energy` proves vᵀG⁻¹v = ∑ᵢ (vᵢ − prev(v,i))² / δᵢ with prev(v,0) = 0.
- `meanDeficit_step` proves E(k+1) = E(k) + Pr(U ≤ k) for `JetCount.meanDeficit` from `New.Vojta.AuxiliaryPolynomial.Gibbs`.
- For p ≠ 0, β > 0, q > 1, `eqAClock` uses tᵢ = log(q) E(i). `eqAClock_δ` and `eqAClock_pos` give δᵢ = log(q) Pr(U ≤ i) > 0.

All 12 theorems above returned exactly `[propext, Classical.choice, Quot.sound]` from `#print axioms`.
Lean 4.36.0 check from `repo/` returned exit code 0 with zero warnings and zero `sorry`.

`flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`
