import Ising.Shared.ModularForms.Ramanujan.Unique

/-!
# The operator `θ = X d/dX` under substitution

Formal chain rule for `θ` under a substitution `q ↦ Q(h)^d`, where `Q ∈ ℚ⟦h⟧` has zero
constant coefficient and satisfies `θ_h Q = ω Q` (so that `ω` is the logarithmic `θ`-derivative
of `Q`):

* `ramSys_theta_subst`: `θ_h (f(Q^d)) = ω · d · (θ_q f)(Q^d)`;
* `ramSys_constantCoeff_subst`: `f(Q^d)` has the same constant coefficient as `f`;
* `ramSys_coeff_subst_pow`: the coefficient of `h^d` in `f(Q^d)` is `f₁ Q₁^d`;
* `ramSys_subst_C_mul`: substitution commutes with multiplication by constants;
* `ramSys_map_derivative`: the formal derivative commutes with coefficient maps.
-/

open PowerSeries

namespace Ising3D

/-- The formal derivative commutes with the coefficientwise action of a ring homomorphism. -/
theorem ramSys_map_derivative {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : PowerSeries R) :
    PowerSeries.map φ (derivative f) = derivative (PowerSeries.map φ f) := by
  ext n
  simp [coeff_derivative]

/-- A power `Q^d`, `d ≥ 1`, of a series without constant coefficient can be substituted. -/
theorem ramSys_hasSubst_pow (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) : HasSubst (Q ^ d) :=
  HasSubst.of_constantCoeff_zero' (by rw [map_pow, hQ, zero_pow (by omega)])

/-- If `Q` has no constant coefficient, then `Q^m` has no coefficients below order `m`. -/
theorem ramSys_coeff_pow_of_lt (Q : PowerSeries ℚ) (hQ : constantCoeff Q = 0) {n m : ℕ}
    (h : n < m) : coeff n (Q ^ m) = 0 := by
  obtain ⟨Q', rfl⟩ := X_dvd_iff.mpr hQ
  rw [mul_pow, coeff_X_pow_mul']
  simp [not_le.mpr h]

/-- If `Q` has no constant coefficient, the coefficient of `X^m` in `Q^m` is `Q₁^m`. -/
theorem ramSys_coeff_pow_self (Q : PowerSeries ℚ) (hQ : constantCoeff Q = 0) (m : ℕ) :
    coeff m (Q ^ m) = (coeff 1 Q) ^ m := by
  obtain ⟨Q', rfl⟩ := X_dvd_iff.mpr hQ
  rw [mul_pow, coeff_X_pow_mul', coeff_succ_X_mul]
  simp

/-- Substitution `q ↦ Q^d` commutes with multiplication by a constant. -/
theorem ramSys_subst_C_mul (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (a : ℚ) (f : PowerSeries ℚ) :
    (C a * f).subst (Q ^ d) = C a * f.subst (Q ^ d) := by
  rw [← smul_eq_C_mul, subst_smul (ramSys_hasSubst_pow d hd Q hQ), smul_eq_C_mul]

/-- The substitution `q ↦ Q^d`, `d ≥ 1`, with `Q` without constant coefficient, preserves the
constant coefficient. -/
theorem ramSys_constantCoeff_subst (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) (f : PowerSeries ℚ) :
    constantCoeff (f.subst (Q ^ d)) = constantCoeff f := by
  have h0 : constantCoeff (Q ^ d) = 0 := by rw [map_pow, hQ, zero_pow (by omega)]
  exact constantCoeff_subst_of_constantCoeff_zero h0 f

/-- The coefficient of `X^d` in `f(Q^d)` is `f₁ Q₁^d`, for `d ≥ 1` and `Q` without constant
coefficient. -/
theorem ramSys_coeff_subst_pow (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) (f : PowerSeries ℚ) :
    coeff d (f.subst (Q ^ d)) = coeff 1 f * (coeff 1 Q) ^ d := by
  rw [coeff_subst' (ramSys_hasSubst_pow d hd Q hQ), finsum_eq_single _ 1]
  · simp [ramSys_coeff_pow_self Q hQ]
  · intro k hk
    rw [← pow_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hd0 : d ≠ 0 := by omega
      simp [coeff_one, hd0]
    · have hlt : d < d * k := by nlinarith [show 2 ≤ k by omega]
      rw [ramSys_coeff_pow_of_lt Q hQ hlt, smul_zero]

/-- Chain rule for `θ = X d/dX` under `q ↦ Q^d`: if `θ Q = ω Q` and `Q` has no constant
coefficient, then `θ (f(Q^d)) = ω · d · (θ f)(Q^d)`. -/
theorem ramSys_theta_subst (d : ℕ) (hd : 1 ≤ d) (Q ω : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) (hθ : X * derivative Q = ω * Q) (f : PowerSeries ℚ) :
    X * derivative (f.subst (Q ^ d)) =
      ω * C (d : ℚ) * (X * derivative f).subst (Q ^ d) := by
  have hs : HasSubst (Q ^ d) := ramSys_hasSubst_pow d hd Q hQ
  rw [derivative_subst hs, derivative_pow, subst_mul hs, subst_X hs]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hC : (C ((k + 1 : ℕ) : ℚ) : PowerSeries ℚ) = ((k + 1 : ℕ) : PowerSeries ℚ) := by simp
  rw [hC, Nat.add_sub_cancel]
  calc X * ((derivative f).subst (Q ^ (k + 1)) * (((k + 1 : ℕ) : PowerSeries ℚ) * Q ^ k
        * derivative Q))
      = (derivative f).subst (Q ^ (k + 1)) * (((k + 1 : ℕ) : PowerSeries ℚ) * Q ^ k)
        * (X * derivative Q) := by ring
    _ = ω * ((k + 1 : ℕ) : PowerSeries ℚ) * (Q ^ (k + 1) * (derivative f).subst (Q ^ (k + 1))) := by
        rw [hθ]
        ring

end Ising3D
