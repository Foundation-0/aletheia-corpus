import Ising.Shared.Foundations.PressureSeries

/-!
# Auxiliary facts on formal exponentials and on power series in characteristic `ℓ`
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The exponential of a nonzero power series with zero constant term is not `1`: it has a
nonzero coefficient of positive degree. -/
theorem exists_coeff_exp_subst_ne_zero (P : ℂ⟦X⟧) (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : P ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ PowerSeries.coeff n ((PowerSeries.exp ℂ).subst P) ≠ 0 := by
  have hr0 : P.order.toNat ≠ 0 := by
    intro h
    apply PowerSeries.coeff_order hP
    rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hP0]
  have hord : (P.order.toNat : ℕ∞) = P.order :=
    ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hP)
  refine ⟨P.order.toNat, hr0, ?_⟩
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hP0),
    finsum_eq_single _ 1 fun k hk ↦ ?_]
  · simpa using PowerSeries.coeff_order hP
  · rcases Nat.lt_or_gt_of_ne hk with hk0 | hk2
    · rw [Nat.lt_one_iff.mp hk0]
      simp [PowerSeries.coeff_one, hr0]
    · rw [PowerSeries.coeff_of_lt_order (φ := P ^ k), smul_zero]
      refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow P k)
      rw [← hord, nsmul_eq_mul]
      norm_cast
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr0) hk2

/-- The constant coefficient of `exp(P)` is `1`. -/
theorem constantCoeff_exp_subst (P : ℂ⟦X⟧) (hP0 : PowerSeries.constantCoeff P = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst P) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hP0 (PowerSeries.exp ℂ)
  rw [PowerSeries.constantCoeff_exp, map_one] at h
  exact h

/-- Over a field of characteristic `ℓ`, a power series with `E ^ ℓ = 1` is `1`. -/
theorem eq_one_of_pow_char_eq_one {k : Type*} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ]
    (E : k⟦X⟧) (h : E ^ ℓ = 1) : E = 1 := by
  have : CharP k⟦X⟧ ℓ := charP_of_injective_algebraMap (algebraMap k k⟦X⟧).injective ℓ
  have h1 : (E - 1) ^ ℓ = 0 := by rw [sub_pow_char, h, one_pow, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : ℓ.Prime).ne_zero).mp h1)

end Ising3D
