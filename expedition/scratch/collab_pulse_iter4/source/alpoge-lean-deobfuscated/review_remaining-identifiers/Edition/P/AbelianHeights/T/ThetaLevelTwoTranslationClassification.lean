/- Reading edition
Shows that shifting by twice a lattice point moves the base point by twice a
Weierstrass-type period, and deduces that points with proportional level-two theta values
differ by such a period.
-/

import P.AbelianHeights.T.ThetaCharacteristicNonvanishing
import P.AbelianHeights.T.ThetaProportionalityLatticeTranslates

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization

variable {g : ℕ}

theorem shift_point_add_two_lattice (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    remaining_condition τ (a + (2 : ℝ) • localShiftPoint l) = remaining_condition τ a + (2 : ℂ) • ArithmeticCore.AbelianHeights2.periodVector2 τ l.1 l.2 := by
  funext i
  simp only [remaining_condition, hcLe2, localShiftPoint, ArithmeticCore.AbelianHeights2.periodVector2, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem theta_level_two_equiv_translate_proof : thetaLevelTwoEquivTranslate := by
  intro g τ z z' hτ hZZPrime
  have h : CellAssignment τ := hτ
  obtain ⟨a, rfl⟩ := exists_point_with_condition h z
  obtain ⟨a', rfl⟩ := exists_point_with_condition h z'
  obtain ⟨κ, hκ, e⟩ := hZZPrime
  have hHalfScaleEq (b : V (Fin g)) : scaledTranslatedThetaChar 2 τ ((2 : ℝ)⁻¹ • b) = trivialAbelianVariety 2 τ b := funext fun t => by
    rw [theta_const_eq_translate h, Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : scaledTranslatedThetaChar 2 τ ((2 : ℝ)⁻¹ • a') = (ex (hcLe2 a'.1 ⬝ᵥ remaining_condition τ a') * κ *
      (ex (hcLe2 a.1 ⬝ᵥ remaining_condition τ a))⁻¹) • scaledTranslatedThetaChar 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [hHalfScaleEq, hHalfScaleEq]
    funext c
    have e' := congrFun e c
    simp only [ArithmeticCore.AbelianHeights2.thetaVector, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [theta_value_eq_ex_mul_theta_series h, theta_value_eq_ex_mul_theta_series h, e', sub_eq_add_neg, sub_eq_add_neg, ex_add2, ex_add2]
    field_simp [ex_ne_zero2]
  obtain ⟨l, hl⟩ := h.exists_lattice_of_levelTwo_proportional key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • localShiftPoint l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', shift_point_add_two_lattice]

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3
