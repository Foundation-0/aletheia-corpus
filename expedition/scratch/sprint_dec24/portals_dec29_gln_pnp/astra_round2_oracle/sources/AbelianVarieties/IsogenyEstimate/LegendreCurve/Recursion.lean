import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.TorsionBoundAndJInvariantImage

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {Om : Type} [Field Om] [DecidableEq Om]

def abscissaRatioStep (e w r : Om) : Om := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def rho {l : Om} (T : (Leg l).toAffine.Point) (j : ℕ) : Om := xc T * (xc (j • T))⁻¹

theorem rho_zero {l : Om} (T : (Leg l).toAffine.Point) : rho T 0 = 0 := by
  simp [rho, LegendreAdditionFormulas.xc_zero_legendre]

theorem rho_one {l : Om} (T : (Leg l).toAffine.Point) (h : xc T ≠ 0) : rho T 1 = 1 := by
  simp [rho, h]

theorem rho_of_eq_zero {l : Om} (T : (Leg l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    rho T j = 0 := by
  simp [rho, h, LegendreAdditionFormulas.xc_zero_legendre]

theorem rec_S [CharZero Om] (l : Om) (hl : l ≠ 0) (hl1 : l ≠ 1) (S T : (Leg l).toAffine.Point)
    (hT : T ≠ 0) (hxT : xc T ≠ 0) (hS : S ≠ 0 → xc S ≠ 0) (hne : xc S * xc T ≠ l) :
    (S + T ≠ 0 → xc (S + T) ≠ 0) ∧
      xc T * (xc (S + T))⁻¹ + xc T * (xc (S - T))⁻¹ =
        abscissaRatioStep (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (xc T * (xc S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, LegendreAdditionFormulas.xc_neg_legendre, LegendreAdditionFormulas.xc_zero_legendre, inv_zero, mul_zero]
    refine ⟨fun _ => hxT, ?_⟩
    rw [mul_inv_cancel₀ hxT]
    unfold abscissaRatioStep
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := legendreHomogeneousAdditionFormula_holds Om l hl hl1 S T hS0 hT hne
    refine ⟨h1, ?_⟩
    have hne' : xc S * xc T - l ≠ 0 := sub_ne_zero.mpr hne
    have hc : (xc S * xc T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (xc S * xc T - l) ^ 2 * ((xc (S + T))⁻¹ + (xc (S - T))⁻¹) =
        2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [LegendreAdditionFormulas.quad] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (xc (S + T))⁻¹ + (xc (S - T))⁻¹ =
        (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T) /
          (xc S * xc T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (xc T)⁻¹ ^ 2 * (xc T * (xc S)⁻¹) = (xc S * xc T - l) / (xc S * xc T) := by
      field_simp
      try ring
    unfold abscissaRatioStep
    rw [key]
    field_simp
    try ring

end

end IsogenyEstimate.C.TorsionBoundAndJInvariantImage
