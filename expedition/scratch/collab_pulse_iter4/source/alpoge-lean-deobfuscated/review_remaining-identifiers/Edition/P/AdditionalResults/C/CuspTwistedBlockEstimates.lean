/- Reading edition
Bounds the sixth-root nome exp(2πiz/6) for imaginary part at least twelve and shows the
normalized E4 quotient times its square stays within 1/100 of one with tiny derivative.
-/

import Mathlib
import P.AdditionalResults.L.LocalModularChartsInCompactStrip

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem im_div_six (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem norm_q_eq_pow_six_norm_q_sixth (z : ℂ) : ‖ModularUnlikelyIntersections.expTwoPiI z‖ = ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 := by
  rw [norm_expTwoPiI2, norm_expTwoPiI2, ← Real.exp_nat_mul, im_div_six]
  congr 1
  push_cast
  ring

theorem norm_q_sixth_le_of_im_ge_twelve {z : ℂ} (h : 12 ≤ z.im) : ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [norm_expTwoPiI2, Real.exp_neg, inv_eq_one_div, im_div_six]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have e3 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [e3] at e2
  have hNumBound : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem im_mul_q_norm_le {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ 1 / 72 := by
  have hImNonneg : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [norm_expTwoPiI2, im_div_six]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im hImNonneg 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have e3 : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have hImCube : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have hImExpLe : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left hImCube (mul_nonneg hImNonneg p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 hImNonneg
  linarith

theorem exists_scheme_bound_of_orthogonality (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) :
    ‖hParam3 z - 1‖ ≤ 120 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ∧ ‖eisensteinFour z - 1‖ ≤ 1200 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ∧
    ‖eisensteinSix z - 1‖ ≤ 2520 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ ‖widthBound z‖ ∧
    ‖widthBound z‖ ≤ 11 / 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ∧ ‖widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6) - 1‖ ≤ 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, hMulLeftLe⟩ := h0.2 z (by linarith)
  rw [norm_q_eq_pow_six_norm_q_sixth] at a1 a2 a3 hMulLeftLe
  have hNormNonneg := norm_nonneg (ModularUnlikelyIntersections.expTwoPiI (z / 6))
  have q : 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ hNormNonneg (norm_q_sixth_le_of_im_ge_twelve h) 6
    norm_num at this
    linarith
  have t0 : ModularUnlikelyIntersections.expTwoPiI (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have hNormFactorization : ‖widthBound z‖ = ‖widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have hScaledLe := norm_le_one_add_of_near_one hMulLeftLe
  have hTagCapacity := one_sub_le_norm_of_near_one hMulLeftLe
  refine ⟨a1, a2, a3, ?_, ?_, hMulLeftLe⟩
  · rw [hNormFactorization]; exact mul_le_mul_of_nonneg_right (by linarith) hNormNonneg
  · rw [hNormFactorization]; exact mul_le_mul_of_nonneg_right (by linarith) hNormNonneg

theorem norm_q_sixth_pow_six_le {z : ℂ} (h : 12 ≤ z.im) : ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_q_sixth_le_of_im_ge_twelve h) 6
  norm_num at this ⊢
  linarith

def twistedBlock (z : ℂ) : ℂ := complex_rho_grade_two_blocks z * ModularUnlikelyIntersections.expTwoPiI (z / 6) ^ 2

theorem ad_diagonal_mulVec_basis (z : ℂ) : HasDerivAt (fun w => ModularUnlikelyIntersections.expTwoPiI (w / 6)) (ModularUnlikelyIntersections.expTwoPiI (z / 6) * (twoPiI / 6)) z := by
  have k : HasDerivAt (fun w => ModularUnlikelyIntersections.expTwoPiI (w / 6)) (Complex.exp (twoPiI * (z / 6)) * (twoPiI * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul twoPiI).cexp
  exact k.congr_deriv (by rw [show Complex.exp (twoPiI * (z / 6)) = ModularUnlikelyIntersections.expTwoPiI (z / 6) from rfl]; ring)

theorem norm_twistedBlock_sub_one_le (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) : ‖twistedBlock z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, hMulLeftLe⟩ := exists_scheme_bound_of_orthogonality h0 h
  have q := norm_q_sixth_pow_six_le h
  have t0 : ModularUnlikelyIntersections.expTwoPiI (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have hKPow : 0 < ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : widthBound z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6) with hs
  have sl := one_sub_le_norm_of_near_one hMulLeftLe
  have sh := norm_le_one_add_of_near_one hMulLeftLe
  have hSucc00 : s ≠ 0 := div_ne_zero s0 t0
  have e : twistedBlock z - 1 = (eisensteinFour z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [twistedBlock, complex_rho_grade_two_blocks, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have hExpansionError2 : ‖eisensteinFour z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 := by
    have := norm_sub_le (eisensteinFour z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have hNormSqLower : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem hasDerivAt_twistedBlock (h0 : ModularDifferentialIdentities) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) :
    HasDerivAt twistedBlock (twoPiI / 3 * ModularUnlikelyIntersections.expTwoPiI (z / 6) ^ 2 * (complex_rho_grade_two_blocks z - widthBound z * hComp10 z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((ad_diagonal_mulVec_basis z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem norm_twistedBlock_deriv_le (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) :
    ‖twoPiI / 3 * ModularUnlikelyIntersections.expTwoPiI (z / 6) ^ 2 * (complex_rho_grade_two_blocks z - widthBound z * hComp10 z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, hMulLeftLe⟩ := exists_scheme_bound_of_orthogonality h0 h
  have q := norm_q_sixth_pow_six_le h
  have t0 : ModularUnlikelyIntersections.expTwoPiI (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have hKPow : 0 < ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : widthBound z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6) with hs
  have sl := one_sub_le_norm_of_near_one hMulLeftLe
  have hSucc00 : s ≠ 0 := div_ne_zero s0 t0
  have e : twoPiI / 3 * ModularUnlikelyIntersections.expTwoPiI (z / 6) ^ 2 * (complex_rho_grade_two_blocks z - widthBound z * hComp10 z) = twoPiI / 3 * ((eisensteinFour z - 1) - (eisensteinSix z - 1)) / s ^ 2 := by
    simp only [complex_rho_grade_two_blocks, hComp10, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have hExpansionError2 : ‖(eisensteinFour z - 1) - (eisensteinSix z - 1)‖ ≤ 3720 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have hNormSqLower : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := norm_twoPiI_le_seven
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t hExpansionError2 (norm_nonneg _) (by linarith [norm_nonneg twoPiI])
  nlinarith [norm_nonneg ((eisensteinFour z - 1) - (eisensteinSix z - 1))]

end CuspCharts

end

end EffectiveZilberPink.K
