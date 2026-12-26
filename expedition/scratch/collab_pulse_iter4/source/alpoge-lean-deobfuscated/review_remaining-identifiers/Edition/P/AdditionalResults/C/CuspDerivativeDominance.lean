/- Reading edition
Bounds the derivative correction block, the E2 rotation term, and rotated component terms
near the cusp, then combines them to dominate the chart upgrade inequality by frame
derivatives.
-/

import Mathlib
import P.AdditionalResults.C.CuspReciprocalRhoBlockBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem cusp_combination_norm_le (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) + (z - a) * twoPiI * widthBound z ^ 2 *
      ((taggedConsistencyRows z - hComp10 z * seq2 z) ^ 2 / 12 + 720 * seq2 z ^ 2)‖ ≤ ‖seq2 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, hStepAux5, hc, hsg, s1, s2, hSRelation, hSBound, a1, dl, pb⟩ := budget h0 h1
  obtain ⟨env, tags, mappedVars, grading, beta, n1, hEPowLe, hSixthBound2, E2, hProjectionBounds⟩ := q_norm_bounds h0 h1
  have hEvalAtA := hEvalEq8 a h1 h2
  have e2 : widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) + (z - a) * twoPiI * widthBound z ^ 2 *
      ((taggedConsistencyRows z - hComp10 z * seq2 z) ^ 2 / 12 + 720 * seq2 z ^ 2) = widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) +
      (z - a) * twoPiI * ((widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z)) ^ 2 / 12 + 720 * (widthBound z * seq2 z) ^ 2) := by ring
  rw [e2]
  set P := widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) with hP
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  set n := ‖seq2 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have hAuxBound := norm_twoPiI_le_seven
  have hEFifthNonneg : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have hETenthLe : E ^ 10 ≤ E ^ 2 * n := by
    have k1_2 := mul_le_mul_of_nonneg_left hProjectionBounds (by positivity : (0 : ℝ) ≤ E ^ 6)
    have k2 := mul_le_mul_of_nonneg_left grading (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have hScaledSixthEq : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have bounded_span_induced : ‖widthBound z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have hQuadraticNormLe : ‖P ^ 2 / 12 + 720 * (widthBound z * seq2 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (widthBound z * seq2 z) ^ 2‖ = 720 * (‖widthBound z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have hSqMulNonneg : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have hImScaledSquareLe : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have k1_2 := mul_le_mul_of_nonneg_right tags env.le
    have k2 := mul_le_mul mappedVars tags env.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul hEvalAtA hAuxBound (norm_nonneg _) (by linarith)) hQuadraticNormLe (norm_nonneg _) (by positivity)
  have hProdLe21 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have hCorrectedPNormLe : ‖P + (z - a) * twoPiI * (P ^ 2 / 12 + 720 * (widthBound z * seq2 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖twoPiI‖ * ‖P ^ 2 / 12 + 720 * (widthBound z * seq2 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * twoPiI), norm_mul (z - (a : ℂ)) twoPiI]
  linarith

theorem im_E2_term_bound (h0 : ModularDifferentialIdentities) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(twoPiI * hParam3 z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := budget h0 h1
  have e1 : twoPiI * hParam3 z / 6 * e = twoPiI / 6 * e + twoPiI * (hParam3 z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(twoPiI_third_mul_coords e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have k2 : |(twoPiI * (hParam3 z - 1) / 6 * e).im| ≤ ‖twoPiI‖ * ‖hParam3 z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have hNormProductLe : ‖twoPiI‖ * ‖hParam3 z - 1‖ ≤ 7 * (120 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6) :=
    mul_le_mul norm_twoPiI_le_seven a1 (norm_nonneg _) (by norm_num)
  have hMulNormLe := mul_le_mul_of_nonneg_right hNormProductLe (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have hProdLe21 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem rotated_component_bounds (h0 : ModularDifferentialIdentities) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).im| +
        7 / 3 * (3800 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).re| +
        7 / 3 * (3800 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := budget h0 h1
  have hX : twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z =
      -(twoPiI / 3) * e + -(twoPiI / 3) * ((eisensteinSix z / eisensteinFour z - 1) * e) := by
    linear_combination (-(twoPiI / 3) * e) * hsg
  rw [hX]
  set u := -(twoPiI / 3) * ((eisensteinSix z / eisensteinFour z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have k1_2 := mul_le_mul norm_twoPiI_le_seven dl (norm_nonneg _) (by norm_num)
    have k2 := mul_le_mul_of_nonneg_right k1_2 (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(twoPiI / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (twoPiI_third_mul_coords e).1]
      ring
    have k2 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(twoPiI / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(twoPiI / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (twoPiI_third_mul_coords e).2.1]
      ring
    have k2 : |2 * Real.pi / 3 * e.im| ≤ |(-(twoPiI / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem cusp_derivative_estimates (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(taggedConsistencyRows z - hComp10 z * seq2 z) * (complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z)‖ < 1 ∧ ‖(z - a) * widthBound z * (seq2 z * seq2 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(twoPiI * hParam3 z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * widthBound w * (seq2 w * seq2 w)) z‖ +
        ‖deriv (fun w => (w - a) * widthBound w * (taggedConsistencyRows w - hComp10 w * seq2 w)) z‖) * ‖e‖ ≤
      2 * |(twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).im| +
        2 * ‖seq2 z‖ ^ 2 * |(twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).re| := by
  obtain ⟨c1, c2⟩ := strip_block_bounds h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, hStepAux5, -⟩ := budget h0 h1
  obtain ⟨-, -, -, -, -, n1, hEPowLe, -⟩ := q_norm_bounds h0 h1
  have hz : z ∈ ModularUnlikelyIntersections.upperHalf := show 0 < z.im by linarith
  rw [(hasDerivAt_weighted_term h0 (a : ℂ) hz hStepAux5).deriv, (hDistLe5 h0 (a : ℂ) hz hStepAux5).deriv]
  have hFirstEstimate := deriv_term_norm_le h0 a h1 h2
  have hSecondEstimate := cusp_combination_norm_le h0 a h1 h2
  have bL := im_E2_term_bound h0 h1 e
  obtain ⟨hErrorEstimate, hErrorRemainder⟩ := rotated_component_bounds h0 h1 e
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  set n := ‖seq2 z‖ ^ 2 with hn
  set errorBound := 7 / 3 * (3800 * E ^ 6) with hBoundStep
  have hNormENonneg : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have det_killing_kronecker_ne_zero : 0 ≤ errorBound := by positivity
  have hNErrorLe : n * errorBound ≤ errorBound := mul_le_of_le_one_left det_killing_kronecker_ne_zero n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * errorBound + 2 * (n * errorBound) ≤ 41 / 100 * n := by
    rw [hBoundStep] at hNErrorLe ⊢
    linarith
  have hNormProductBound := mul_le_mul hc hAB hNormENonneg (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add hFirstEstimate hSecondEstimate) hNormENonneg
  have x1 := mul_le_mul_of_nonneg_left hErrorRemainder (by positivity : (0 : ℝ) ≤ 2 * n)
  have hAbsReNonneg := abs_nonneg e.re
  linarith

end CuspCharts

end

end EffectiveZilberPink.K
