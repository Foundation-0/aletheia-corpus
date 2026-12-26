/- Reading edition
Collects nome and reciprocal-quotient estimates near the cusp and bounds the correction
blocks and derivative expressions needed for chart upgrade data in high strips.
-/

import Mathlib
import P.AdditionalResults.R.RotatedTwoPiICoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem q_norm_bounds (h0 : ModularDifferentialIdentities) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ∧ ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 4 ≤ ‖seq2 z‖ ^ 2 ∧ ‖seq2 z‖ ^ 2 ≤ 169 / 100 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 4 ∧
    ‖seq2 z‖ ^ 2 ≤ 1 ∧ ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖seq2 z‖ ^ 2 ∧
    ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 5 ∧ ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, hOneLeZ2, dvd_of_hat_eq_zero, -⟩ := budget h0 h1
  have hIneq4 := norm_q_sixth_le_of_im_ge_twelve h1
  have im_mul_q_norm_le := im_mul_q_norm_le h1
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  have hEPos11 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ hEPos11.le hIneq4 2
    norm_num at this ⊢
    linarith
  have hEAux7 : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ hEPos11.le hIneq4 4
    norm_num at this ⊢
    linarith
  have norm_mul_le_of_norm_le_one : 16 / 25 * E ^ 4 ≤ ‖seq2 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hOneLeZ2 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have beta2 : ‖seq2 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) dvd_of_hat_eq_zero 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have hEPowLe : E ^ 6 ≤ 1 / 10 ^ 9 * ‖seq2 z‖ ^ 2 := by
    have hPowSplit7 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have hFourthNonneg : 0 ≤ E ^ 4 := by positivity
    linarith
  have hSixthBound2 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have hPowSplit7 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right hIneq4 (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨hEPos11, hIneq4, im_mul_q_norm_le, norm_mul_le_of_norm_le_one, beta2, by linarith, hEPowLe, hSixthBound2, E2, hEAux7⟩

theorem hEvalEq8 (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem strip_block_bounds (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(taggedConsistencyRows z - hComp10 z * seq2 z) * (complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z)‖ < 1 ∧ ‖(z - a) * widthBound z * (seq2 z * seq2 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, hStepAux5, hc, hsg, s1, s2, hOneLeZ2, dvd_of_hat_eq_zero, a1, dl, pb⟩ := budget h0 h1
  obtain ⟨hEPos11, hIneq4, im_mul_q_norm_le, norm_mul_le_of_norm_le_one, beta2, n1, hEPowLe, hSixthBound2, E2, hEAux7⟩ := q_norm_bounds h0 h1
  have anchor := hEvalEq8 a h1 h2
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  have n0 : 0 ≤ ‖seq2 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(taggedConsistencyRows z - hComp10 z * seq2 z) * (complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z)‖ * (‖widthBound z‖ * ‖seq2 z‖ ^ 2) =
        ‖widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) * (complex_rho_grade_two_blocks z * seq2 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖widthBound z‖ * ‖seq2 z‖ ^ 2 := by
      have := mul_le_mul s1 norm_mul_le_of_norm_le_one (by positivity) (norm_nonneg _)
      have hRingEq : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have hEPowPos : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖widthBound z‖ * ‖seq2 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * widthBound z * (seq2 z * seq2 z)‖ = ‖z - (a : ℂ)‖ * ‖widthBound z‖ * ‖seq2 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have k1_2 : ‖z - (a : ℂ)‖ * ‖widthBound z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul anchor s2 (norm_nonneg _) (by linarith)
    have k2 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have hSqLe22 := mul_le_mul (k1_2.trans k2) (beta2.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem deriv_term_norm_le (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖widthBound z * seq2 z ^ 2 * (1 + (z - a) * twoPiI * (hParam3 z / 6 + 2 / 3 * (eisensteinSix z / eisensteinFour z)))‖ ≤ ‖seq2 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, hStepAux5, hc, hsg, s1, s2, hOneLeZ2, dvd_of_hat_eq_zero, a1, dl, pb⟩ := budget h0 h1
  obtain ⟨hEPos11, hIneq4, im_mul_q_norm_le, norm_mul_le_of_norm_le_one, beta2, n1, hEPowLe, hSixthBound2, E2, hEAux7⟩ := q_norm_bounds h0 h1
  have anchor := hEvalEq8 a h1 h2
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  have n0 : 0 ≤ ‖seq2 z‖ ^ 2 := by positivity
  have hEBound := norm_twoPiI_le_seven
  have MetricLinearCombinations : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖hParam3 z / 6 + 2 / 3 * (eisensteinSix z / eisensteinFour z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (eisensteinSix z / eisensteinFour z)‖ = 2 / 3 * ‖eisensteinSix z / eisensteinFour z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := norm_le_one_add_of_near_one a1
    have p2 := norm_le_one_add_of_near_one dl
    linarith
  have hNormBound : ‖1 + (z - a) * twoPiI * (hParam3 z / 6 + 2 / 3 * (eisensteinSix z / eisensteinFour z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul anchor hEBound (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have k2 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have k1_2 := mul_le_mul s2 hNormBound (norm_nonneg _) (by positivity)
  have k2 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have hSqLe22 := mul_le_mul_of_nonneg_left (k1_2.trans k2) n0
  linarith

end CuspCharts

end

end EffectiveZilberPink.K
