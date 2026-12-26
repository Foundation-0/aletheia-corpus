/- Reading edition
Computes real and imaginary parts of products of 2πi/3 and 2πi/6 with a complex number,
and records cusp estimates for normalized modular functions when the imaginary part is at
least twelve.
-/

import Mathlib
import P.AdditionalResults.C.ConjugateProductDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem twoPiI_third_mul_coords (e : ℂ) : (-(twoPiI / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(twoPiI / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (twoPiI / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [twoPiI]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem budget (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) :
    widthBound z ≠ 0 ∧ eisensteinFour z ≠ 0 ∧ complex_rho_grade_two_blocks z ≠ 0 ∧ complex_rho_grade_two_blocks z * seq2 z = 1 ∧ widthBound z * hComp10 z * seq2 z = eisensteinSix z / eisensteinFour z ∧
    9 / 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ ‖widthBound z‖ ∧ ‖widthBound z‖ ≤ 11 / 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ∧
    4 / 5 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 2 ≤ ‖seq2 z‖ ∧ ‖seq2 z‖ ≤ 13 / 10 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 2 ∧
    ‖hParam3 z - 1‖ ≤ 120 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ∧ ‖eisensteinSix z / eisensteinFour z - 1‖ ≤ 3800 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 ∧
    ‖widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z)‖ ≤ 4000 * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := exists_scheme_bound_of_orthogonality h0 h
  have q := norm_q_sixth_pow_six_le h
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ with hE
  have hEPos : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : widthBound z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have hEPowNonneg : 0 ≤ E ^ 6 := by positivity
  have ql := one_sub_le_norm_of_near_one a2
  have hQBound := norm_le_one_add_of_near_one a2
  have hNormLower : 99 / 100 ≤ ‖eisensteinFour z‖ := by linarith
  have hNormLe15 : ‖eisensteinFour z‖ ≤ 101 / 100 := by linarith
  have hNormPos : 0 < ‖eisensteinFour z‖ := by linarith
  have q0 : eisensteinFour z ≠ 0 := norm_pos_iff.1 hNormPos
  have hNe : complex_rho_grade_two_blocks z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : complex_rho_grade_two_blocks z * seq2 z = 1 := mul_inv_cancel₀ hNe
  have hEq : seq2 z = widthBound z ^ 2 / eisensteinFour z := by simp only [seq2, complex_rho_grade_two_blocks, inv_div]
  have hsg : widthBound z * hComp10 z * seq2 z = eisensteinSix z / eisensteinFour z := by
    rw [hEq]
    simp only [hComp10]
    field_simp
  have nz : ‖seq2 z‖ = ‖widthBound z‖ ^ 2 / ‖eisensteinFour z‖ := by rw [hEq, norm_div, norm_pow]
  have d : ‖eisensteinSix z / eisensteinFour z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : eisensteinSix z / eisensteinFour z - 1 = ((eisensteinSix z - 1) - (eisensteinFour z - 1)) / eisensteinFour z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ hNormPos]
    have := norm_sub_le (eisensteinSix z - 1) (eisensteinFour z - 1)
    have := mul_le_mul_of_nonneg_left hNormLower (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) = hParam3 z - eisensteinSix z / eisensteinFour z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [taggedConsistencyRows]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have hSq := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 hSq
  norm_num at sl2 hSq
  refine ⟨s0, q0, hNe, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ hNormPos]
    have := mul_le_mul_of_nonneg_left hNormLe15 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ hNormPos]
    have := mul_le_mul_of_nonneg_left hNormLower (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (hParam3 z - 1) (eisensteinSix z / eisensteinFour z - 1)
    rw [show hParam3 z - 1 - (eisensteinSix z / eisensteinFour z - 1) = hParam3 z - eisensteinSix z / eisensteinFour z by ring] at this
    linarith

end CuspCharts

end

end EffectiveZilberPink.K
