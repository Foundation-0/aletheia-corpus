/- Reading edition
Rewrites a rotated normalized E4 quotient via the twisted block and exponential, giving
real-part estimates that force it to be large on narrow high boxes and bounding the
imaginary part.
-/

import Mathlib
import P.AdditionalResults.C.CuspDerivativeDominance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem rho_mul_exp_eq_twisted (z : ℂ) (a : ℝ) :
    complex_rho_grade_two_blocks z * Complex.exp (twoPiI * a / 3) = twistedBlock z * Complex.exp (twoPiI * (a - z) / 3) := by
  have x1 : ModularUnlikelyIntersections.expTwoPiI (z / 6) ^ 2 = Complex.exp (twoPiI * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (twoPiI * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [twoPiI]
    push_cast
    ring
  simp only [twistedBlock]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem twisted_exponent_coords (z : ℂ) (a : ℝ) : (twoPiI * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (twoPiI * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [twoPiI]
  constructor <;> simp

theorem hTailBound (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(complex_rho_grade_two_blocks z * Complex.exp (twoPiI * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖complex_rho_grade_two_blocks z * Complex.exp (twoPiI * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := norm_twistedBlock_sub_one_le h0 h
  obtain ⟨hWidthBound, hRest⟩ := twisted_exponent_coords z a
  rw [rho_mul_exp_eq_twisted]
  set w := Complex.exp (twoPiI * ((a : ℂ) - z) / 3) with hw
  have hNormW : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, hWidthBound]
  have hReW : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, hWidthBound, hRest]
  have e : twistedBlock z * w = w + (twistedBlock z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, hReW, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hNormW]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, hNormW]
    have := norm_le_one_add_of_near_one p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem rotated_rho_re_pos_in_box (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (complex_rho_grade_two_blocks z * Complex.exp (twoPiI * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := hTailBound h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have hPiGtThree := Real.pi_gt_three
  have hPiLt := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have k1_2 : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have k2 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have hSqLe22 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 k1_2).1 (abs_le.1 k1_2).2
      linarith
    have hThetaSq : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [k2]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have hExpPos2 : 0 < R := Real.exp_pos _
  have hRLower : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have hMulExp := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have k2 := (abs_le.1 k).1
  have hSqLe22 := mul_le_mul_of_nonneg_left c hExpPos2.le
  have hExpBigPos := Real.exp_pos (8 * Real.pi)
  linarith

theorem cos_two_pi_third_of_abs_one (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem strict_bounds_of_pos (h0 : ModularDifferentialIdentities) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (complex_rho_grade_two_blocks z * Complex.exp (twoPiI * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, hKSpec⟩ := hTailBound h0 a hy
  have hExpBigPos := Real.exp_pos (8 * Real.pi)
  have hExpPos2 := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have cartanForm_map_one : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cos_two_pi_third_of_abs_one _ cartanForm_map_one] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have cartanForm_map_one : z.im = 12 := by linarith
    have k2 := (Complex.re_le_norm _).trans hKSpec
    rw [cartanForm_map_one, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at k2
    linarith

theorem im_le_normSq (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (complex_rho_grade_two_blocks z).re * (complex_rho_grade_two_blocks z).re + (complex_rho_grade_two_blocks z).im * (complex_rho_grade_two_blocks z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, hNinth, -⟩ := budget h0 h
  obtain ⟨hFirstComp, hSecondComp, hThirdComp, -⟩ := q_norm_bounds h0 h
  have e : (complex_rho_grade_two_blocks z).re * (complex_rho_grade_two_blocks z).re + (complex_rho_grade_two_blocks z).im * (complex_rho_grade_two_blocks z).im = ‖complex_rho_grade_two_blocks z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖complex_rho_grade_two_blocks z‖ * ‖seq2 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖
  have hImNormLe : z.im * ‖seq2 z‖ ≤ 1 := by
    have k1_2 := mul_le_mul_of_nonneg_left hNinth (show (0 : ℝ) ≤ z.im by linarith)
    have k2 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have hSqLe22 := mul_le_mul hThirdComp hSecondComp hFirstComp.le (by norm_num)
    nlinarith
  have hNormLeOne : ‖seq2 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (seq2 z)]
  have g1 : 1 ≤ ‖complex_rho_grade_two_blocks z‖ := by nlinarith [norm_nonneg (complex_rho_grade_two_blocks z), norm_nonneg (seq2 z)]
  have hImLeNorm : z.im ≤ ‖complex_rho_grade_two_blocks z‖ := by nlinarith [norm_nonneg (complex_rho_grade_two_blocks z), norm_nonneg (seq2 z)]
  nlinarith

end CuspCharts

end

end EffectiveZilberPink.K
