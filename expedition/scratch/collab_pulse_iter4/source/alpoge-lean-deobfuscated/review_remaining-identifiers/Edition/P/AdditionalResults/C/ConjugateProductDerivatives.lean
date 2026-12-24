/- Reading edition
Computes real derivatives of real and imaginary parts of f times conjugate g, proves
related algebraic inequalities and identities, and derives complex derivatives of twisted
modular correction terms.
-/

import Mathlib
import P.AdditionalResults.I.InverseRhoChartNearCusp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem fderiv_re_mul_conj {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem fderiv_im_mul_conj {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem im_bound_by_conj_expr {g c d e : ℂ} (hgc : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * hgc
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, hgc, norm_one]
  have hNormEqTwoIm : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← hNormEqTwoIm]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem re_conj_product_identity {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem hasDerivAt_weighted_term (h0 : ModularDifferentialIdentities) (a : ℂ) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) (hn : complex_rho_grade_two_blocks z ≠ 0) :
    HasDerivAt (fun w => (w - a) * widthBound w * (seq2 w * seq2 w))
      (widthBound z * seq2 z ^ 2 * (1 + (z - a) * twoPiI * (hParam3 z / 6 + 2 / 3 * (eisensteinSix z / eisensteinFour z)))) z := by
  obtain ⟨s0, -, -, -, hHasDeriv4, -, -, -⟩ := h0.1 z hz
  have hDist7 := hasDerivAt_rhoInv h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul hHasDeriv4).fun_mul (hDist7.fun_mul hDist7)
  refine k.congr_deriv ?_
  have q0 : eisensteinFour z ≠ 0 := by
    intro q
    apply hn
    simp [complex_rho_grade_two_blocks, q]
  simp only [seq2, complex_rho_grade_two_blocks, hComp10, taggedConsistencyRows]
  field_simp
  ring

theorem hDistLe5 (h0 : ModularDifferentialIdentities) (a : ℂ) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) (hn : complex_rho_grade_two_blocks z ≠ 0) :
    HasDerivAt (fun w => (w - a) * widthBound w * (taggedConsistencyRows w - hComp10 w * seq2 w))
      (widthBound z * (taggedConsistencyRows z - hComp10 z * seq2 z) + (z - a) * twoPiI * widthBound z ^ 2 *
        ((taggedConsistencyRows z - hComp10 z * seq2 z) ^ 2 / 12 + 720 * seq2 z ^ 2)) z := by
  obtain ⟨s0, -, hS0Spec, -, hHasDeriv4, -, d3, hS0Last, -⟩ := h0.1 z hz
  have hDist7 := hasDerivAt_rhoInv h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul hHasDeriv4).fun_mul (hS0Last.fun_sub (d3.fun_mul hDist7))
  refine k.congr_deriv ?_
  have hc : complex_rho_grade_two_blocks z * seq2 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * twoPiI * widthBound z ^ 2 * complex_rho_grade_two_blocks z * (-1 / 3 - 5 * (complex_rho_grade_two_blocks z * seq2 z - 1) / 12)) * hc +
    ((z - a) * twoPiI * widthBound z ^ 2 * (5 / 12) * seq2 z ^ 2) * hS0Spec

end CuspCharts

end

end EffectiveZilberPink.K
