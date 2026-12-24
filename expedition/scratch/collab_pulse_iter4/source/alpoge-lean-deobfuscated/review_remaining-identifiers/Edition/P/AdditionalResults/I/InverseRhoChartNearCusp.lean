/- Reading edition
Shows the twisted block is nonzero high in the half-plane, establishes injectivity of the
normalized E4 quotient there, differentiates its reciprocal, and builds frame-reduced
charts adjoining that reciprocal.
-/

import Mathlib
import P.AdditionalResults.C.CuspTwistedBlockEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem twistedBlock_ne_zero (h0 : ModularDifferentialIdentities) {z : ℂ} (h : 12 ≤ z.im) : twistedBlock z ≠ 0 := by
  intro e
  have := norm_twistedBlock_sub_one_le h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : ModularDifferentialIdentities) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : complex_rho_grade_two_blocks z = complex_rho_grade_two_blocks w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have exists_derivative_valuation_step : ‖twistedBlock w - twistedBlock z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => twoPiI / 3 * ModularUnlikelyIntersections.expTwoPiI (c / 6) ^ 2 * (complex_rho_grade_two_blocks c - widthBound c * hComp10 c))
      (fun c hc => (hasDerivAt_twistedBlock h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => norm_twistedBlock_deriv_le h0 (le_of_lt hc)) hz hw
  have hRootZ := norm_twistedBlock_sub_one_le h0 hz.le
  have hWEstimate := norm_twistedBlock_sub_one_le h0 hw.le
  have hzBound6 := twistedBlock_ne_zero h0 hz.le
  have coweight_zero_eq_one := twistedBlock_ne_zero h0 hw.le
  have hValueZNeZero : complex_rho_grade_two_blocks z ≠ 0 := by
    intro k
    apply hzBound6
    simp [twistedBlock, k]
  have x1 : ∀ c, ModularUnlikelyIntersections.expTwoPiI (c / 6) ^ 2 = Complex.exp (twoPiI * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (twoPiI * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [twoPiI]
    push_cast
    ring
  have key : Complex.exp (twoPiI * (w - z) / 3) = twistedBlock w / twistedBlock z := by
    rw [show twoPiI * (w - z) / 3 = twoPiI * w / 3 - twoPiI * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [twistedBlock]
    rw [← e, mul_div_mul_left _ _ hValueZNeZero]
  have hBlockNormLower : (99 / 100 : ℝ) ≤ ‖twistedBlock z‖ := by linarith [one_sub_le_norm_of_near_one hRootZ]
  set η := twistedBlock w / twistedBlock z - 1 with hη
  have hEtaQuotient : η = (twistedBlock w - twistedBlock z) / twistedBlock z := by rw [hη]; field_simp
  have hNormEtaLeHalf : ‖η‖ ≤ 1 / 2 := by
    rw [hEtaQuotient, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (twistedBlock w - 1) (twistedBlock z - 1)
    rw [show twistedBlock w - 1 - (twistedBlock z - 1) = twistedBlock w - twistedBlock z by ring] at this
    linarith
  have hNormEtaLeDist : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [hEtaQuotient, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have hNormLogLe : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self hNormEtaLeHalf
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero coweight_zero_eq_one hzBound6)
  have hExpEqExpLog : Complex.exp (twoPiI * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hExpEqExpLog
  set v := Complex.log (1 + η)
  have hExponentIm : (twoPiI * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [twoPiI]
    try ring
  have hImPeriodShift : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← hExponentIm, ← hImPeriodShift, hn]
  have hImAbsBound : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have hStep16 := Real.pi_gt_three
  have hIntDiffLeEighth : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact hImAbsBound
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 hIntDiffLeEighth
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have hNegOneLtN : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast hNegOneLtN
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖twoPiI * (w - z) / 3‖ = ‖twoPiI‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have hDoubleNormLe : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := six_le_norm_twoPiI
    have b : ‖twoPiI * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def seq2 (z : ℂ) : ℂ := (complex_rho_grade_two_blocks z)⁻¹

theorem hasDerivAt_rhoInv (h0 : ModularDifferentialIdentities) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) (hn : complex_rho_grade_two_blocks z ≠ 0) :
    HasDerivAt seq2 (twoPiI * widthBound z * (hComp10 z * seq2 z * seq2 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [seq2]
  field_simp
  try ring

theorem frame_reduction_with_inverse (h0 : ModularDifferentialIdentities) (hd : ChartClosureRules) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ ModularUnlikelyIntersections.upperHalf) (hi : InjOn complex_rho_grade_two_blocks U)
    (hn2 : ∀ z ∈ U, complex_rho_grade_two_blocks z ≠ 0) (hn3 : ∀ z ∈ U, hComp10 z ≠ 0) : FrameReduction ((modularChart U).adjoinComplex seq2) 9 := by
  have P := frame_reduction_of_injective_coord h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have hDerivOnU : ∀ z ∈ U, HasDerivAt seq2 (twoPiI * widthBound z * (hComp10 z * seq2 z * seq2 z / 3)) z :=
    fun z hz => hasDerivAt_rhoInv h0 (hs hz) (hn2 z hz)
  have hDifferentiableOn : DifferentiableOn ℂ seq2 U := fun z hz => (hDerivOnU z hz).differentiableAt.differentiableWithinAt
  have hGeneratorsSubset : (modularChart U).G ⊆ ((modularChart U).adjoinComplex seq2).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, ArithmeticCompatibleForms (modularChart U) d f → ArithmeticCompatibleForms ((modularChart U).adjoinComplex seq2) d f :=
    fun hf => ModularStripCharts.up (C := modularChart U) (D := (modularChart U).adjoinComplex seq2) subset_rfl hGeneratorsSubset hf
  have hRootZ : IsPolyMap ((modularChart U).adjoinComplex seq2) 1 seq2 := complex_right_base_supplement.2 ⟨ArithmeticCompatibleForms.gen (mem_insert _ _),
    ArithmeticCompatibleForms.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have hExtendedCondition : IsPolyMap ((modularChart U).adjoinComplex seq2) 1 hComp10 := fun l => u (hStep16 U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => hGeneratorsSubset hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [contDiffOn_re_of_differentiableOn hU hDifferentiableOn, contDiffOn_im_of_differentiableOn hU hDifferentiableOn, P.smooth.2 g hg]
  · have x1 := isPolyMap_ext_of_generators (C := modularChart U) (f := complex_rho_grade_two_blocks) (by simp [modularChart]) (by simp [modularChart])
    exact (hd.2.2 (modularChart U) 5 2 P.smooth P.base).2.1 seq2 (fun p => complex_rho_grade_two_blocks p.1 * p.2 - 1) (contDiffOn_of_differentiableOn hU hDifferentiableOn)
      (isPolyMap_sub (mul8 x1 isPolyMap_ext_coord) (isPolyMap_const 2 1)) fun z hz => ⟨by simp [seq2, hn2 z hz], complex_rho_grade_two_blocks z, hn2 z hz,
        ((hasDerivAt_id (seq2 z)).const_mul (complex_rho_grade_two_blocks z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := frame_derivs_poly_of_deriv_form (D := (modularChart U).adjoinComplex seq2) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, hDerivOnU z hz⟩)
      (isPolyMap_congr (fun z => by ring) (isPolyMap_mono (le_refl 3) (mul8 (mul8 (mul8 hExtendedCondition hRootZ) hRootZ) (isPolyMap_const 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end CuspCharts

end

end EffectiveZilberPink.K
