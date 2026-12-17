/- Reading edition
Combines explicit bounds on modular functions with a Cauchy-type perturbation estimate to
show every point with imaginary part in [3/4, 20] has a small ball inside a nice chart.
-/

import Mathlib
import P.AdditionalResults.C.ChartRegularityAndNormInequalities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace ModularStripCharts

theorem intermediate_bounds_of_final_bound (h0 : ModularDifferentialIdentities) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖widthBound z‖ ∧ ‖widthBound z‖ ≤ 2 ∧ ‖hParam3 z‖ ≤ 7 ∧ ‖complex_rho_grade_two_blocks z‖ ≤ 10 ^ 24 ∧ ‖hComp10 z‖ ≤ 10 ^ 36 ∧
      ‖taggedConsistencyRows z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, hLastBound⟩ := h0.2 z h1
  have hStep16 := Real.pi_gt_three
  have hPiUpper := Real.pi_lt_d4
  have q : ‖ModularUnlikelyIntersections.expTwoPiI z‖ ≤ 1 / 20 := by
    rw [norm_expTwoPiI2, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have eventually_chart_bound : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ ≤ 1 := by
    rw [norm_expTwoPiI2, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ := by
    rw [norm_expTwoPiI2, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have eventually_chart_bound : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at eventually_chart_bound
    exact eventually_chart_bound.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : ModularUnlikelyIntersections.expTwoPiI (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have hNormFactorization : ‖widthBound z‖ = ‖widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ * ‖ModularUnlikelyIntersections.expTwoPiI (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have b1 := norm_le_one_add_of_near_one hLastBound
  have b2 := one_sub_le_norm_of_near_one hLastBound
  have s1 : 1 / 10 ^ 11 ≤ ‖widthBound z‖ := by
    rw [hNormFactorization]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖widthBound z‖ ≤ 2 := by
    rw [hNormFactorization]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hInvNormLe : ‖(widthBound z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖hParam3 z‖ ≤ 7 := by linarith [norm_le_one_add_of_near_one a1]
  have Q : ‖eisensteinFour z‖ ≤ 100 := by linarith [norm_le_one_add_of_near_one a2]
  have R : ‖eisensteinSix z‖ ≤ 1000 := by linarith [norm_le_one_add_of_near_one a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show complex_rho_grade_two_blocks z = eisensteinFour z * (widthBound z)⁻¹ * (widthBound z)⁻¹ by rw [complex_rho_grade_two_blocks]; ring]
    exact (norm_mul_le_of_le2 (norm_mul_le_of_le2 Q hInvNormLe) hInvNormLe).trans (by norm_num)
  · rw [show hComp10 z = eisensteinSix z * (widthBound z)⁻¹ * (widthBound z)⁻¹ * (widthBound z)⁻¹ by rw [hComp10]; ring]
    exact (norm_mul_le_of_le2 (norm_mul_le_of_le2 (norm_mul_le_of_le2 R hInvNormLe) hInvNormLe) hInvNormLe).trans (by norm_num)
  · rw [show taggedConsistencyRows z = hParam3 z * (widthBound z)⁻¹ by rw [taggedConsistencyRows]; ring]
    exact (norm_mul_le_of_le2 P hInvNormLe).trans (by norm_num)

theorem norm_sub_le_of_bounded_on_ball {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem local_bilipschitz_of_deriv_bounds {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have hbStep : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := norm_sub_le_of_bounded_on_ball hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (hbStep hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v hWitness => ((hx v (hbStep hWitness)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v hWitness => norm_sub_le_of_bounded_on_ball hd hM hWitness) hw hz
    have k2 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at k2
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem exists_domain_containing (h0 : ModularDifferentialIdentities) (hd : ChartClosureRules) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ ModularUnlikelyIntersections.upperHalf, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, IsPolyMap (modularChart U) 1 x)
    (hInjAlt : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn complex_rho_grade_two_blocks U ∧ ∀ z ∈ U, hComp10 z ≠ 0) ∨ (InjOn hComp10 U ∧ ∀ z ∈ U, complex_rho_grade_two_blocks z ≠ 0)) :
    ∃ D, unitMonomialSupport D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have hbStep : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ ModularUnlikelyIntersections.upperHalf := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => local_bilipschitz_of_deriv_bounds (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ ModularUnlikelyIntersections.upperHalf, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have hContinuousOn : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (hbStep hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn hContinuousOn
    have b := Complex.continuous_im.comp_continuousOn hContinuousOn
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := isOpen_pos_subset isOpen_ball (chh.mono ball_subset_closedBall)
  have hClosedBallMem : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : FrameReduction (modularChart U) 5 := by
    refine frame_reduction_of_injective_coord h0 hd hU (fun z hz => hc z (hbStep (hClosedBallMem z hz))) (hInjAlt U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (hClosedBallMem z hz)).2.2 w (hClosedBallMem w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (hClosedBallMem z hz)).1)
  have pu : IsPolyMap (modularChart U) 1 u := mul8 (isPolyMap_sub (hp U) (isPolyMap_const 1 _)) (isPolyMap_const 0 _)
  obtain ⟨pr, pi⟩ := complex_right_base_supplement.1 pu
  have c := isCompact_sublevel_add_inv (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, hDProperty⟩ := exists_good_domain_of_frame h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (sub2 (constantLift 2 1) ((pr.mul pr).add (pi.mul pi))) (constantLift 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => taggedConsistencyRows z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      isPolyMap_const 2 _, isPolyMap_const 2 _, isPolyMap_const 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), constantLift 2 0]
    have anchor := hbStep (hClosedBallMem z hz)
    obtain ⟨-, s2, P, G2, -, hFinalBound⟩ := intermediate_bounds_of_final_bound h0 (im z anchor).1 (im z anchor).2
    obtain ⟨-, -, -, -, hHasDeriv4, -, -, hDerivativeBound, -⟩ := h0.1 z (hc z anchor)
    have r1 : ‖taggedConsistencyRows z - taggedConsistencyRows z₀‖ ≤ 1 / 2 := (norm_sub_le_of_bounded_on_ball
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (intermediate_bounds_of_final_bound h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (hClosedBallMem z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have hSubNormLe : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 anchor).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (norm_mul_le_of_le2 (norm_mul_le_of_le2 hSubNormLe s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have hShiftMulDeriv := ((hasDerivAt_id' z).sub_const z₀).fun_mul hHasDeriv4
    have hMulOneDeriv := (hShiftMulDeriv.mul_const 1).deriv
    have k2 := (hShiftMulDeriv.fun_mul (hDerivativeBound.sub_const (taggedConsistencyRows z₀))).deriv
    have hProductDivSixNormLe : ‖widthBound z * taggedConsistencyRows z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := norm_mul_le_of_le2 s2 hFinalBound
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have hNegSumDivTwelveNormLe : ‖-(taggedConsistencyRows z ^ 2 + complex_rho_grade_two_blocks z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_add_le_of_le4 (norm_mul_le_of_le2 hFinalBound hFinalBound) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have hCombinedBound := norm_add_le_of_le4 (norm_mul_le_of_le2 o s2) (norm_mul_le_of_le2 hSubNormLe (norm_mul_le_of_le2 (norm_mul_le_of_le2 norm_twoPiI_le_seven s2) hProductDivSixNormLe))
    have b1 := norm_mul_le_of_le2 hCombinedBound o
    have b2 := norm_add_le_of_le4 (norm_mul_le_of_le2 hCombinedBound r1) (norm_mul_le_of_le2 (norm_mul_le_of_le2 hSubNormLe s2) (norm_mul_le_of_le2 (norm_mul_le_of_le2 norm_twoPiI_le_seven s2) hNegSumDivTwelveNormLe))
    rw [← hMulOneDeriv] at b1
    rw [← k2] at b2
    have hAbsImLe : |(twoPiI * hParam3 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (norm_mul_le_of_le2 ?_ le_rfl)
      have := norm_mul_le_of_le2 norm_twoPiI_le_seven P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have hScaledNormLower : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (hClosedBallMem z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have hNormLeAbsReAddAbsIm := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← theta_congruence_up_to_sign (du z (hc z anchor)), ← fderiv_im_apply (du z (hc z anchor))] at hNormLeAbsReAddAbsIm
    have hSumMulNormLe := mul_le_mul_of_nonneg_right (add_le_add b1 b2) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [hDProperty]
  have anchor : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨anchor, ?_⟩
  have := (ch z (ball_subset_closedBall anchor)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end ModularStripCharts

open ModularStripCharts in
theorem local_charts_exist_in_strip : ModularDifferentialIdentities → AdjointPairs → ChartClosureRules → CompactStripChartCover := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := intermediate_bounds_of_final_bound h0 (z := z₀) (by linarith) (by linarith)
  have hNormProductLower : 6 * (1 / 10 ^ 11) ≤ ‖twoPiI‖ * ‖widthBound z₀‖ := mul_le_mul six_le_norm_twoPiI s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖hComp10 z₀‖
  · refine exists_domain_containing h0 hd h1 h2 (x := complex_rho_grade_two_blocks) (x' := fun z => twoPiI * widthBound z * (-hComp10 z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ two_pow_mono fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, hHasDeriv4, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (hHasDeriv4.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, hIntermediateBound, -⟩ := intermediate_bounds_of_final_bound h0 a b
      have : ‖-hComp10 z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_le_of_le2 (norm_mul_le_of_le2 norm_twoPiI_le_seven s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have k2 : 1 ≤ ‖complex_rho_grade_two_blocks z₀‖ := by
      by_contra k2
      push Not at k k2
      have hAtCenter := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (complex_rho_grade_two_blocks z₀ ^ 3) (hComp10 z₀ ^ 2)
      rw [hAtCenter, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) k2.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine exists_domain_containing h0 hd h1 h2 (x := hComp10) (x' := fun z => twoPiI * widthBound z * (-complex_rho_grade_two_blocks z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ hStep16 fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, hHasDeriv4, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (hHasDeriv4.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := intermediate_bounds_of_final_bound h0 a b
      have : ‖-complex_rho_grade_two_blocks z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := norm_mul_le_of_le2 G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_le_of_le2 (norm_mul_le_of_le2 norm_twoPiI_le_seven s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) k2
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end EffectiveZilberPink.K
