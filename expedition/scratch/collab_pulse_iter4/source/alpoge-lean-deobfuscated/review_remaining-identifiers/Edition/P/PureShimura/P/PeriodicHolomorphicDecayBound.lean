/- Reading edition
Proves that a periodic holomorphic function on a half-plane, bounded by M on a horizontal
line and vanishing at imaginary infinity, satisfies ‖F(0)‖ ≤ M·exp(−2πs/p).
-/

import Mathlib
import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
set_option autoImplicit false

noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open Metric Filter Topology

theorem periodic_decay_bound : periodicDecayBound := by
  intro F s p M hs hp hF hper hM hlim
  classical
  have hUo : IsOpen {z : ℂ | -2 * s < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => if -2 * s < z.im then F z else 0 with hGEq2
  have hGPeriodic : Function.Periodic G (p : ℂ) := by
    intro z
    simp only [hGEq2, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs with h
    · exact hper z h
    · rfl
  have hGEqF : ∀ z : ℂ, -2 * s < z.im → G =ᶠ[𝓝 z] F := by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only [hGEq2, if_pos (show -2 * s < w.im from hw)]
  have hGDiff : ∀ z : ℂ, -2 * s < z.im → DifferentiableAt ℂ G z := by
    intro z hz
    exact (hF.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (hGEqF z hz)
  have hImPos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    Filter.tendsto_comap.eventually (eventually_gt_atTop 0)
  have hGTendsto : Tendsto G (comap Complex.im atTop) (𝓝 0) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [hImPos] with z hz
    simp only [hGEq2, if_pos (show -2 * s < z.im by linarith)]
  have hGDiffEventually : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [hImPos] with z hz
    exact hGDiff z (by linarith)
  set Φ := Function.Periodic.cuspFunction p G with hΦ
  have hPhiZero : Φ 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf hp hGTendsto
  have hPhiDiffZero : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hp hGPeriodic hGDiffEventually
      (Filter.ZeroAtFilter.boundedAtFilter hGTendsto)
  have hpi : 0 < Real.pi := Real.pi_pos
  set R₀ := Real.exp (4 * Real.pi * s / p) with hR₀
  set R₁ := Real.exp (2 * Real.pi * s / p) with hR₁
  have hR1Pos : 0 < R₁ := Real.exp_pos _
  have hOneLtInnerRadius : 1 < R₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have hInnerLtOuter : R₁ < R₀ := by
    rw [hR₁, hR₀, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ hp
    nlinarith
  have hPhiDiff : ∀ q ∈ ball (0 : ℂ) R₀, DifferentiableAt ℂ Φ q := by
    intro q hq
    by_cases hqNe10 : q = 0
    · subst hqNe10; exact hPhiDiffZero
    rw [← Function.Periodic.qParam_right_inv hp.ne' hqNe10]
    apply Function.Periodic.differentiableAt_cuspFunction hp.ne' hGPeriodic
    apply hGDiff
    rw [Function.Periodic.im_invQParam]
    have hqNormPos : 0 < ‖q‖ := norm_pos_iff.mpr hqNe10
    have hqNorm : ‖q‖ < R₀ := by simpa using hq
    have hL : Real.log ‖q‖ < 4 * Real.pi * s / p := by
      rw [Real.log_lt_iff_lt_exp hqNormPos]; exact hqNorm
    have hL' : Real.log ‖q‖ * p < 4 * Real.pi * s := (lt_div_iff₀ hp).mp hL
    have : -p / (2 * Real.pi) * Real.log ‖q‖ = -(Real.log ‖q‖ * p) / (2 * Real.pi) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  set g := dslope Φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
    (differentiableOn_dslope (ball_mem_nhds 0 (by linarith))).2
      (fun q hq => (hPhiDiff q hq).differentiableWithinAt)
  have hgSphereBound : ∀ q ∈ sphere (0 : ℂ) R₁, ‖g q‖ ≤ M / R₁ := by
    intro q hq
    have hqNormPos : ‖q‖ = R₁ := by simpa using hq
    have hqNe10 : q ≠ 0 := by
      intro h; rw [h, norm_zero] at hqNormPos; linarith
    rw [hg, dslope_of_ne _ hqNe10, slope_def_field, hPhiZero, sub_zero, sub_zero, norm_div, hqNormPos]
    apply div_le_div_of_nonneg_right _ hR1Pos.le
    rw [hΦ, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hqNe10]
    have hInvIm : (Function.Periodic.invQParam p q).im = -s := by
      rw [Function.Periodic.im_invQParam, hqNormPos, hR₁, Real.log_exp]
      field_simp
    simp only [hGEq2, if_pos (show -2 * s < (Function.Periodic.invQParam p q).im by rw [hInvIm]; linarith)]
    exact hM _ hInvIm
  have hmax : ‖g 1‖ ≤ M / R₁ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hR1Pos.ne']
      exact hgd.mono (closedBall_subset_ball hInnerLtOuter)
    · intro z hz
      rw [frontier_ball _ hR1Pos.ne'] at hz
      exact hgSphereBound z hz
    · rw [closure_ball _ hR1Pos.ne']
      simp [hOneLtInnerRadius.le]
  have hg1 : g 1 = F 0 := by
    rw [hg, dslope_of_ne _ one_ne_zero, slope_def_field, hPhiZero, sub_zero, sub_zero, div_one]
    have h1 : Function.Periodic.qParam p 0 = 1 := by simp [Function.Periodic.qParam]
    rw [← h1, hΦ, Function.Periodic.eq_cuspFunction hp.ne' hGPeriodic 0]
    simp only [hGEq2, Complex.zero_im]
    rw [if_pos (by linarith)]
  rw [← hg1]
  calc ‖g 1‖ ≤ M / R₁ := hmax
    _ = M * Real.exp (-(2 * Real.pi * s / p)) := by rw [Real.exp_neg, div_eq_mul_inv]

end PureShimura2.SubdataAndModularForms
