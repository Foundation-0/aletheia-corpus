import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.CuspExtensionStatement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.CuspExtension

open Metric Filter Function Complex

noncomputable def extendByZeroOffHalfPlane (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem cuspExtension_periodic (f : ℂ → ℂ) (hper : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, f (u + 1) = f u) :
    Periodic (extendByZeroOffHalfPlane f) 1 := by
  intro u
  have him : (u + 1).im = u.im := by simp
  unfold extendByZeroOffHalfPlane
  rw [him]
  split_ifs with h
  · exact hper u h
  · rfl

theorem cuspExtension_eq_of_mem (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) : extendByZeroOffHalfPlane f u = f u := by
  have h : 0 < u.im := hu
  simp [extendByZeroOffHalfPlane, h]

theorem cuspExtension_differentiableAt (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (extendByZeroOffHalfPlane f) u := by
  have hopen : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v hv
  exact cuspExtension_eq_of_mem f hv

theorem norm_cuspExtension_le_max (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, f (u + 1) = f u)
    (hb : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖extendByZeroOffHalfPlane f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := cuspExtension_periodic f hper
    have e1 : extendByZeroOffHalfPlane f (u - (⌊u.re⌋ : ℤ) * 1) = extendByZeroOffHalfPlane f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have hv : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have hvre : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [hv]; exact h
    rw [cuspExtension_eq_of_mem f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [hvre, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [extendByZeroOffHalfPlane, h]

end ZilberPinkModularCurves.I.CuspExtension

namespace ZilberPinkModularCurves.I

open Metric Filter Function Complex ZilberPinkModularCurves.I.CuspExtension

theorem CuspExt_holds : ZilberPinkModularCurves.I.ArcEstimate.CuspExt := by
  intro f K hf hper hb
  have hp := cuspExtension_periodic f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have hevI : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (extendByZeroOffHalfPlane f) z := by
    filter_upwards [hevI] with z hz
    exact cuspExtension_differentiableAt f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (extendByZeroOffHalfPlane f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using norm_cuspExtension_le_max f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (extendByZeroOffHalfPlane f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have hq1 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases hq0 : q = 0
    · subst hq0
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have him : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have hlog : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr hq0) hq1
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero hq0
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (cuspExtension_differentiableAt f hf him)
  · intro u hu
    rw [ZilberPinkModularCurves.ee_eq_qParam_one, Periodic.eq_cuspFunction one_ne_zero hp, cuspExtension_eq_of_mem f hu]

end ZilberPinkModularCurves.I
