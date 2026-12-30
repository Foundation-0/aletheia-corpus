import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.InterpolationBounds

open Complex Set Filter Topology

noncomputable def quo (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem quo_eq_of_ne {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : quo g s z = g z / s z := by
  simp [quo, h]

theorem quo_eq_of_eq {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    quo g s z = deriv g z / deriv s z := by
  simp [quo, h]

theorem mul_quo {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * quo g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [quo_eq_of_ne h]; field_simp

theorem quo_differentiableAt {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (hzero : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (quo g s) z := by
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨hgz, hds⟩ := hzero h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope hUz).2 hg
    have ds : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope hUz).2 hs
    have hds' : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (ds.differentiableAt hUz).continuousAt
    have hev : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne hds'
    have heq : quo g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [hev] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [quo_eq_of_eq h0, dslope_same, dslope_same]
      · have hwz' : w - z ≠ 0 := sub_ne_zero.2 hwz
        have hsw : s w ≠ 0 := by
          intro hsw; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, hsw, h0]; simp
        rw [quo_eq_of_ne hsw, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, hgz, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt hUz).div (ds.differentiableAt hUz) hds').congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt hUz).continuousAt
    have hev : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : quo g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [hev] with w hw; rw [quo_eq_of_ne hw]
    exact ((hg.differentiableAt hUz).div (hs.differentiableAt hUz) h0).congr_of_eventuallyEq heq

theorem quo_differentiableOn {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hzero : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (quo g s) U :=
  fun z hz => (quo_differentiableAt hU hg hs hz (hzero z hz)).differentiableWithinAt

theorem quo_continuousOn {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hgF : ContinuousOn g F) (hsc : Continuous s)
    (hzero : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (quo g s) F := by
  intro z hz
  by_cases hzU : z ∈ U
  · exact (quo_differentiableAt hU hg hs hzU (hzero z hzU)).continuousAt.continuousWithinAt
  · have h0 := hout z hz hzU
    have hev : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hsc.continuousAt.eventually_ne h0
    have heq : quo g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds hev] with w hw; rw [quo_eq_of_ne hw]
    exact ((hgF z hz).div hsc.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (quo_eq_of_ne h0)

theorem quo_diffContOnCl {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (hgF : ContinuousOn g (closure U))
    (hzero : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (quo g s) U :=
  ⟨quo_differentiableOn hU hg hs.differentiableOn hzero,
    quo_continuousOn hU hg hs.differentiableOn hgF hs.continuous hzero hout⟩

end IsogenyEstimate.TranscendenceArgument.InterpolationBounds
