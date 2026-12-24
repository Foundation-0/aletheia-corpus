/- Reading edition
Shows two distinct points above the same value of φ are approximated, in every small
punctured disc, by points sharing a φ-value yet lying in different connected components of
the curve.
-/

import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity
import P.GeometricBounds.A.ApproximationByNearbyFiberPoints

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem FiberBasisData.exists_approx_in_distinct_components (H : FiberBasisData φ f b u x) {β : ℂ} {p p' : B →ₐ[ℂ] ℂ} (hp : p ∈ algHomFiber φ β) (hp' : p' ∈ algHomFiber φ β)
    (hNonzero : p ≠ p') (h : Fin k → B) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.separableRootLocus (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.separableRootLocus (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - p (h a)‖ < ε ∧ ‖w' (h a) - p' (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := exists_separator_of_finite ((H.finite β).subset (sdiff_subset (t := {p}))) (x := p) (by simp)
  have hδ : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hlt : ∀ c : ℂ, ‖c - 1‖ < 1 / 2 → 1 / 2 < ‖c‖ := fun c hc => by
    have := norm_sub_norm_le (1 : ℂ) c
    rw [norm_one, norm_sub_rev] at this
    linarith
  let g : Option (Fin k) → B := fun o => o.elim y h
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.basis.eventually_fiber_near_central_fiber β (fun _ : Unit => y) one_half_pos).and
      ((H.basis.eventually_full_fiber_approximates H.pos (H.finite β) hp g hδ).and
        (H.basis.eventually_full_fiber_approximates H.pos (H.finite β) hp' g hδ)))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨h₀, h₁⟩
  obtain ⟨T, hs, hT, hT'⟩ := ((H.cofinite.filter_mono (nhdsNE_le_cofinite β)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2 (ball_mem_nhds β h₀))).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨-, h₂, h₃⟩ := hr T (ball_subset_ball h₁.le hT)
  obtain ⟨w, rfl, hw⟩ := h₂ (H.fiber_ncard_of_separable hs)
  obtain ⟨w', e, hw'⟩ := h₃ (H.fiber_ncard_of_separable hs)
  have e : w' φ = w φ := e
  obtain ⟨hz, hNormHalf2⟩ := H.point_mem_and_chart_eq hs
  obtain ⟨hz', hzSpec⟩ := H.point_mem_and_chart_eq (w := w') (e ▸ hs)
  have hm : (w φ, w f) ∈ u.separableRootLocus (ball β r \ {β}) := ⟨⟨hT, hT'⟩, hz.2⟩
  refine ⟨w, w', e, hm, ⟨e ▸ ⟨hT, hT'⟩, hz'.2⟩, fun hc => ?_,
    fun a => ⟨(hw (some a)).trans_le (min_le_left _ _), (hw' (some a)).trans_le (min_le_left _ _)⟩⟩
  have hsub : connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (w φ, w f) ⊆ u.separableRootLocus univ := fun z hz =>
    ⟨mem_univ _, (connectedComponentIn_subset _ _ hz).2⟩
  have h₄ : ‖w y - p y‖ < 1 / 2 := (hw none).trans_le (min_le_right _ _)
  have h₅ : ‖w' y - p' y‖ < 1 / 2 := (hw' none).trans_le (min_le_right _ _)
  rw [hy] at h₄
  rw [hy' p' ⟨hp', hNonzero.symm⟩, sub_zero] at h₅
  obtain ⟨z, hz, hNormHalf2⟩ := isPreconnected_connectedComponentIn.intermediate_value hc (mem_connectedComponentIn hm)
    ((H.continuousOn_eval y).norm.mono hsub) (show (1 / 2 : ℝ) ∈ _ from ⟨by simpa only [hzSpec] using h₅.le,
      by simpa only [hNormHalf2] using (hlt _ h₄).le⟩)
  have hNormHalf2 : ‖x z y‖ = 1 / 2 := hNormHalf2
  obtain ⟨q, hq, hq'⟩ := (hr z.1 (ball_subset_ball h₁.le (connectedComponentIn_subset _ _ hz).1.1)).1 (x z)
    (H.point z (hsub hz)).1
  have h₆ := hq' ()
  rcases eq_or_ne q p with rfl | hqp
  · exact (hlt _ (hy ▸ h₆)).ne' hNormHalf2
  · rw [hy' q ⟨hq, hqp⟩, sub_zero] at h₆
    exact h₆.ne hNormHalf2

end ArithmeticCore.MilnorWood2.LaurentBasics
