import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false

namespace SiegelZilberPink.AxSchanuelOnArc

open Filter Topology

theorem vanishing_product_covering_implication : C2f_of := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, h𝓑, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, hσ𝓑, -⟩ := hcov p0 hp0 hw0
  obtain ⟨hσan, hmem⟩ := h𝓑 σ hσ𝓑
  have hBo : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : Tot g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (hσan w hw))
  have spread : ∀ G : Tot g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (hσan _ hw0).continuousAt, ?_⟩
    filter_upwards [hBo.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (spread F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨w1, hw1, hne⟩ := h1
    have hev : (fun w => F' (w, σ w)) =ᶠ[𝓝 w1] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) w1 hw1).continuousAt.eventually_ne hne,
        hBo.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact spread F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 hev hw

end SiegelZilberPink.AxSchanuelOnArc
