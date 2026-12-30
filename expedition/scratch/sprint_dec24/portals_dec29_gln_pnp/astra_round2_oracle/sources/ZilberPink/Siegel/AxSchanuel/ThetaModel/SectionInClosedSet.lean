import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false

namespace SiegelZilberPink.AxSchanuelOnArc
open Filter Topology Metric

private lemma sol_actF {g : ℕ} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : Unif g m}
    {Q : SeparableEquationSystem d (m ⊕ e)} {w : d → ℂ} {q : Fib g e} {γ : Sp g} (hγ : γ ∈ U.Γ)
    (hq : Sol U Q w q) : Sol U Q w (actF γ q) := by
  obtain ⟨hh, hΩ, heq⟩ := hq
  refine ⟨hh, (U.stable γ hγ q.1 hΩ).1, ?_⟩
  simpa only [actF, (U.stable γ hγ q.1 hΩ).2] using heq

theorem section_in_closed_set_implication : F3_of := by
  intro c2o c1c g m d _ _ U Q Z i hZ hZx hZeq hsurj
  obtain ⟨w0, hw0⟩ := (c2o d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, h𝓑f, hball, h𝓑, hcov⟩ := c1c g m d Empty U Q w0 hw0
  have hr2 : ball w0 (r / 2) ⊆ ball w0 r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall w0 (r / 2) ⊆ ball w0 r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (hZ.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall w0 (r / 2)) := by
    intro b
    have hb := h𝓑 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball w0 r) :=
      U.an.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall w0 (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have hcovA : ∀ w ∈ ball w0 (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (hr2 hw))
    obtain ⟨v, hv, hvz⟩ := hZx hz
    let q : Fib g Empty := (v, fun e => e.elim)
    have hq : Sol U Q w q := by
      refine ⟨hball w (hr2 hw), hv, fun j => ?_⟩
      rcases j with j | e
      · have := hZeq z hz j
        rw [hzw, ← hvz] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (hr2 hw) q hq
    have heq := ((h𝓑 b hb).2.2 w (hr2 hw)).2 _ hmem (sol_actF hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.stable γ hγ v hv).2).trans hvz
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨b0, -⟩ := hcovA w0 (mem_ball_self (half_pos hr))
  have := h𝓑f.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball w0 (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball w0 (r / 2)
    · obtain ⟨b, hb⟩ := hcovA w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨b0, Or.inr hw⟩
  obtain ⟨p, hpB, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball w0 (r / 2)) isOpen_ball ⟨w0, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball w0 (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, hpB⟩
  refine ⟨p, b.1.1, (h𝓑 b.1 b.2).1 p (hr2 hpB), Filter.mem_of_superset hV fun w hw => ?_⟩
  have hwA : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨hZw, hiw⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := hwA.2
  have hwr : w ∈ ball w0 r := hcb hwA.1
  refine ⟨⟨hball w hwr, ((h𝓑 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, hZw, hiw⟩
  rcases j with j | e
  · have := hZeq _ hZw j
    rw [hiw] at this
    exact this
  · exact e.elim

end SiegelZilberPink.AxSchanuelOnArc
