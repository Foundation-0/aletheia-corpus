import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem core_of_parts_holds : GraphInOneComponentOfParts := by
  intro c1 c2a n6c n7 b1 b2 b3a b3b t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, hdet, hone, hnash, hvert⟩ := n7 g m d1 d2 U v1 C α ρ a X
  have h6 := n6c g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨u2, hu2, hsum, hlie, hmem⟩ := b1 (d1 ⊕ d2) (NN g) X.c a X.Δ X.D X.arc han hdet hone hnash
  have hw0 : a u2 ∈ X.D := X.arc.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a u2), w ∈ X.D := X.arc.openD.mem_nhds hw0
  have hHt := b2 (d1 ⊕ d2) (NN g) X.c X.D _ X.arc.openD X.arc.conv han hdet hmem ⟨a u2, hw0, hone u2 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → Fib g (NN g × NN g) := fun w => (X.s w, fun e => X.gm w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.ans w hw).prod (analyticAt_pi_iff.2 fun e => X.matrixAnalytic₂ e.1 e.2 w hw)
  have hsol : ∀ w ∈ X.D, Sol U X.Q w (σ w) := fun w hw =>
    ⟨(X.eqs w hw).1, C.sub (X.memAndDetNeZero w hw).1, fun j => by
      have := (X.eqs w hw).2 j
      rw [← (h6 w hw).1] at this
      exact this⟩
  have hsh : ∀ w ∈ X.D, (w, σ w) ∈ sheets U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.arc.openD.mem_nhds hw) hsol⟩
  obtain ⟨Γ, hΓ, hcov⟩ := c2a g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a u2, σ (a u2)) (hsh _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (sheets U X.Q) (a u2, σ (a u2)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.arc.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a u2, σ (a u2))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hsh w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have hΩ : ∀ p ∈ connectedComponentIn (sheets U X.Q) (a u2, σ (a u2)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hsh _ hw0)
  have hg0 : MatrixAnalyticOnNhd ℂ X.gm {a u2} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.matrixAnalytic₂ i j _ hw0
  have hv : ∀ i : d2, ev (sym (α u2)) (om X.c (.inr i) (a u2)) = 0 := fun i => by
    have hz := (h6 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [hvert _ hw0 _ hz.2, ← (X.val u2 hu2).1]
    exact b3a g _ X.gm X.σ _ _ hg0 (X.anσ _ hw0) (hD.mono fun w hw => (h6 w hw).2.1) (X.memAndDetNeZero _ hw0).2.1 hz.1
  obtain ⟨E, hE, hev⟩ := b3b g d1 d2 (sym (α u2)) (fun i => om X.c i (a u2))
    (fun i => deriv (fun t => a t i) u2) hv hsum (X.existsDerivNeZero u2 hu2)
  refine ⟨u2, hu2, _, Γ, _, E, hΓ, hcov, hconn, hΩ, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, hlie, ?_, hE, hev⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.gm (a u2) hcov hconn.isPreconnected hΓ hΩ (X.ans _ hw0).continuousAt hg0
    (by rw [X.vals u2 hu2]; exact (X.val u2 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.memAndDetNeZero w hw).1, hHt w hw⟩)

def Per.taut {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (Tot g d e)) (Γ : Subgroup (Sp g))
    (h : ∀ p ∈ S, p.2.1 ∈ HS g) : Per S Γ g where
  pr := id
  π := Γ.subtype
  an := fun p hp => ⟨analyticAt_id, h p hp⟩
  equi := fun _ _ _ => rfl

theorem T4_of_holds : T4_of := by
  intro j1 core mon a1c a1d a3 a4b t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨u2, hu2, S, Γ, 𝔥, E, -, hcov, hconn, hΩ, hgr, -, hlie, hmov, hE, hev⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (Per.taut S Γ fun p hp => hU (hΩ p hp))
  have hin : ∀ u ∈ X.Δ, α u ∈ (fun p : Tot g (d1 ⊕ d2) (NN g × NN g) =>
      (Per.taut S Γ fun p hp => hU (hΩ p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.arc.maps hu)).1, X.vals u hu⟩
  have hH : sym (α u2) ∈ siegel g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨u2, X.sub hu2, 𝔫, hn.sp, hn.normal _ (hin _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.arc.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (hin u hu) _ (hin _ hu2)
  · have hr : (Per.taut S Γ fun p hp => hU (hΩ p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (Mat g ℚ)) hlie
      (fun γ hγ b hb => hmov γ hγ 𝔥 b hlie fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((a1c g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (SiegelComplexStructureOfCoords (α u2)) _ (j1 g _ hH).2.1 ((a1d g 𝔫).2 hn.sp) (a1d g 𝔫).1 (hn.normal _ (hin _ hu2))
    have h4 := a4b g _ hH (realSpan (𝔫 : Set (Mat g ℚ)) ⊓ pp (SiegelComplexStructureOfCoords (α u2))) E inf_le_right
      (fun c hc => hev _ (h2 c (h3 hc)))
    omega

theorem axSchanuelUniformisationOfParts_holds : AxSchanuelUniformisationOfParts := by
  intro a1d n5 n6a n6b t3 t4 g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := n5 g m U α C hα hnc
  obtain ⟨R⟩ := n6a g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := n6b g m s t U _ C α ρ a hP R
  obtain ⟨u2, hu2, 𝔫, hsp, hnor, hev, hdim⟩ := t4 g m s t U _ C α ρ a hU hP X
  have h := t3 g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.anα (fun u hu => hU (C.sub (hP.mem hu)))
    u2 hu2 hnor (a1d g 𝔫).1 hev
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, hsp, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem mon_of_parts_holds : MonodromyAlgebraOfParts := by
  intro j1 j3 k5 a1a a1b a1c g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : Tot g d e => X.pr p.2.1) '' S with hT
  let A : Set (Mat g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (SiegelComplexStructureOfCoords v - SiegelComplexStructureOfCoords v').map l}
  obtain ⟨⟨L, hL⟩, hext⟩ := a1c g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (Mat g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(a1b g' X.π.range _ l).2 ?_, (a1b g' X.π.range _ l).1 (k5 g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : InSymplecticLieAlgebra (SiegelComplexStructureOfCoords (X.pr q.2.1)) := (j1 g' _ (X.an q hq).2).2.1.2.1
    have h2 : InSymplecticLieAlgebra (SiegelComplexStructureOfCoords (X.pr q'.2.1)) := (j1 g' _ (X.an q' hq').2).2.1.2.1
    unfold InSymplecticLieAlgebra at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      SiegelComplexStructureOfCoords v - SiegelComplexStructureOfCoords v' ∈ realSpan (LieSubalgebra.lieSpan ℚ (Mat g' ℚ) A : Set (Mat g' ℚ)) := fun v hv v' hv' =>
    (a1a g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, hv, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (Mat g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, hv, v', hv', l, rfl⟩
    have := (a1a g' _ _).1 (hm v hv v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (hext c ((hL c).1 (hle hc)).2).1
      have := hk (SiegelComplexStructureOfCoords (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((j3 g').2.2 _).2 _ (X.an q hq).2, ← X.equi δ q hq]
      exact hdiff _ ⟨_, hcov.stable δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end SiegelZilberPink.AxSchanuelOnArc
