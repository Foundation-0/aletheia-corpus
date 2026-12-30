import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

section
variable {g : ℕ} {d e : Type}

private def moveBy (γ : Sp g) (x : Tot g d e) : Tot g d e := (x.1, actF γ x.2)

private lemma moveBy_one (hJ : J2g) (x : Tot g d e) : moveBy 1 x = x := by
  simp only [moveBy, actF, (hJ g x.2.1).1]

private lemma moveBy_mul (hJ : J2g) (γ' γ : Sp g) (x : Tot g d e)
    (hx : (den γ.1 (sym x.2.1)).det ≠ 0) : moveBy (γ' * γ) x = moveBy γ' (moveBy γ x) := by
  simp only [moveBy, actF, ((hJ g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (Tot g d e)} {Γ : Subgroup (Sp g)}

private lemma continuousOn_moveBy (hJ : J2g) (hS : IsCov h S Γ) {γ : Sp g} (hγ : γ ∈ Γ) :
    ContinuousOn (moveBy γ) S := by
  intro x hx
  have ha : ContinuousAt (actV γ) x.2.1 :=
    ((hJ g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : Tot g d e => (y.1, (actV γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : Tot g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma moveBy_mem_component (hJ : J2g) (hS : IsCov h S Γ) {p : Tot g d e} {γ : Sp g}
    (hγ : γ ∈ Γ) {x : Tot g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : moveBy γ x ∈ connectedComponentIn S p) {y : Tot g d e}
    (hy : y ∈ connectedComponentIn S p) : moveBy γ y ∈ connectedComponentIn S p := by
  have hsub : moveBy γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.stable γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (moveBy γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((continuousOn_moveBy hJ hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def stab (hJ : J2g) (hS : IsCov h S Γ) (p : Tot g d e) (hp : p ∈ S) : Subgroup (Sp g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, moveBy γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [moveBy_one hJ]⟩
  mul_mem' := by
    intro a b hamem hbmem
    obtain ⟨ha, hCa⟩ := hamem
    obtain ⟨hb, hCb⟩ := hbmem
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [moveBy_mul hJ a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact hCa _ (hCb y hy)
  inv_mem' := by
    intro a hamem
    obtain ⟨ha, hCa⟩ := hamem
    have hpC := mem_connectedComponentIn hp
    have hback : moveBy a⁻¹ (moveBy a p) = p := by
      rw [← moveBy_mul hJ a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, moveBy_one hJ]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact moveBy_mem_component hJ hS (Γ.inv_mem ha) (hCa p hpC) (by rw [hback]; exact hpC) hy

private lemma analyticOnNhd_actF (hJ : J2g) (hS : IsCov h S Γ) {γ : Sp g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → Fib g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (hσS : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => actF γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (actV γ) (σ w).1 := ((hJ g (σ w).1).2 γ ((hS.mem _ (hσS w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (actV γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : Fib g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : Fib g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := actV γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma graph_mem_component (hJ : J2g) (hS : IsCov h S Γ) {p : Tot g d e} {γ : Sp g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → Fib g e} {w0 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball w0 r)) (hσS : ∀ w ∈ ball w0 r, (w, σ w) ∈ S)
    {w1 : d → ℂ} (hw1 : w1 ∈ ball w0 r) (h1 : (w1, actF γ (σ w1)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball w0 r, (w, actF γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => moveBy γ (w, σ w)) (ball w0 r) :=
    (continuousOn_moveBy hJ hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) hσS
  have hsub : (fun w => moveBy γ (w, σ w)) '' ball w0 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.stable γ hγ _ (hσS w hw)
  have := ((convex_ball w0 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h1' : moveBy γ (w1, σ w1) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h1'] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem covering_connectedComponent_implication : C2a_of := by
  intro hJ g d e _ _ h S Γ hS p hp
  classical
  refine ⟨stab hJ hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro w0 hw0
    obtain ⟨r, hr, 𝓑, hfin, hsec, hcov⟩ := hS.loc w0 hw0
    let good : ((d → ℂ) → Fib g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball w0 r, (w, actF γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → Fib g e) → Sp g := fun σ => if hg : good σ then hg.choose else 1
    have hpick : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball w0 r, (w, actF (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => actF (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨hσ𝓑, hg⟩, rfl⟩
      obtain ⟨hγ, w1, hw1, h1⟩ := hpick σ hg
      exact ⟨analyticOnNhd_actF hJ hS hγ (hsec σ hσ𝓑).1 (hsec σ hσ𝓑).2,
        graph_mem_component hJ hS hγ (hsec σ hσ𝓑).1 (hsec σ hσ𝓑).2 hw1 h1⟩
    · intro q hq hq1
      obtain ⟨γ, hγ, σ, hσ𝓑, hqσ⟩ := hcov q (hCS hq) hq1
      have hg : good σ := ⟨γ, hγ, q.1, hq1, by rw [← hqσ]; exact hq⟩
      obtain ⟨hγ1, w1, hw1, h1⟩ := hpick σ hg
      have hgraph := graph_mem_component hJ hS hγ1 (hsec σ hσ𝓑).1 (hsec σ hσ𝓑).2 hw1 h1
      have hden : (den (pick σ).1 (sym (σ q.1).1)).det ≠ 0 :=
        (hS.mem _ ((hsec σ hσ𝓑).2 q.1 hq1)).2 _ hγ1
      have hmove : moveBy (γ * (pick σ)⁻¹) (q.1, actF (pick σ) (σ q.1)) = q := by
        have := moveBy_mul hJ (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show moveBy _ (moveBy (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl hqσ.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem hγ1)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => moveBy_mem_component hJ hS hδ (hgraph q.1 hq1)
        (by rw [hmove]; exact hq) hy⟩, _, ⟨σ, ⟨hσ𝓑, hg⟩, rfl⟩, (congrArg Prod.snd hmove).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end SiegelZilberPink.AxSchanuelOnArc
