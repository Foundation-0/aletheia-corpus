/- Reading edition
Defines the group action on fibre points and shows it is unital, multiplicative,
continuous and analytic, so the elements preserving a connected component form a subgroup
covering that component.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

section
variable {g : ActionDatum} {d e : Type}

private def fiberAct (γ : SubFamily g) (x : ParameterFiberPair g d e) : ParameterFiberPair g d e := (x.1, actFiber γ x.2)

private lemma fiberAct_one (hIndexJ : ActionCocycleIdentities) (x : ParameterFiberPair g d e) : fiberAct 1 x = x := by
  simp only [fiberAct, actFiber, (hIndexJ g x.2.1).1]

private lemma fiberAct_mul (hIndexJ : ActionCocycleIdentities) (γ' γ : SubFamily g) (x : ParameterFiberPair g d e)
    (hx : InDomain γ x.2.1) : fiberAct (γ' * γ) x = fiberAct γ' (fiberAct γ x) := by
  simp only [fiberAct, actFiber, ((hIndexJ g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)}

private lemma continuousOn_fiberAct (hIndexJ : ActionCocycleIdentities) (hS : IsEquivariantSheetCover h S Γ) {γ : SubFamily g} (hγ : γ ∈ Γ) :
    ContinuousOn (fiberAct γ) S := by
  intro x hx
  have ha : ContinuousAt (act5 γ) x.2.1 :=
    ((hIndexJ g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : ParameterFiberPair g d e => (y.1, (act5 γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : ParameterFiberPair g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma fiberAct_mem_component (hIndexJ : ActionCocycleIdentities) (hS : IsEquivariantSheetCover h S Γ) {p : ParameterFiberPair g d e} {γ : SubFamily g}
    (hγ : γ ∈ Γ) {x : ParameterFiberPair g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : fiberAct γ x ∈ connectedComponentIn S p) {y : ParameterFiberPair g d e}
    (hy : y ∈ connectedComponentIn S p) : fiberAct γ y ∈ connectedComponentIn S p := by
  have hsub : fiberAct γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.exists_stabilize_of_monotone γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (fiberAct γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((continuousOn_fiberAct hIndexJ hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def componentStabilizer (hIndexJ : ActionCocycleIdentities) (hS : IsEquivariantSheetCover h S Γ) (p : ParameterFiberPair g d e) (hp : p ∈ S) : Subgroup (SubFamily g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, fiberAct γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [fiberAct_one hIndexJ]⟩
  mul_mem' := by
    intro a b haMem15 hBCond
    obtain ⟨ha, haSpec14⟩ := haMem15
    obtain ⟨hb, hBAction⟩ := hBCond
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [fiberAct_mul hIndexJ a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact haSpec14 _ (hBAction y hy)
  inv_mem' := by
    intro a haMem15
    obtain ⟨ha, haSpec14⟩ := haMem15
    have hPMemComponent := mem_connectedComponentIn hp
    have hInvAction : fiberAct a⁻¹ (fiberAct a p) = p := by
      rw [← fiberAct_mul hIndexJ a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, fiberAct_one hIndexJ]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact fiberAct_mem_component hIndexJ hS (Γ.inv_mem ha) (haSpec14 p hPMemComponent) (by rw [hInvAction]; exact hPMemComponent) hy

private lemma analytic_fiberAct_comp (hIndexJ : ActionCocycleIdentities) (hS : IsEquivariantSheetCover h S Γ) {γ : SubFamily g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → StepFiber g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (hGraphMem2 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => actFiber γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (act5 γ) (σ w).1 := ((hIndexJ g (σ w).1).2 γ ((hS.mem _ (hGraphMem2 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (act5 γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : StepFiber g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : StepFiber g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := act5 γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma ball_mem_component_of_point (hIndexJ : ActionCocycleIdentities) (hS : IsEquivariantSheetCover h S Γ) {p : ParameterFiberPair g d e} {γ : SubFamily g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → StepFiber g e} {w0 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball w0 r)) (hGraphMem2 : ∀ w ∈ ball w0 r, (w, σ w) ∈ S)
    {hWidthBound : d → ℂ} (hw1 : hWidthBound ∈ ball w0 r) (h1 : (hWidthBound, actFiber γ (σ hWidthBound)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball w0 r, (w, actFiber γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => fiberAct γ (w, σ w)) (ball w0 r) :=
    (continuousOn_fiberAct hIndexJ hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) hGraphMem2
  have hsub : (fun w => fiberAct γ (w, σ w)) '' ball w0 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.exists_stabilize_of_monotone γ hγ _ (hGraphMem2 w hw)
  have := ((convex_ball w0 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have hGammaMemComponent : fiberAct γ (hWidthBound, σ hWidthBound) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq hGammaMemComponent] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem connected_component_covering : ComponentCoverFromAction := by
  intro hIndexJ g d e _ _ h S Γ hS p hp
  classical
  refine ⟨componentStabilizer hIndexJ hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro w0 hw0
    obtain ⟨r, hr, 𝓑, hfin, hSection, hcov⟩ := hS.loc w0 hw0
    let good : ((d → ℂ) → StepFiber g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball w0 r, (w, actFiber γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → StepFiber g e) → SubFamily g := fun σ => if hg : good σ then hg.choose else 1
    have hPickSpec : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball w0 r, (w, actFiber (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => actFiber (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨hSigmaMem7, hg⟩, rfl⟩
      obtain ⟨hγ, hWidthBound, hw1, h1⟩ := hPickSpec σ hg
      exact ⟨analytic_fiberAct_comp hIndexJ hS hγ (hSection σ hSigmaMem7).1 (hSection σ hSigmaMem7).2,
        ball_mem_component_of_point hIndexJ hS hγ (hSection σ hSigmaMem7).1 (hSection σ hSigmaMem7).2 hw1 h1⟩
    · intro q hq hQNear
      obtain ⟨γ, hγ, σ, hSigmaMem7, hQRepresentation⟩ := hcov q (hCS hq) hQNear
      have hg : good σ := ⟨γ, hγ, q.1, hQNear, by rw [← hQRepresentation]; exact hq⟩
      obtain ⟨hPickMem, hWidthBound, hw1, h1⟩ := hPickSpec σ hg
      have hSectionComponent := ball_mem_component_of_point hIndexJ hS hPickMem (hSection σ hSigmaMem7).1 (hSection σ hSigmaMem7).2 hw1 h1
      have hden : InDomain (pick σ) (σ q.1).1 :=
        (hS.mem _ ((hSection σ hSigmaMem7).2 q.1 hQNear)).2 _ hPickMem
      have hActionEqQ : fiberAct (γ * (pick σ)⁻¹) (q.1, actFiber (pick σ) (σ q.1)) = q := by
        have := fiberAct_mul hIndexJ (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show fiberAct _ (fiberAct (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl hQRepresentation.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem hPickMem)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => fiberAct_mem_component hIndexJ hS hδ (hSectionComponent q.1 hQNear)
        (by rw [hActionEqQ]; exact hq) hy⟩, _, ⟨σ, ⟨hSigmaMem7, hg⟩, rfl⟩, (congrArg Prod.snd hActionEqQ).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end PureShimura2.FunctionalTranscendence
