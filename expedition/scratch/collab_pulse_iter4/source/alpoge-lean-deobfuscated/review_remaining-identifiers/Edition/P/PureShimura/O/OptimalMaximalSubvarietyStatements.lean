/- Reading edition
States propositions that optimal subvarieties are maximal inside bounded-degree
subvarieties, that optimality transfers through quotient by a finite-index subgroup, and
that translate intersections of cut-out sets have bounded complexity.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.A.AtypicalSetsAndArithmeticStructure
import P.PureShimura.A.AtypicalIntersectionMainConclusions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Siegel2.F (coordForm ImportedModel)

abbrev MaximalSubvarietyIn {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => Siegel2.F.Subvariety2 X 𝓕 Y ∧ Y ⊆ Z) W
def BoundedDegreeAlgebraicRelations : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ, ImportedModel X θ 𝒯 →
  Siegel2.F.Spec X θ SpecialSet2 sp KernelTestBounds ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight2 X θ δ V → SeparatedCountBound θ c {p ∈ V | ¬ Siegel2.F.IsOptimalAt X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, CutOutInWeight2 X θ δ V → ∀ W, Siegel2.F.Optimal2 X (coordForm θ) SpecialSet2 V W → ∃ Z, CutOutInWeight2 X θ N Z ∧ MaximalSubvarietyIn X (coordForm θ) Z W
def CountingToRelationsStep : Prop := Environment → BoundedDegreeAlgebraicRelations
def QuotientOptimalTransfer : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (SpecialSet2 isSpecial : Set A → Prop), Siegel4.FiniteIndexZilberPink.PeriodRepresentation a Λ X 𝓕 𝓕' → Siegel2.F.NoetherianClosedSystem X 𝓕 → (∀ S, SpecialSet2 S → ∀ γ, SpecialSet2 (a γ '' S)) →
  (∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = Siegel2.F.hom_isSaturated a ⊤ S) → Siegel2.F.hasSpecialClosure X 𝓕 SpecialSet2 →
    (∀ V W, Siegel2.F.Closed2 X 𝓕' V → Siegel2.F.Optimal2 X 𝓕' isSpecial V W → ∃ Y, Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V Y ∧ Siegel2.F.hom_isSaturated a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, Siegel2.F.Closed2 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W → ∃ V' ∈ 𝒦, Siegel2.F.Optimal2 X 𝓕' isSpecial (Siegel2.F.hom_isSaturated a ⊤ V') (Siegel2.F.hom_isSaturated a ⊤ W)) ∧
    (∀ Z W, Siegel2.F.Closed2 X 𝓕' Z → Siegel2.F.Subvariety2 X 𝓕 W → MaximalSubvarietyIn X 𝓕' Z (Siegel2.F.hom_isSaturated a ⊤ W) → MaximalSubvarietyIn X 𝓕 Z W) ∧
    ∀ Z W, Siegel2.F.Closed2 X 𝓕 Z → MaximalSubvarietyIn X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), MaximalSubvarietyIn X 𝓕' (Siegel2.F.hom_isSaturated a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (Siegel2.F.hom_isSaturated a ⊤ W)
def QuotientTransferReduction : Prop := Siegel2.F.hNPos4 → QuotientOptimalTransfer
def TranslateIntersectionComplexity : Prop := ∀ (D : Datum2) Γ (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, IsArithmeticSubgroup D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, CutOutInWeight2 D.X θ N Z →
    DefinedByLowDegreeForms D.L D.y₀ Γ C (orbitSet Γ (Z ∩ ⋂ q ∈ s, act2 (γ q).1 '' Z))
def TranslateComplexityReduction : Prop := Environment → HasFrameModularForms → TranslateIntersectionComplexity

end PureShimura2.FiniteCoords
