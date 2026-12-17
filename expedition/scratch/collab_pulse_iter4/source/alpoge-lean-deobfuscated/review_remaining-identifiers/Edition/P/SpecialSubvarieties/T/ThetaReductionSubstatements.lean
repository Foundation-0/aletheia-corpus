/- Reading edition
Defines homogeneous theta quotients, local product expansions, and several intermediate
propositions linking zeros of automorphic forms to zeros of theta polynomials, used to
assemble the main reduction.
-/

import P.SpecialSubvarieties.M.MixedShimuraZilberPinkStatements
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace Siegel4
open Matrix Complex Siegel4.Uniformity2
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie LayeredIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR thetaConstantAtLevel ratIndicator thetaForms diagonal_equalizer_stable GradingRep TorsionMatrixCompatibility IsAdmissibleExtension lieLocus CongruentMod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def graphPoint (δ : SubFamily g) : MatrixFamily g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure IsHomogeneousThetaQuotient (X : Set (CoordinateFamily g)) (M b : ℕ) (u : CoordinateFamily g → ℂ) : Prop where
  holomorphic : IsHolomorphicAtIdentity X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, thetaConstantAtLevel M τ' = s • thetaConstantAtLevel M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖thetaConstantAtLevel M τ‖ ^ b
structure HasLocalProductExpansion (𝔥 : Lie g) {G : Type} [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) (j : G → CoordinateFamily g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (LayeredIndex g M))) : Prop where
  chartData2 : ActionCompatibilityData 𝔥 a j w
  grading_rep : GradingRep g M 𝒯
  left_combined_of_linear_input : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, DegreeCompatible 𝔥 a j w γ δ
  sep : ∀ δ ∈ diagonal_equalizer_stable g M, ∀ τ ∈ domain2 𝔥, act2 δ.1 τ ∈ domain2 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ domain2 𝔥,
    a γ σ = act2 δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def BoundedThetaActionMatrices : Prop := ∀ g, (∀ (δ : SubFamily g) τ, symplecticAction (graphPoint δ) τ = act2 δ.1 τ ∧ automorphyDenominator (graphPoint δ) τ = den δ.1 τ) ∧
  (∀ δ : SubFamily g, graphPoint δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : CoordinateFamily g, symplecticAction 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, IsHolomorphicAtIdentity (siegelProof g) (fun τ => (automorphyDenominator u τ).det) ∧ (∀ p q, IsHolomorphicAtIdentity (siegelProof g) fun τ => symplecticAction u τ p q) ∧
    ∀ τ ∈ siegelProof g, symplecticAction u τ ∈ siegelProof g ∧ hcLe2 (symplecticAction u τ) = u * hcLe2 τ * u⁻¹ ∧
      ‖(automorphyDenominator u τ).det‖ ^ 2 * ((symplecticAction u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        symplecticAction (v * u) τ = symplecticAction v (symplecticAction u τ) ∧ automorphyDenominator (v * u) τ = automorphyDenominator v (symplecticAction u τ) * automorphyDenominator u τ
def LevelCongruenceNormalizes : Prop := ∀ g (𝔥 : Lie g) τ₀, IsAdmissibleExtension 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : SubFamily g, CongruentMod M₀ δ.1 1 →
  ∀ τ ∈ domain2 𝔥, act2 δ.1 τ ∈ domain2 𝔥 → IsPlaneNorm 𝔥 (graphPoint δ)
def ConjugateCongruenceIntegrality : Prop := ∀ g (𝔥 : Lie g) τ₀, IsAdmissibleExtension 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, IsPlaneNorm 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : SubFamily g, CongruentMod N δ.1 1 → IsPlaneNorm 𝔥 (graphPoint δ) → ∃ δ' : SubFamily g, u * graphPoint δ = graphPoint δ' * u
def ArithmeticDatumReduction : Prop := BoundedThetaActionMatrices → ConjugateCongruenceIntegrality → ArithmeticSubgroupGivesDatum
def commonModelFieldGenerator : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∀ b u, IsHomogeneousThetaQuotient (lieLocus 𝔩 τ₀) M b u →
  Closed2 (lieLocus 𝔩 τ₀) (thetaForms M) {τ ∈ lieLocus 𝔩 τ₀ | u τ = 0}
def ThetaModularProducts : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w G₀ M 𝒯, HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ forms2 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ IsHomogeneousThetaQuotient (domain2 𝔥) M b fun τ => ratIndicator M T τ * f τ ^ e
def ThetaZerosAsModularZeros : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w G₀ M 𝒯, HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ diagonal_equalizer_stable g M, ∀ τ ∈ domain2 𝔥, a γ τ = act2 δ.1 τ) ∧
    ∀ h ∈ thetaForms M, ∃ f ∈ forms2 𝔥 a j w Λ, ∀ τ ∈ domain2 𝔥, f τ = 0 ↔ h τ = 0
def GaloisEquivThetaRatios : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w, ActionCompatibilityData 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ forms2 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ forms2 𝔥 a j w Λ, ∀ τ ∈ domain2 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ forms2 𝔥 a j w Γ, ∀ τ ∈ domain2 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def uniformThetaSelfBound : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w G₀ M 𝒯, HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, Closed2 (domain2 𝔥) (forms2 𝔥 a j w Γ) W ↔ Closed2 (domain2 𝔥) (thetaForms M) W ∧ hom_isSaturated a Γ W = W
def uniformBoundFromThetaSelfPairs : Prop := commonModelFieldGenerator → ThetaModularProducts → ThetaZerosAsModularZeros → GaloisEquivThetaRatios → uniformThetaSelfBound
def embeddingDomainCorrespondence : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w, ActionCompatibilityData 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ imageSubalg ≤ 𝔥, a γ '' domain2 𝔨 = domain2 imageSubalg
def uniformDimensionWitnessBound : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop), Siegel2.F.NoetherianClosedSystem X 𝓕 →
  Siegel2.F.hasSpecialClosure X 𝓕 SpecialSet2 → SpecialSet2 S → D ⊆ S → (∀ Z Z', Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  Siegel2.F.NoetherianClosedSystem D 𝓕 ∧ (∀ W, Subvariety2 X 𝓕 W → W ⊆ S → Subvariety2 D 𝓕 (W ∩ D)) ∧ chains2 D 𝓕 D = chains2 X 𝓕 S ∧
    Siegel2.F.hasSpecialClosure D 𝓕 (fun Y => ∃ T, SpecialSet2 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (OptFinite2 X 𝓕 SpecialSet2 → OptFinite2 D 𝓕 fun Y => ∃ T, SpecialSet2 T ∧ T ⊆ S ∧ Y = T ∩ D)
def BoundedPolynomialForIntegrality : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w G₀ M 𝒯, HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ forms2 𝔥 a j w ⊤, ∀ τ₀ ∈ domain2 𝔥, f τ₀ ≠ 0 → ∃ k f', IsForm2 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ domain2 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ domain2 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def uniformFromCore : Prop := LevelCongruenceNormalizes → ThetaZerosAsModularZeros → GaloisEquivThetaRatios → uniformThetaSelfBound → embeddingDomainCorrespondence → uniformDimensionWitnessBound → Quantitative2

example {A : Type} (X : Set A) 𝓕 SpecialSet2 : OptFinite2 X 𝓕 SpecialSet2 = Siegel2.F.OptFinite2 X 𝓕 SpecialSet2 ∧
  AtypFinite2 X 𝓕 SpecialSet2 = Siegel2.F.AtypFinite2 X 𝓕 SpecialSet2 := ⟨rfl, rfl⟩

end Siegel4
