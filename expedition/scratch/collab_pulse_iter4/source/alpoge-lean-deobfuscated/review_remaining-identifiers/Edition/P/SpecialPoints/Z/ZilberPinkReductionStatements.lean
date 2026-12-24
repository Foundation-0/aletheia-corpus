/- Reading edition
Defines the propositions describing zero loci of bounded homogeneous polynomials, Lie
frame reduction, bounded defining matrices, period coordinates, and the implications
linking these to the uniform main bound.
-/

import P.SpecialPoints.I.IntegerEquationsForHermitianDomains
import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.S.SupplementaryBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Q
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial

def IntSquareMatrix {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, productCoeff b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def LieFrameReduction : Prop := ∀ (D : Datum2) R U, isBoundedDatum D R → LatticeExpressionJoinBound.hasBoundedSpanningSet R U → D.Sub U → (domain2 D.L D.y₀ U).Nonempty → ∃ (H : Datum2) (α : _) (z : _),
  isBoundedDatum H (F R) ∧ ReducedFourVertexData (F R) α ∧ hasBoundedCoords ℝ (F R) z ∧ SymplecticGrowth H D α z ∧ domain2 D.L D.y₀ U = (realMatrix α *ᵥ · + z) '' H.X
def BoundedDefiningMatrices : Prop := forAllGenerators fun D C M R => ∀ Γ, D.level2 M ≤ Γ → Γ ≤ D.level2 1 → ∀ S, ComplexityAtMost2 D.L D.y₀ Γ R S → IntSquareMatrix (F R) D.X (C.θ M) S
def PeriodCoordinatesSatisfyDomain : Prop := forAllGenerators fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ImportedModel D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds2.F.AuxiliaryBounds D (C.θ M) θ' ζ' a ∧
    ∀ b S, ScaleAtLeast65536 b → IntSquareMatrix b D.X (C.θ M) S → CutOutOverIntegers2 D.L D.y₀ θ' (A 9 b) S
def HolomorphicCoordinateHeightComparison : Prop := ∀ (D : Datum2) M Γ, 0 < M → D.level2 M ≤ Γ → Γ ≤ D.level2 1 → ∀ S V W, Optimal2 D.L D.y₀ Γ V W →
  IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp2 D.L D.y₀ Γ W (V ∩ S)
def LieReductionFromGrowth : Prop := ∀ F, MonotoneWithAckermannLowerBound F → LatticeExpressionJoinBound.tripleNormLimit F → LatticeExpressionJoinBound.BoundedSubdatumBasis F → LieFrameReduction (hxPolar F)
def DefiningMatricesFromReduction : Prop := ∀ F, StrongGrowth F → AdaptedPolynomialBasis F → LieFrameReduction F → BoundedDefiningMatrices (hxPolar F)
def uniformFromCore : Prop := PureShimuraBounds2.F.SpecialStructureSpec → PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds → HolomorphicCoordinateHeightComparison → ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → BoundedDefiningMatrices F → EffectiveImportedModelExistence

end PureShimuraBounds2.Q
