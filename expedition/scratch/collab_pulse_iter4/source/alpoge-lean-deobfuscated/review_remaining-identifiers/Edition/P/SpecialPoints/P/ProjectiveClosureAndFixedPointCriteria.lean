/- Reading edition
Formulates compact realization and bounded equation criteria for projective images,
together with transformation and local isolation conditions used to obtain bounded rank
embeddings.
-/

import P.SpecialPoints.T.TorsionValueReductionStatements
import P.PureShimura.Z.ZilberPinkInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
open W (domainComplexDimension reindexRat hasBoundedDenominator CoordinateRankEmbedding IsNondegenerate2)
open SubdataAndModularForms (coefficientSpace GradingRep)

def InZariskiClosure {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def leftKer (D : Datum2) {κ : Type} [Fintype κ] (M w : ℕ) (s : Vec2 D.n ℝ → κ → ℂ) : Prop := (∀ i, D.IsAutomorphicForm M w (s · i)) ∧
  ∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def signMatrix {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def CompactProjectiveRealization : Prop := ∀ (D : Datum2) M w (κ : Type) [Fintype κ] (s : Vec2 D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → leftKer D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (domainComplexDimension D + 1)) κ ℂ, IsNondegenerate2 D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ orbitSet (D.level2 M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → InZariskiClosure D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, NonzeroScalarProportional (s x) p
def CompactRealizationReduction : Prop := ThetaBaseExistence → ModelValuationsAndHeights.PrimeZeroLocusOpenDense → ModelValuationsAndHeights.ModelChartReductionBridge → ModularFunctionBounds.LinearProjectiveEmbedding → CompactProjectiveRealization
def HeightDominationExtension : Prop := ∀ (D : Datum2) k (κ : Type) [Fintype κ] (u : Vec2 D.n ℝ → κ → ℂ), Db D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, GradingRep D Γ Y → coefficientSpace D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def HeightDominationReduction : Prop := ThetaBaseExistence → ModularFunctionBounds.LinearProjectiveEmbedding → HeightDominationExtension
def SchemeClassFromZeroBound : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, ScaleAtLeast65536 R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, HasBoundedProjectiveCoords R (s y)) →
  coeffBound2 (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def BoundedProjectiveClosure : Prop := ∀ (D : Datum2) Γ k (κ : Type) [Fintype κ] (s : Vec2 D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, ScaleAtLeast65536 R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ domainComplexDimension D * (domainComplexDimension D + 1) ^ domainComplexDimension D ≤ d → (∀ i, coefficientSpace D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, coefficientSpace D Γ 1 k (f · i)) → LinearIndependentCoords D f → n ≤ Δ * (k + 1) ^ domainComplexDimension D) →
  (∃ L : Matrix (Fin (domainComplexDimension D + 1)) κ ℂ, IsNondegenerate2 D.X fun y => L *ᵥ s y) → (∀ y ∈ S, HasBoundedProjectiveCoords R (s y)) →
  (∀ j ≤ d, ∀ f, coefficientSpace D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → coeffBound2 (A 1 R) (InZariskiClosure D.X s)
def ProjectiveClosureReduction : Prop := ModelValuationsAndHeights.ModelChartReductionBridge → HomogeneousEquationDegreeCutoff → BoundedProjectiveClosure
def BoundedLevelChangeOfForms : Prop := ∀ (D : Datum2) α N, D.EquivariantBasisChanges D α → hasBoundedDenominator N α → hasBoundedDenominator N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.IsAutomorphicForm M k f → (D.IsAutomorphicForm (M * q) k fun y => j y ^ k * f (reindexRat α y)) ∧ ∃ g, D.IsAutomorphicForm (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (reindexRat α y)
def LevelChangeReduction : Prop := SubdataAndModularForms.ModelDimensionFormula → SubdataAndModularForms.HasPairedFlagTransfer → BoundedLevelChangeOfForms
def LevelThreeLocalFreeness : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.level2 3, p.2 = act2 γ p.1 → γ = 1
def LocalFreenessFromLieCharts : Prop := Lie.Comparison2 → LevelThreeLocalFreeness
def TripleProductDiagonalIsolation : Prop := ∀ (D : Datum2) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, CoordinateRankEmbedding D M w z Δ →
  CoordinateRankEmbedding D M₁ w₁ z₁ Δ₁ → FormAlgebra D y α → M ∣ M₁ → leftKer D M₁ w z' → (∀ x ∈ D.X, NonzeroScalarProportional (z (reindexRat α x)) (z' x)) →
  leftKer D M₁ (w₁ + (w + w)) (fun x => signMatrix (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, NonzeroScalarProportional (z₁ y) p₁ → NonzeroScalarProportional (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    InZariskiClosure D.X (fun x => signMatrix (z₁ x) (z x) (z' x)) (signMatrix q.1 q.2 q.2) → NonzeroScalarProportional (z₁ y) q.1 ∧ NonzeroScalarProportional (z y) q.2
def DiagonalIsolationReduction : Prop := ModelValuationsAndHeights.ModelChartReductionBridge → SubdataAndModularForms.QuadraticFieldExtensionBound → CompactProjectiveRealization → LevelThreeLocalFreeness → TripleProductDiagonalIsolation
def ContractingStabilizerReduction : Prop := Siegel2.F.domainAutomorphismProperties → SubdataAndModularForms.QuadraticFieldExtensionBound → BoundedContractingStabilizers (A 20)
def SamplingToRankEmbeddingReduction : Prop := ModelValuationsAndHeights.ModelChartReductionBridge → SubdataAndModularForms.QuadraticFieldExtensionBound → LinearDescentOfTrivialTorsionFiber → GlobalProportionalityOfForms → CompactProjectiveRealization → BoundedProjectiveClosure → BoundedLevelChangeOfForms → TripleProductDiagonalIsolation → BoundedContractingStabilizers (A 20) → ∀ F, MonotoneWithAckermannLowerBound F → RankEmbeddingsFromSampling F

end PureShimuraBounds2.ThetaCoordinateBounds
