/- Reading edition
Relates two equivalent coordinate-boundedness predicates and defines statements on bounded
lattice bases, row spans, simple-factor decompositions, torus generators, subspace data
and torsion reduction rigidity.
-/

import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix
open PureShimura2.W (reindexRat isIrreducibleDatum)
theorem has_bounded_coords_iff {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : hasBoundedCoords K R x ↔ IsIrreducibleClosed R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def RepresentationIdentities : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), ScaleAtLeast65536 R → Fintype.card σ ≤ R → (∀ x ∈ S, IsIrreducibleClosed R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, IsIrreducibleClosed (F R) (b i).1
def BoundedSpanningSetComparison : Prop := ∀ R n (U : RationalSubspace n), ScaleAtLeast65536 R → n ≤ R → (hasBoundedSpanningSet R U → LinearGroup.SpannedByBounded U (F R)) ∧ (LinearGroup.SpannedByBounded U R → hasBoundedSpanningSet R U)
def BoundedSimpleDecomposition : Prop := ∀ D R, isBoundedDatum D R → ∃ m ≤ D.n, ∃ (E : Fin m → Datum2) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, isBoundedDatum (E j) (F R) ∧ isIrreducibleDatum (E j) ∧ ReducedFourVertexData (F R) (π j) ∧ ReducedFourVertexData (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, reindexRat (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0
def ExistsBoundedBaseRep : Prop := ∀ D 𝔱 R, isBoundedDatum D R → hasBoundedSpanningSet R 𝔱 → ModPFrobenius.One D 𝔱 → ∃ ρ : ModPFrobenius.firstRadius D 𝔱, (∀ i, IsIrreducibleClosed (F R) (ρ.e i)) ∧ Condition (F R) ρ.ω
def ExistsBoundedSubdomainData : Prop := ∀ D c 𝔱 U R, boundedPointAndTorus R D c 𝔱 → normProduct.isAdaptedTripleBlock c 𝔱 U → ∃ D₁ baseIndex10 φ z, Lattice3.holdsAfterForwardStep c 𝔱 U D₁ baseIndex10 φ z ∧ isBoundedDatum D₁ (F R) ∧ hasBoundedSpanningSet (F R) baseIndex10 ∧
  Condition (F R) φ ∧ IsIrreducibleClosed (F R) z
def BoundedTorusPolynomialGenerator : Prop := ∀ (D : Datum2) 𝔱 x R, BoxRow R D.L → hasBoundedSpanningSet R 𝔱 → LatticeModel.isAdmissibleTorusPoint D 𝔱 x → ∃ δ₀, hasTranslationInvariantSize.SeparatedByPoints D 𝔱 δ₀ ∧ ReducedFourVertexData (F R) δ₀ ∧
  (∀ δ, LatticeModel.isFixedTorusConjugate D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.complexAdjoint x = Polynomial.aeval (normProduct.ratMatrixToComplex δ₀) P
end PureShimuraBounds2.LatticeExpressionJoinBound
