/- Reading edition
Defines scale-domination relations and statements bounding number field data, root space
decompositions, transported weight structures, integral subdata, product data, subspace
counts and period representations in terms of a growth function.
-/

import P.SpecialPoints.D.DecompositionAndLatticeStatements
import P.SpecialPoints.B.BoundedRepresentationStatements
import P.PureShimura.I.InvariantSubspaceProductDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix MvPolynomial Finset
open PureShimura2.Lie (RationalSlTwoFrame IsSpecialPoint)
open PureShimura2.Top (TriBits HasCompatibleGaloisLift)
open PureShimura2.W (reindexRat isIrreducibleDatum AdmissibleExtension)
open PureShimura2.SubdataAndModularForms (hMem8)
open PureShimura2.LT.M (GaloisTraceDual)
def DominatesIterates (F G : Sc) : Prop := MonotoneWithAckermannLowerBound F ∧ ∀ R, hxPolar F R ≤ G R
def DominatesLogIterates (F G : Sc) : Prop := MonotoneWithAckermannLowerBound F ∧ ∀ R, integerLogHeight (hxPolar F) R ≤ G R
variable (F : Sc)
def jetRowReconstruction : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], ScaleAtLeast65536 R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, productCoeff R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → IsIrreducibleClosed (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, Condition R M → x ≠ 0 → M *ᵥ x = l • x → flagWeightsSatisfy (F R) l
def BoundedNumberFieldAndConjugates : Prop := ∀ R (E : TriBits), ScaleAtLeast65536 R → IsBoundedIntegral R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : GaloisTraceDual E, K.d ≤ F R ∧ IsIrreducibleClosed (F R) K.a ∧ IsIrreducibleClosed (F R) K.b) ∧
  (∀ (K : GaloisTraceDual E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, flagWeightsSatisfy (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (IsSpecialPoint E → (∀ E' : TriBits, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → IsBoundedIntegral (F R) E') ∧
    (∃ α ∈ E, flagWeightsSatisfy (F R) α ∧ star α = -α ∧ ∀ σ τ : IsIntegralAutomorph, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, flagWeightsSatisfy (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → LT.A.Place2 E σ ρ) ∧
      ∃ T : Finset IsIntegralAutomorph, #T ≤ F R ∧ (∀ ρ : IsIntegralAutomorph, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def RootSpaceDecomposition : Prop := ∀ (D : Datum2) 𝔱 y, D.IsAdmissibleExtension 𝔱 y → D.lieCenter 𝔱 = 𝔱 →
  let W := fun (l : Vec2 D.n ℚ → ℂ) (x : Vec2 D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ degreeBlock 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ degreeBlock 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def TorusElementsBounded : Prop := ∀ (D : Datum2) R (U : RationalSubspace D.n), BoxRow R D.L → hasBoundedSpanningSet R U → U ≤ D.lieCenter U → ∀ x ∈ degreeBlock U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → IsIrreducibleClosed (F R) x
def TransportAlongEmbedding : Prop := ∀ n m (L : LieLattice2 n) (L' : LieLattice2 m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : IntSquareMatrix r) U (P : RationalSlTwoFrame L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → realMatrix α * ad L ℝ J = ad L' ℝ J' * realMatrix α → (∀ i, hMem8 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : RationalSlTwoFrame L' J' E A U', P'.μ = P.μ ∧ (P.IsGaloisCompatible2 → P'.IsGaloisCompatible2) ∧ ∀ i, P'.e i = hMem8 α *ᵥ P.e i ∧ P'.f i = hMem8 α *ᵥ P.f i
def BoundedSubdatumBasis : Prop := ∀ (D H : Datum2) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, BoxRow R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → hasBoundedSpanningSet R (LinearMap.range φ.mulVecLin) → IsIrreducibleClosed R y → ad D.L ℝ (y - reindexRat φ H.y₀) * realMatrix φ = 0 →
  ∃ (H' : Datum2) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.EquivariantBasisChanges H β ∧ H.EquivariantBasisChanges H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ reindexRat β H'.y₀ = H.y₀ ∧
    isBoundedDatum H' (F R) ∧ Condition (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, matrixCentralizer x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def BoundedProductDatum : Prop := ∀ R m (H : Fin m → Datum2), ScaleAtLeast65536 R → m ≤ R → (∀ j, isBoundedDatum (H j) R) → ∃ D ι π, Top.U.IsDirectSumDecomposition D H ι π ∧ isBoundedDatum D (F R) ∧
  ∀ j, ReducedFourVertexData (F R) (ι j) ∧ ReducedFourVertexData (F R) (π j)
def NonabelianReduction : Prop := ForAllThetaCoordinateModels fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, HasCompatibleGaloisLift D D' α 0 ∧ ReducedFourVertexData (F R) α ∧ isBoundedDatum D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : RationalSlTwoFrame D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.IsGaloisCompatible2 ∧ (∃ σ, P'.μ σ ≠ 0) ∧ SubFamily (F R) P'
def BoundedSubspaceCount : Prop := BoundedWeightEigenbasis F ∧ ∀ D c 𝔱 R, boundedPointAndTorus R D c 𝔱 → {U | normProduct.isAdaptedTripleBlock c 𝔱 U}.encard ≤ F R
open PureShimura2.LieFrameReduction hiding Condition CoordStepRel in
def BoundedConjugatorPairRanked : Prop := ForAllEmbeddedDomainCoordinates fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ScaleAtLeast65536 R → r ≤ R → #s ≤ R → IsIrreducibleClosed R h → OddBlockData A 𝓜 I I' β → ∃ K K', Condition (F R) K ∧
  Condition (F R) K' ∧ (∀ I₁, I ⊆ I₁ → IsAdmissibleConjugator E h ν (𝔪 I₁) K K') ∧ (∀ C, fiberTranslationCentralizer (𝔪 I) C → C * K = K * C) ∧ TrivialAnticommutant ν (𝔪 I) (fun i => Upper s (I' i) (π i)) K K' ∧
  ∀ col, RealizationData A 𝓜 ϖ s col I' β π → LieFrameReduction.CoordStepRel (fun i => Upper s (I' i) (π i)) K'
def HasBoundedPeriodRep (R : ℕ) (D : Datum2) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : HermitianTransfer.PeriodRepresentation D.L D.y₀ g m, (∀ i, ReducedFourVertexData R (c.ρ i)) ∧ (∀ i, ReducedFourVertexData R (c.z i)) ∧ IsIrreducibleClosed R c.t
def PeriodRepresentationBounds : Prop := boundedEmbeddingWithoutPeriodRep F ∧ ∀ (D : Datum2) R, isBoundedDatum D R → isIrreducibleDatum D → (∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) → HasBoundedPeriodRep (F R) D
end PureShimuraBounds2.LatticeExpressionJoinBound
