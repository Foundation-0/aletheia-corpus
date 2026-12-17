/- Reading edition
Defines boundedness conditions for Lie data, rational subspaces, representations and field
extensions, and formulates quantitative reduction and embedding statements linking them.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.PureShimura.H.HodgeRepresentationAssemblyStatements
import P.PureShimura.G.GaloisCompatibleLieRepresentations
import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates
import P.PureShimura.A.ArithmeticSourceHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix MvPolynomial
open PureShimura2.Lie (RationalSlTwoFrame IsSpecialPoint CoordinateRankEmbedding graphPoint isMinuscule wronskianDet2)
open PureShimura2.Top (TriBits FrameReduction HasCompatibleGaloisLift IteratedContraction)
open PureShimura2.W (reindexRat realSquareMatrix isIrreducibleDatum AdmissibleExtension)
open PureShimura2.SubdataAndModularForms (hMem8 complexRho Intertwining2 FixedLocusEmbedding GaussianFiltrationData)
abbrev Sc := ℕ → ℕ
abbrev IsIntegralAutomorph := ℂ ≃+* ℂ
abbrev IntSquareMatrix (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def forAllIteratedGrowthScales (X : Sc → Prop) : Prop := ∀ F, MonotoneWithAckermannLowerBound F → X (hxPolar F)

section
variable (R : ℕ) {n : ℕ}
def IsIrreducibleClosed {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, flagWeightsSatisfy R (x i)
def Condition {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, flagWeightsSatisfy R (M i j)
def BoxRow (L : LieLattice2 n) : Prop := ScaleAtLeast65536 R ∧ Small2 L R
def hasBoundedSpanningSet (U : RationalSubspace n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | IsIrreducibleClosed R x}
def IsBoundedIntegral (E : TriBits) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | flagWeightsSatisfy R z}
def SubFamily {L : LieLattice2 n} {J E r U} {A : IntSquareMatrix r} (P : RationalSlTwoFrame L J E A U) : Prop := IsBoundedIntegral R E ∧ ∀ i, IsIrreducibleClosed R (P.e i) ∧ IsIrreducibleClosed R (P.f i)
def boundedWeightRepresentation {L : LieLattice2 n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.DegreeCompatible L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ IsIrreducibleClosed R Q.h ∧ ∀ k, Condition R (Q.ρ (Pi.single k 1))
variable (D : Datum2)
def hasBoundedFrameReduction (E : TriBits) (P : FrameReduction D E → Prop) : Prop := isBoundedDatum D R ∧ IsBoundedIntegral R E ∧ ∃ p : FrameReduction D E, P p ∧ ∀ j, SubFamily R (p.P j)
def boundedSubspaceWithPrime (U₀ : RationalSubspace D.n) : Prop := hasBoundedSpanningSet R U₀ ∧ Top.CoordDual D U₀ ∧ ∃ E, hasBoundedFrameReduction R D E FrameReduction.everyAtom ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ IteratedContraction r (Module.finrank ℚ U₀) E
def hasBoundedFullSymmetricFrame : Prop := isBoundedDatum D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : IntSquareMatrix r) (P : RationalSlTwoFrame D.L J E A ⊤), IsSpecialPoint E ∧ P.IsGaloisCompatible2 ∧ Aᵀ = A ∧ 2 ≤ r ∧ SubFamily R P
def boundedPointAndTorus (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) : Prop := isBoundedDatum D R ∧ normProduct.IsAdaptedSelfCentralizingSubspace D c 𝔱 ∧ hasBoundedSpanningSet R 𝔱 ∧ IsIrreducibleClosed R c
def boundedPointAndMatrixPair (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : Prop := SubdataAndModularForms.CutOutInWeight2 D y t ∧ hasBoundedFullSymmetricFrame R D ∧ IsIrreducibleClosed R y ∧ ∀ i, ReducedFourVertexData R (t i)
def boundedSubdatumEmbedding (t : SquareMatrix D.n ℚ) (H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : Vec2 D.n ℝ) : Prop := FixedLocusEmbedding D t H φ c ∧ isBoundedDatum H R ∧ ReducedFourVertexData R φ ∧ IsIrreducibleClosed R c
variable {D} {m k : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ)
def boundedPolynomialMatrixLift (y : Vec2 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : SquareMatrix m ℚ) : Prop := SubdataAndModularForms.DualityCondition ρ ψ a y φ e ∧ ReducedFourVertexData R e ∧
  ∃ Ψ : SquareMatrix m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, productCoeff R (Ψ i j)) ∧ ∀ g G : SquareMatrix m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * hMem8 ψ * g = hMem8 ψ → g * (1 - hMem8 e) = 1 - hMem8 e → (∀ c ∈ Intertwining2 ρ a φ, hMem8 e * c * hMem8 e * g = g * (hMem8 e * c * hMem8 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {hMem8 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * hMem8 e = g * hMem8 e ∧
      Gᵀ * hMem8 ψ * G = hMem8 ψ ∧ (∀ c ∈ Intertwining2 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * complexRho ρ x = complexRho ρ x' * G) ∧
      ∀ x, ∃ x', G * complexRho ρ (hMem8 φ *ᵥ x) = complexRho ρ (hMem8 φ *ᵥ x') * G
structure BoundedRepresentationData (y : Vec2 D.n ℝ) (z : SquareMatrix m ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (e : Fin 2 → SquareMatrix m ℚ) : Prop where
  chartData2 : GaussianFiltrationData ρ ψ a y z t e ∧ boundedPointAndMatrixPair R D y t
  sz : m ≤ R ∧ (∀ i, ReducedFourVertexData R (ρ i)) ∧ ReducedFourVertexData R ψ ∧ ReducedFourVertexData R a ∧ Condition R z ∧ ∀ i, ReducedFourVertexData R (e i)
  sub : ∀ i, ∃ H φ c y' t', boundedSubdatumEmbedding R D (t i) H φ c ∧ boundedPointAndMatrixPair R H y' t' ∧ ∀ j, ∃ H' φ' c' e', boundedSubdatumEmbedding R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ Intertwining2 ρ a φ, b * hMem8 e' = hMem8 e' * b) ∧ boundedPolynomialMatrixLift R ρ ψ a (reindexRat φ y' + c) (φ * φ') e'
variable (D)
def CoordStepRel (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : Prop := ∃ m ρ ψ a z e, BoundedRepresentationData (m := m) R ρ ψ a y z t e
def hasBoundedRepresentationData : Prop := ∃ y t, CoordStepRel R D y t
end
variable (F : Sc)

def BoundedLinearSystemSolutions : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : TriBits), ScaleAtLeast65536 R → Fintype.card σ ≤ R → Condition R M → IsIrreducibleClosed R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ IsIrreducibleClosed (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ IsIrreducibleClosed (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ IsIrreducibleClosed (F R) y
def tripleNormLimit : Prop := ∀ (D : Datum2) R (U V : RationalSubspace D.n), BoxRow R D.L → (degreeBlock U ≤ Submodule.span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed R x} → hasBoundedSpanningSet (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → hasBoundedSpanningSet (F R) U) ∧ (∀ y, D.IsSpecialPoint y → IsIrreducibleClosed R y → hasBoundedSpanningSet (F R) (D.partner y)) ∧ (hasBoundedSpanningSet R U → (hasBoundedSpanningSet R V → hasBoundedSpanningSet (F R) (U ⊓ V)) ∧
    hasBoundedSpanningSet (F R) (D.lieCenter U) ∧ hasBoundedSpanningSet (F R) (D.shiftDerivation U) ∧ (∀ N, D.PrimePowerOrbitLocalSpec U N → ∃ N' ≤ F R, D.PrimePowerOrbitLocalSpec U N') ∧ (∀ y, D.IsAdmissibleExtension U y → U ≤ D.lieCenter U → IsIrreducibleClosed (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ Condition (F R) φ ∧ ∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def BoundedSeminormKernelGenerators : Prop := ∀ (D : Datum2) R k N (j : Vec2 D.n ℚ →ₗ[ℚ] SquareMatrix k ℂ) (v : Fin N → Vec2 D.n ℚ), ScaleAtLeast65536 R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, Condition R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : Datum2) (β : _) (β' : _), D'.EquivariantBasisChanges D β ∧ D.EquivariantBasisChanges D' β' ∧ β * β' = 1 ∧ reindexRat β D'.y₀ = D.y₀ ∧ BoxRow (F R) D'.L ∧
    (∀ x, Condition R (j x) → IsIrreducibleClosed (F R) (β' *ᵥ x)) ∧ (∀ i, Condition (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ matrixCentralizer z)
def frameTransportUnderBasisChange : Prop := ∀ (D D' : Datum2) β J E r (A : IntSquareMatrix r) U (P : RationalSlTwoFrame D.L J E A U), D.EquivariantBasisChanges D' β →
  ∃ P' : RationalSlTwoFrame D'.L (reindexRat β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.IsGaloisCompatible2 → P'.IsGaloisCompatible2) ∧ ∀ i, P'.e i = hMem8 β *ᵥ P.e i ∧ P'.f i = hMem8 β *ᵥ P.f i

def frameCoordinateAndSubspaceBounds : Prop := ∀ (D : Datum2) R J E r (A : IntSquareMatrix r) U (P : RationalSlTwoFrame D.L J E A U), BoxRow R D.L → J ∈ D.X → IsSpecialPoint E → SubFamily R P →
  r ≤ D.n ∧ IsIrreducibleClosed (F R) P.c ∧ hasBoundedSpanningSet (F R) U ∧ (J ∈ project2 U → IsIrreducibleClosed (F R) J)
def boundedFrameRescaling : Prop := ∀ (D : Datum2) R J E r (A : IntSquareMatrix r) U (P : RationalSlTwoFrame D.L J E A U) 𝔱 E₀, BoxRow R D.L → D.IsAdmissibleExtension 𝔱 J → D.lieCenter 𝔱 = 𝔱 → hasBoundedSpanningSet R 𝔱 → IsBoundedIntegral R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : RationalSlTwoFrame D.L J E₀ A U, SubFamily (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def BoundedToriAndFrameReductions : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → Top.IsVariableOrZero D → (∃ 𝔱, boundedPointAndTorus (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱 → boundedPointAndTorus (F R) D D.y₀ 𝔱) ∧
  (∃ E, hasBoundedFrameReduction (F R) D E FrameReduction.everyAtom) ∧ ∀ E (p : FrameReduction D E), p.everyAtom → 0 < D.n → hasBoundedFrameReduction (F R) D E FrameReduction.everyAtom
def embeddingDomainCorrespondence : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → PointedDifferentialAlgebra (F R) (· ∈ D.X)
def BoundedAbelianLieExtension : Prop := ∀ (D : Datum2) R (O : Set (Vec2 D.n ℝ)), isBoundedDatum D R → IsOpen O → PointedDifferentialAlgebra R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.IsAdmissibleExtension 𝔱 y ∧ D.lieCenter 𝔱 = 𝔱 ∧ hasBoundedSpanningSet (F R) 𝔱 ∧ IsIrreducibleClosed (F R) y
def boundedFullFrameExists : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → Lie.IsIrreducibleRational D.L → ∃ J ∈ D.X, ∃ E r A, IsSpecialPoint E ∧ ∃ P : RationalSlTwoFrame D.L J E (r := r) A ⊤,
  (∀ σ, isMinuscule A (P.μ σ)) ∧ SubFamily (F R) P ∧ IsIrreducibleClosed (F R) J
def ForAllThetaCoordinateModels (Q : ∀ (D : Datum2) (E : TriBits) {r : ℕ} (A : IntSquareMatrix r), RationalSlTwoFrame D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) E r (A : IntSquareMatrix r) (P : RationalSlTwoFrame D.L D.y₀ E A ⊤) R, isBoundedDatum D R → IsSpecialPoint E → SubFamily R P → Q D E A P R
def BoundedWeightReflection : Prop := ForAllThetaCoordinateModels fun D E _ A P R => P.IsGaloisCompatible2 → ∀ (σ₀ : IsIntegralAutomorph) i, ∃ J ∈ D.X, ∃ P' : RationalSlTwoFrame D.L J E A ⊤, P'.IsGaloisCompatible2 ∧ SubFamily (F R) P' ∧ IsIrreducibleClosed (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.Place2 E σ σ₀ → P'.μ σ = P.μ σ
def boundedWeightRealization : Prop := ForAllThetaCoordinateModels fun D E r A P R => P.IsGaloisCompatible2 → ∀ μ : IsIntegralAutomorph → Fin r → ℤ, (∀ σ, wronskianDet2 A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : RationalSlTwoFrame D.L J E A ⊤, P'.IsGaloisCompatible2 ∧ P'.μ = μ ∧ SubFamily (F R) P' ∧ IsIrreducibleClosed (F R) J
def weightRealizationFromReflections : Prop := ∀ F, MonotoneWithAckermannLowerBound F → BoundedWeightReflection F → boundedWeightRealization (integerLogHeight (hxPolar F))
def ResiduePowerLifting : Prop := ForAllThetaCoordinateModels fun D E' _ A P' R => ∀ E, IsSpecialPoint E → E' ≤ E → IsBoundedIntegral R E → ∃ (D' : Datum2) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), isBoundedDatum D' (F R) ∧
  Condition (F R) φ ∧ CoordinateRankEmbedding D'.L D.L φ ∧ D'.y₀ = graphPoint φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.boundedIntegralGeneratorData D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : RationalSlTwoFrame D'.L D'.y₀ E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = P'.μ ∧ SubFamily (F R) P
def boundedAbelianWeightRepresentation : Prop := ForAllThetaCoordinateModels fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.DegreeCompatible D.L D.y₀ E s, boundedWeightRepresentation (F R) Q
def boundedAbelianFrameLift : Prop := ForAllThetaCoordinateModels fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, HasCompatibleGaloisLift D D' α 0 ∧ ReducedFourVertexData (F R) α ∧ hasBoundedFrameReduction (F R) D' E fun _ => True
def PeriodRepresentationOfChartBounds : Prop := ForAllThetaCoordinateModels fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : HermitianTransfer.PeriodRepresentation D.L D.y₀ g m,
  (∀ i, ReducedFourVertexData (F R) (c.ρ i)) ∧ (∀ i, ReducedFourVertexData (F R) (c.z i)) ∧ IsIrreducibleClosed (F R) c.t

def DensePeriodSubspaceIsTop : Prop := ∀ (D H : Datum2) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, BoxRow R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → hasBoundedSpanningSet R (LinearMap.range φ.mulVecLin) → IsIrreducibleClosed R y → ad D.L ℝ (y - reindexRat φ H.y₀) * realMatrix φ = 0 →
  ∃ (H' : Datum2) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.EquivariantBasisChanges H β ∧ reindexRat β H'.y₀ = H.y₀ ∧ isBoundedDatum H' (F R) ∧ Condition (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, matrixCentralizer x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def boundedQuotientFamily : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → ∃ m ≤ F R, ∃ (H : Fin m → Datum2) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.IsIrreducibleRational (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ isBoundedDatum (H j) (F R) ∧ ReducedFourVertexData (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0
def BlockDiagonalFactorization : Prop := ∀ R m (H : Fin m → Datum2), ScaleAtLeast65536 R → m ≤ R → (∀ j, isBoundedDatum (H j) R) → ∃ (D : Datum2) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  isBoundedDatum D (F R) ∧ (∀ j, ReducedFourVertexData (F R) (ι j)) ∧ D.y₀ = ∑ j, realMatrix (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, Vec2 (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, Vec2 (H j).n ℝ, ∑ j, realMatrix (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, IsSpecialPoint E → (∀ j, ∃ p : FrameReduction (H j) E, p.everyAtom) → ∃ p : FrameReduction D E, p.everyAtom
def boundedCommonFieldExtension : Prop := ∀ R (s : Finset TriBits) n, ScaleAtLeast65536 R → n ≤ R → (∀ E ∈ s, IsSpecialPoint E ∧ IsBoundedIntegral R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ IsSpecialPoint E ∧ IsBoundedIntegral (F R) E ∧
  IteratedContraction r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def boundedAffineSubspaceLift : Prop := ∀ (D : Datum2) R, isBoundedDatum D R → ∃ D' α z U₀, HasCompatibleGaloisLift D D' α z ∧ boundedSubspaceWithPrime (F R) D' U₀ ∧ ReducedFourVertexData (F R) α ∧ IsIrreducibleClosed (F R) z ∧
  ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ project2 U₀
def affineSubspaceLiftFromInputs : Prop := ∀ F, MonotoneWithAckermannLowerBound F → frameCoordinateAndSubspaceBounds F → BoundedToriAndFrameReductions F → boundedFullFrameExists F → boundedWeightRealization F → ResiduePowerLifting F → boundedAbelianFrameLift F → DensePeriodSubspaceIsTop F → boundedQuotientFamily F → BlockDiagonalFactorization F → boundedCommonFieldExtension F → boundedAffineSubspaceLift (hxPolar F)
def positiveRepresentationTraceBounds : Prop := ∀ (D : Datum2) R, isIrreducibleDatum D → SubdataAndModularForms.HasNonscalarAdjointCommutant D → hasBoundedFullSymmetricFrame R D → ∃ y t m ϱ ψ a z e, BoundedRepresentationData (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (realSquareMatrix ψ * NormedSpace.exp ((Real.pi / 2) • LieFrameReduction.matrix_point_norm_two_sided ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ flagWeightsSatisfy (F R) q ∧ ∀ i, ∀ y ∈ D.X, reindexRat (t i) y = y →
    ∀ v ∈ D.pp y, reindexRat (t i) v = v → ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)
def boundedEmbeddingWithoutPeriodRep : Prop := ∀ (D₁ : Datum2) R, isBoundedDatum D₁ R → isIrreducibleDatum D₁ → (¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D₁.L D₁.y₀ g m)) →
  ∃ (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, boundedSubspaceWithPrime (F R) D (LinearMap.range ι.mulVecLin) ∧ hasBoundedRepresentationData (F R) D ∧ AdmissibleExtension D₁ D ι 1 X ∧ ReducedFourVertexData (F R) ι
def boundedEmbeddingFromInputs : Prop := ∀ F, MonotoneWithAckermannLowerBound F → boundedFullFrameExists F → boundedWeightRealization F → ResiduePowerLifting F → boundedCommonFieldExtension F → positiveRepresentationTraceBounds F → boundedEmbeddingWithoutPeriodRep (hxPolar F)
def uniformPrimeForSubspacePoints : Prop := ∀ R D U₀, boundedSubspaceWithPrime R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y

def BoundedWeightEigenbasis : Prop := ∀ D c 𝔱 R, boundedPointAndTorus R D c 𝔱 → (∀ U, normProduct.isAdaptedTripleBlock c 𝔱 U → hasBoundedSpanningSet (F R) U) ∧ {U | normProduct.isAdaptedTripleBlock c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (Vec2 D.n ℂ), (∀ i, IsIrreducibleClosed (F R) (e i)) ∧ ∀ i, (∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : SquareMatrix D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ degreeBlock 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end PureShimuraBounds2.LatticeExpressionJoinBound
