/- Reading edition
Defines bounded symplectic decompositions, compatible projections, and reduction
conditions controlling Lie algebra sizes, field degrees, and heights under transformations
and product decompositions.
-/

import P.MixedShimura.A.ArithmeticBoundsForMixedLieData
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence isSpecialUpTo DimensionReductionStatement GlobalSections2 symmetricSpan)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def Lower2 {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def Condition {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def degree4 (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def diagonalPullProduct (T₀ : CoordinateFamily (g₀ + r)) (T₁ : CoordinateFamily (g₁ + r)) : CoordinateFamily ((g₀ + g₁) + r) := pull ((degree4 r).map Int.cast) (reindexedBlockDiagonal T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def coordinateInclusionMatrix (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (SymplecticIndex g) (SymplecticIndex g₀) R := (1 : MatrixFamily g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : MatrixFamily g₀ R) : MatrixFamily g R := coordinateInclusionMatrix R f * A * (coordinateInclusionMatrix R f)ᵀ
def liftLie (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (MatrixFamily g₀ ℚ)))
def flattenMatrix {R : Type} (w : MixedShimura2.IsPowerProductForm g r R) : SymplecticIndex g × Fin r → R := fun p => w p.1 p.2
def IsCompatibleScaledProjector (τ : CoordinateFamily g) (D : ℕ) (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * rowSchedule (Fin r) (J (Fin g) ℤ) = rowSchedule (Fin r) (J (Fin g) ℤ) * P ∧ ThetaMatrixArithmetic.queryKey P ∈ ThetaMatrixArithmetic.IntLatticeEnd (rowSchedule (Fin r) (hcLe2 τ))
def IsTrivialOn (D : ℕ) (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ) (w : MixedShimura2.IsPowerProductForm g r ℚ) : Prop := ThetaMatrixArithmetic.queryKey P *ᵥ flattenMatrix w = (D : ℚ) • flattenMatrix w
def isDefinedAtLevel (M : ℕ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) : Prop := T ∈ siegelBlockMatrices g r ∧ FiniteDimensional ℚ k ∧ Special2.seq2 M ∈ k ∧ firstRadius k (co M T)
def isBoundedSplitData (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (L : Sub r) : Prop :=
  IsSplitGadget 𝔨 B L ∧ SpannedByBounded 𝔨.toSubmodule Y ∧ SpannedByBounded B Y ∧ SpannedByBounded L Y
def hasRightOrbitInclusion (𝔨 : Lie g₁) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g₁ r ℚ)) (L : Sub r) (T : CoordinateFamily ((g₀ + g₁) + r)) : Prop :=
  MixedShimura2.lieLocus (liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ MixedShimura2.lieLocus (MixedShimura2.partner T) T
def hasBoundedProductDecomposition (Y : ℕ) (T : CoordinateFamily ((g₀ + g₁) + r)) : Prop := ∃ (α : MatrixFamily ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ siegelBlockMatrices g₀ r,
  ∃ T₁ ∈ siegelBlockMatrices g₁ r, ∃ 𝔨 B L, IsLowFixingSymplectic α ∧ Lower2 D α ∧ D ≤ Y ∧ rationalSymplecticAction α T = diagonalPullProduct T₀ T₁ ∧ isBoundedSplitData Y 𝔨 B L ∧ Siegel2.IsAdmissibleExtension 𝔨 (tau2 T₁) ∧
    lowerUnit T₁ ∈ baseChangeSubmodule ℝ B ∧ hasRightOrbitInclusion 𝔨 B L (diagonalPullProduct T₀ T₁)

def BoundedSymplecticDiagonalization : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : MatrixFamily g ℚ), Condition X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, Condition ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : SymplecticIndex g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def BoundedSymplecticRepresentative : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : MatrixFamily (g + r) ℚ) D, IsLowFixingSymplectic α → Lower2 D α → ∃ γ, FixesLowVectors γ ∧ Condition ((D + 2) ^ c) (intToRat γ.1 * α)
def TransformedPairBound : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : MatrixFamily (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', IsLowFixingSymplectic α → IsLowFixingSymplectic α' → Lower2 D α →
  Lower2 D α' → depth4 𝔲 → smallAdmissibleCorrespondence 𝔲 Y T T' → smallAdmissibleCorrespondence 𝔲 ((D + Y + 2) ^ c) (rationalSymplecticAction α T) (rationalSymplecticAction α' T')
def BoundedTraceProjection : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), depth4 L → SpannedByBounded L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → ReducedFourVertexData r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : ReducedFourVertexData r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ baseChangeSubmodule K L
def BoundedInvariantProjector : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (Y : ℕ), SpannedByBounded B Y →
  (∀ w ∈ B, hcLe2 τ * realMatrix w ∈ baseChangeSubmodule ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ IsCompatibleScaledProjector τ D P ∧ ∀ w, w ∈ B ↔ IsTrivialOn D P w
def BoundedProjectorRealization : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ D (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ), IsCompatibleScaledProjector τ D P →
  ∃ (γ : SubFamily g) (𝔨 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)), Siegel2.IsAdmissibleExtension 𝔨 (act2 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    SpannedByBounded 𝔨.toSubmodule ((D + 2) ^ c) ∧ SpannedByBounded B ((D + 2) ^ c) ∧ ∀ w : MixedShimura2.IsPowerProductForm g r ℚ, intToRat γ.1 * w ∈ B ↔ IsTrivialOn D P w
def ProjectorTransportCongruence : Prop := ∀ g r σ (τ τ' : CoordinateFamily g) u D (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ), GaloisCompatibleData σ τ τ' u → IsCompatibleScaledProjector τ D P →
  ∃ P', IsCompatibleScaledProjector τ' D P' ∧ ∀ N : ℕ, 0 < N → uniformHeightOrSubspace.placeDividesInt N (rowSchedule (Fin r) (u N) * P - P' * rowSchedule (Fin r) (u N))
def BoundedSplitDataTransport : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : CoordinateFamily (g + r)) u (Y : ℕ) 𝔨 B L, GaloisThetaTransport2 σ T T' u → isBoundedSplitData Y 𝔨 B L →
  MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T → ∃ β D level14 B', IsLowFixingSymplectic β ∧ Lower2 D β ∧ D ≤ (Y + 2) ^ c ∧ isBoundedSplitData ((Y + 2) ^ c) level14 B' L ∧
    MixedShimura2.IsAdmissibleExtension (mk true level14 B' L) (rationalSymplecticAction β T')
def BlockDiagonalFactorization : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ siegelProof g₀, ∀ τ₁ ∈ siegelProof g₁, ∀ y : SymplecticIndex (g₀ + g₁) → ℝ,
  realOrder (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    realOrder τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * realOrder τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def DimensionUltraproduct : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (coordinateInclusionMatrix R f)ᵀ * coordinateInclusionMatrix R f = 1 ∧ J (Fin g) R * coordinateInclusionMatrix R f = coordinateInclusionMatrix R f * J (Fin g₀) R ∧
    ∀ j, coordinateInclusionMatrix R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : MixedShimura2.IsPowerProductForm g₀ r R) S, up (ih r f) (toSubmodule2 c a v S) = toSubmodule2 c (up f a) (coordinateInclusionMatrix R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ liftLie f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ MixedShimura2.degreeBlock (liftLie f 𝔩) ↔ ∃ Y₀ ∈ MixedShimura2.degreeBlock 𝔩, Y = up f Y₀
def ProductDecompositionCriterion : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ siegelBlockMatrices g₀ r, ∀ T₁ ∈ siegelBlockMatrices g₁ r, diagonalPullProduct T₀ T₁ ∈ siegelBlockMatrices (g₀ + g₁) r ∧
    hcLe2 (tau2 (diagonalPullProduct T₀ T₁)) = up (Fin.castAdd g₁) (hcLe2 (tau2 T₀)) + up (Fin.natAdd g₀) (hcLe2 (tau2 T₁)) ∧
    lowerUnit (diagonalPullProduct T₀ T₁) = coordinateInclusionMatrix ℝ (Fin.castAdd g₁) * lowerUnit T₀ + coordinateInclusionMatrix ℝ (Fin.natAdd g₀) * lowerUnit T₁ ∧ hSignSq (diagonalPullProduct T₀ T₁) = hSignSq T₀ + hSignSq T₁ ∧
    inducedMap (diagonalPullProduct T₀ T₁) = up (ih r (Fin.castAdd g₁)) (inducedMap T₀) + up (ih r (Fin.natAdd g₀)) (inducedMap T₁) - I • MixedShimura2.toC (lowerRightBlock2 (g₀ + g₁) r) ∧
    (∀ S : CoordinateFamily r, S.IsSymm → diagonalPullProduct (T₀ + idempotent_combination_mul g₀ S) (T₁ + idempotent_combination_mul g₁ (-S)) = diagonalPullProduct T₀ T₁) ∧
    (∀ M o (c : LayeredIndex (g₀ + g₁) M), co M (diagonalPullProduct T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, IsLowFixingSymplectic β → Lower2 D β → ∃ β', IsLowFixingSymplectic β' ∧ Lower2 D β' ∧ rationalSymplecticAction β' (diagonalPullProduct T₀ T₁) = diagonalPullProduct T₀ (rationalSymplecticAction β T₁)) ∧
  ∀ T ∈ siegelBlockMatrices (g₀ + g₁) r, hcLe2 (tau2 T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * hcLe2 (tau2 T) →
    ∃ T₀ ∈ siegelBlockMatrices g₀ r, ∃ T₁ ∈ siegelBlockMatrices g₁ r, T = diagonalPullProduct T₀ T₁
def SplitOrbitInclusion : Prop := ∀ g r (T : CoordinateFamily (g + r)) 𝔨 B L, IsSplitGadget 𝔨 B L → MixedShimura2.TorsionMatrixCompatibility (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = scaledBoxBudget b b'} → (∀ b ∈ B, toSubmodule2 0 0 b 0 ∈ specialHull (symmetricSpan r) T) →
  Siegel2.lieLocus 𝔨 (tau2 T) ⊆ Siegel2.lieLocus (Siegel2.partner (tau2 T)) (tau2 T) → MixedShimura2.lieLocus (mk false 𝔨 B L) T ⊆ MixedShimura2.lieLocus (MixedShimura2.partner T) T
def HeightElimination : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ siegelBlockMatrices g r, isSpecialUpTo X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ hasBoundedProductDecomposition Y (h ▸ T : CoordinateFamily ((g₀ + g₁) + r))
def LevelFieldTorsionCompatibility : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (T : CoordinateFamily (g + r)) k σ, isDefinedAtLevel M T k → MixedArithmeticBounds.IsTrivialOn k σ → ∃ u, GaloisThetaTransport2 σ T T u
def TransformDegreeHeightBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) k α D, isDefinedAtLevel M T k → IsLowFixingSymplectic α → Lower2 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ isDefinedAtLevel M (rationalSymplecticAction α T) k' ∧
    projectiveHeight (co M (rationalSymplecticAction α T)) ≤ (D + 2) ^ c * (projectiveHeight (co M T) + 1)
def ProductDescentDegreeHeightBound : Prop := ∀ g₁, EventuallyOnPositiveMultiples fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ siegelBlockMatrices g₀ r, ∀ T₁ ∈ siegelBlockMatrices g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  isDefinedAtLevel M (diagonalPullProduct T₀ T₁) k → isBoundedSplitData Y 𝔨 B L → Siegel2.IsAdmissibleExtension 𝔨 (tau2 T₁) → lowerUnit T₁ ∈ baseChangeSubmodule ℝ B → ∃ (S : CoordinateFamily r) (k' : ComplexSubfield), S.IsSymm ∧
    hSignSq T₁ - S ∈ baseChangeSubmodule ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ isDefinedAtLevel M (T₀ + idempotent_combination_mul g₀ S) k' ∧
    projectiveHeight (co M (T₀ + idempotent_combination_mul g₀ S)) ≤ (Y + 2) ^ c * (projectiveHeight (co M (diagonalPullProduct T₀ T₁)) + 1)
def ProductPairBound : Prop := ∀ g₀ g₁ r (T₀ baseTwin : CoordinateFamily (g₀ + r)) (T₁ T₁' : CoordinateFamily (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B level14 B' (L 𝔲 : Sub r),
  isBoundedSplitData N 𝔨 B L → isBoundedSplitData N level14 B' L → MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T₁ → MixedShimura2.IsAdmissibleExtension (mk true level14 B' L) T₁' → depth4 𝔲 →
  hasRightOrbitInclusion 𝔨 B L (diagonalPullProduct T₀ T₁) → smallAdmissibleCorrespondence (𝔲 ⊔ L) Y baseTwin T₀ → smallAdmissibleCorrespondence 𝔲 (N + Y) (diagonalPullProduct baseTwin T₁') (diagonalPullProduct T₀ T₁)

def RepresentativeFromExt : Prop := Ext → BoundedSymplecticRepresentative
def TransformedPairBoundReduction : Prop := Ext → ProductCompatibilityStatement → BoundedSymplecticRepresentative → TransformedPairBound
def TraceProjectionFromExt : Prop := Ext → BoundedTraceProjection
def InvariantProjectorFromExt : Prop := Ext → BoundedInvariantProjector
def ProjectorRealizationFromExt : Prop := Ext → BoundedProjectorRealization
def ProjectorTransportFromExt : Prop := Ext → ProjectorTransportCongruence
def SplitDataTransportReduction : Prop := Ext → BoundedTraceProjection → BoundedInvariantProjector → BoundedProjectorRealization → ProjectorTransportCongruence → BoundedSplitDataTransport
def EmbeddingIdentitiesFromExt : Prop := Ext → DimensionUltraproduct
def ProductIdentitiesReduction : Prop := Ext → ProductCompatibilityStatement → BlockDiagonalFactorization → DimensionUltraproduct → ProductDecompositionCriterion
def SplitOrbitInclusionFromExt : Prop := Ext → SplitOrbitInclusion
def ProductDecompositionReduction : Prop := Ext → BoundedSymplecticDiagonalization → DimensionUltraproduct → ProductDecompositionCriterion → SplitOrbitInclusion → HeightElimination
def LevelCompatibilityFromExt : Prop := Ext → LevelFieldTorsionCompatibility
def TransformHeightReduction : Prop := Ext → GlobalSections2 → HeightAxioms → ThetaSymmetry → NormalizedEvaluationBound → LevelFieldTorsionCompatibility → EvaluationFieldDegreeBound → TransformDegreeHeightBound
def TraceBoundsFromEvaluationData : Prop := Ext → GlobalSections2 → HeightAxioms → ThetaSymmetry → BoundedInvariantProjector → NormalizedEvaluationBound → LevelFieldTorsionCompatibility → EvaluationFieldDegreeBound → TraceExponentialBounds
def ProductDescentHeightReduction : Prop := Ext → GlobalSections2 → HeightAxioms → BoundedTraceProjection → ProductDecompositionCriterion → TraceExponentialBounds → ProductDescentDegreeHeightBound
def ProductPairBoundReduction : Prop := Ext → WeaklySpecialLatticeStatement → ProductCompatibilityStatement → DimensionUltraproduct → ProductDecompositionCriterion → ProductPairBound
def EffectiveProductReduction : Prop := Ext → GaloisTransportUnique → GlobalSections2 → TransformedPairBound → BoundedSplitDataTransport → ProductDecompositionCriterion → HeightElimination → TransformDegreeHeightBound → ProductDescentDegreeHeightBound → ProductPairBound → DimensionReductionStatement
end MixedShimura2.PointedDifferentialAlgebra
