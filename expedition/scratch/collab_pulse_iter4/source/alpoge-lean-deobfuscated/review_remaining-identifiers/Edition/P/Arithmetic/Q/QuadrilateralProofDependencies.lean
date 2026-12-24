/- Reading edition
Defines the low-genus quadrilateral target and the intermediate propositions connecting
valuation estimates, transfer, order-eight reduction, and classification over an algebraic
closure.
-/

import P.Arithmetic.D.DyadicResidueGapAndFourthPowerReductions
import P.Arithmetic.O.OcticFermatGenusOneClassification

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

def LowGenusQuadrilateralConclusion : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 →
    L), IsCurveFunctionField ℂ L → genus2 ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  AtNormalizedPlaces ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → GaussNorm.OctavicParametrization fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D)
def agreesWithPlaceOn (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := IsGeometricValuation K v ∧
    (∃ t, secondaryOrder (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, secondaryOrder (S.w d g) = secondaryOrder (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def HasCompatiblePlaceLifts {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, IsGeometricValuation K v → (∃ g ∈ B, secondaryOrder (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    agreesWithPlaceOn (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def ExistsCompatiblePlaceLifts : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : SquareStepGraph D B T, HasCompatiblePlaceLifts C
def UniformValuationHypotheses (L Θ : Γ) : Prop := L ≠ 0 ∧ secondaryOrder L = 0 ∧ Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧
    Θ < 1 ∧ One D S.projectedUnitValuation S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def SeventhPowerBound (L Θ : Γ) : Prop := pairMaxRatio S.projectedUnitValuation u = 1 →
    S.projectedUnitValuation (sumLogDerivRatios D u) ^ 7 ≤ S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 * L ^ 7
def UniformFourthPowerBound (Θ : Γ) : Prop := orderedPairBound D S.projectedUnitValuation u ≤
    S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ∧ ∀ d, orderedPairBound D (S.w d) u ≤ S.projectedUnitValuation 2 ^ 4 * Θ ^ 2
def OrderEightDirectionBound (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [orderWithinPairs (S.w d) u,
    swapPairs3 (orderWithinPairs (S.w d) u)],
  secondaryOrder (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 /
      b 3 ^ 2) ≤ S.projectedUnitValuation 8 ^ 4 * Θ ^ 2
end

def ForallUniformValuationSteps (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DirectionalValuationSystem 2 K F D → Γ → Prop) : Prop :=
  ForallNondegenerateSolutions fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationSystem 2 K F D) L Θ,
      UniformValuationHypotheses u S L Θ → P u S Θ

def VanishingOrdersZeroOrEight : Prop := ForallNondegenerateSolutions fun {K F} _ _ _ D u =>
    RegularDerivationWithConstantKernel D → IsCurveFunctionField K F → ExistsCompatiblePlaceLifts D →
  AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → AtNormalizedPlaces K u fun _ e => e = 0 ∨ e = 8
def CommonConditionFromAtlas : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : SquareStepRayCover l D),
    A.HasAdmissibleFactorizations → RegularDerivationWithConstantKernel D → ExistsCompatiblePlaceLifts D
def TwoAdicTransferWithCommonCondition : Prop := PadicModelTransfer fun p _ F _ _ D => p = 2 →
    RegularDerivationWithConstantKernel D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ ExistsCompatiblePlaceLifts D
def UniformParametersFromStrictGap : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation u < DiophantineExamples.pairValuationSup D
    (C.S x).projectedUnitValuation u →
  ∃ L Θ, ∀ y, UniformValuationHypotheses u (C.S y) L Θ ∧ SeventhPowerBound u (C.S y) L Θ
def TruncatedValuationStability : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ =>
    UniformFourthPowerBound u S Θ → (HasNonconstantReduction u S → S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤
    maxSwappedBound D S.projectedUnitValuation S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ Y < max (maxSwappedBound D S.projectedUnitValuation S.δ0 u)
      (S.projectedUnitValuation 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, swapPairs3 u],
    size2 (max (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) Y) =
        size2 (max (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) Y)
def MaximizerPersistsWithoutSymmetry : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ =>
    UniformFourthPowerBound u S Θ → DeltaMaximumBounds u S Θ → ¬ HasNonconstantReduction u S → ∀ b ∈ [u, swapPairs3 u],
  orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u →
      ∀ d, orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b = maxSwappedBound D S.projectedUnitValuation S.δ0 u
def SymmetricMaximizerExit : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ =>
    UniformFourthPowerBound u S Θ → DeltaMaximumBounds u S Θ → HasNonconstantReduction u S →
  ∃ b ∈ [u, swapPairs3 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b =
      maxSwappedBound D S.projectedUnitValuation S.δ0 u
def DirectionalOrderEstimates : Prop := ForallUniformValuationSteps fun {K _} _ _ _ {D} u S _ =>
    AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  HasCompatibleBoundaryPlace S q (fourthPowerComparisonSet D (S.δ d) u) d → ∀ b ∈ [orderWithinPairs
      (S.w d) u, swapPairs3 (orderWithinPairs (S.w d) u)],
    secondaryOrder (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ secondaryOrder (hTripleLeQuadruple D (S.w d) (S.δ d) b) ∧
    (8 ∣ secondaryOrder (S.w d (b 0 / b 1)) → 0 ≤ secondaryOrder (S.w d (b 0 / b 1 * normalizedLogDerivRatio D b ^ 8)) ∧
      0 ≤ secondaryOrder (S.w d (b 0 / b 1 * normalizedHalfSymbol D (S.δ d) b ^ 8))) ∧ (secondaryOrder (S.w d (b 0 / b 1)) ≠ 0 →
    hTripleLeQuadruple D (S.w d) (S.δ d) b ≠ 0 → secondaryOrder (hTripleLeQuadruple D (S.w d) (S.δ d) b) = 0 →
        secondaryOrder (S.w d (b 0 / b 1)) = 8 ∧
      hTripleLeQuadruple D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (normalizedLogDerivRatio D b *
          normalizedHalfSymbol D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def NoUniformEdgeOrOrderEightBound : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u =>
    AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, fourthPowerBaseSet D u ⊆ B →
  ∀ (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) L Θ, ¬ ∀ x,
      UniformValuationHypotheses u (C.S x) L Θ ∧ UniformFourthPowerBound u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ OrderEightDirectionBound u (C.S x) Θ d
def CurveFunctionFieldLift : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F →
      RegularDerivationWithConstantKernel D → (∀ i, u i ≠ 0) → u 0 = 1 →
  AtNormalizedPlaces K u (fun _ e => 8 ∣ e) → IsGeometricValuation K v → (∃ t, secondaryOrder (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ genus2 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ points2 K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def AtlasConstructionImpliesCommon : Prop := LabeledRadiusGraphExistence → ExistsControlledSquareDecomposition →
    QuadraticCorrectionBoundsOfLift → CommonConditionFromAtlas
def ModelAndAtlasImpliesTransfer : Prop := padicApproximateLogExists → NormalizedWeierstrassModelTransfer →
    DerivationFlowFromSmoothCubic → UnitDiscriminantAtlasWithChartData → LargeParameterAtlasWithChartData →
    CommonConditionFromAtlas → TwoAdicTransferWithCommonCondition
def EstimatesImplyUniformParameters : Prop := LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → UniformParametersFromStrictGap
def StabilityImpliesEdgeContradiction : Prop := TruncatedValuationStability → MaximizerPersistsWithoutSymmetry →
    SymmetricMaximizerExit → DirectionalOrderEstimates → NoUniformEdgeOrOrderEightBound
def BoundsImplyZeroOrEight : Prop := LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → UniformParametersFromStrictGap →
    DirectionalOrderEstimates → NoUniformEdgeOrOrderEightBound → VanishingOrdersZeroOrEight
def ReductionImpliesQuadrilateral : Prop := LowGenusModelExistence → CharZeroFourPolynomialDegreeBound →
    TwoAdicTransferWithCommonCondition → VanishingOrdersZeroOrEight → CurveFunctionFieldLift →
    GaussNorm.LowGenusFermatClassification → LowGenusQuadrilateralConclusion

end ArithmeticCore.QuadrilateralBound
