/- Reading edition
Formulates explicit-exponent versions of multiplier existence, bounded centre
configuration and domain transition assertions about rational matrices and denominators,
and shows each implies its general counterpart.
-/

import P.PureShimura.Z.ZilberPinkInputStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.U.UniformAuxiliaryStatementsLevelFour
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open scoped Classical
def MultiplierExistenceExplicitStatement : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, IsNonvanishingForm2 D (D.level2 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm2 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, GradingRep D Γ Y → HasCompatibleGaloisLift D B (t i) l → coefficientSpace D Γ l k f → (∃ C', ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm2 D k f '' IsTrivialOn D (realSquareMatrix l)) C → ∃ y ∈ IsTrivialOn D (realSquareMatrix l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * norm2 D (k₀ + k) (u₀ * f) y)
theorem MultiplierExistenceExplicitStatement.to_combined_input : MultiplierExistenceExplicitStatement  → LargeWeightMultiplierExists  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MultiplierExistenceExplicitStatement.coe : Coe (MultiplierExistenceExplicitStatement ) (LargeWeightMultiplierExists ) := ⟨MultiplierExistenceExplicitStatement.to_combined_input⟩
def CenterConfigurationExplicitStatement : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X y t => HasNonscalarAdjointCommutant D ∧ IsReduced2 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0) ∧
  ∀ i, D.EquivariantBasisChanges D (t i) ∧ t i * t i = 1 ∧ reindexRat (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, reindexRat (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, HasCompatibleGaloisLift D B (t i) l → D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator ((X + B + 2) ^ c) l
theorem CenterConfigurationExplicitStatement.to_combined_input : CenterConfigurationExplicitStatement  → BoundedCenterConfiguration  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CenterConfigurationExplicitStatement.coe : Coe (CenterConfigurationExplicitStatement ) (BoundedCenterConfiguration ) := ⟨CenterConfigurationExplicitStatement.to_combined_input⟩
def DomainTransitionExplicitStatement : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ B α y T, D.EquivariantBasisChanges D α → hasBoundedDenominator B α → hasFamilySizeWithAdvice D (realSquareMatrix α) ∧ D.EquivariantBasisChanges D α⁻¹ ∧ hasBoundedDenominator ((X + B + 2) ^ c) α⁻¹ ∧
  (IsReduced2 D T y → IsReduced2 D ((X + B + T + 2) ^ c) (reindexRat α y)) ∧ (SubFamily D T y → SubFamily D ((X + B + T + 2) ^ c) (reindexRat α y)) ∧
    (B = 1 → hasBoundedDenominator 1 α⁻¹ → (IsReduced2 D T y → IsReduced2 D T (reindexRat α y)) ∧ (SubFamily D T y → SubFamily D T (reindexRat α y)))
theorem DomainTransitionExplicitStatement.to_combined_input : DomainTransitionExplicitStatement  → DomainModelTransitionAndLift  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance DomainTransitionExplicitStatement.coe : Coe (DomainTransitionExplicitStatement ) (DomainModelTransitionAndLift ) := ⟨DomainTransitionExplicitStatement.to_combined_input⟩
end PureShimura2.ModularFunctionBounds
