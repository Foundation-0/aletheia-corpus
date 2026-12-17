/- Reading edition
Combines many imported auxiliary results to prove the graded family statement, then
combines it with further inputs to derive the defining matrix height bound.
-/

import P.PureShimura.I.IteratedFirstStageAssembly
import P.PureShimura.P.PresentationMonotonicityAndAssembly
import P.SpecialPoints.T.ThetaGaloisAndBlockTransfers

set_option autoImplicit false
namespace PureShimuraBounds2.M
open PureShimura2
variable {F : ℕ → ℕ} {S : Scheme2}
theorem graded_family_of_auxiliary_results (c1 : extendLie.PointMorphisms) (c2 : extendLie.hTwoLeC) (finiteness_branch_of_auxiliary_results : extendLie.FieldEmbeddingTransfer) (slotLabels : extendLie.DiagonalAbsoluteValueEstimates) (widthFactor : extendLie.ValuativeCertificate) (hPowerLower2 : extendLie.growthStatement) (hLowerBound6 : extendLie.ConjugateSubvarietyExistence) (hC8Le : extendLie.ConjugateSubvarietyRigidity) (inertia_of_inputs : extendLie.InertiaFiniteness)
    (inj : ModPFrobenius.GoodPointStatement) (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (star : isBoundedMeasurable2.vanishingCriterion) (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (binaryEncode : ModPFrobenius.totalVGram) (progression2 : Lattice3.BoundedWeightEigenbasis) (off : extendLie.renamingAwayTransfer) (heights_statement_holds : extendLie.FormCharacterization) (a1 : extendLie.FirstAuxIndex)
    (a3 : extendLie.EtaleReductionAndChartTransfer) (invariant_integrality_holds : PureShimura2.FrobeniusNorm.invariantIntegralityAtPrimes) (shiftedCoordEval : C.boundedChartFamilyExistence) (g : MonotoneWithAckermannLowerBound F) (hFixed7 : Level3GaloisActionLift S) (all : GoodReductionAndHeckeBounds F S) (full_model_reduction_of_tower : GoodReductionOutsideModelBound F) (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec F S) (galois_level_statement_of_inputs : SpecialPointGaloisTriviality F S)
    (upper_of_model : ModelValuationUpperSpec F) (a2 : LevelThreeTransportIndexBounds F S) (nm : BoundedDomainPlaneNorm F S) (exists_twisted_conjugate2 : BoundedCompatibleGradedLieData F) (scaleChain : BoundedDomainModelCondition F S) (ack_iterate_bound : C.effectiveArithmeticModelExistence F) : BoundedGlobalChartCoverWithReduction (hxPolar F) S :=
  extendLie.gradedAux_of_inputs g c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 hLowerBound6 hC8Le inertia_of_inputs inj shiftedCoordEval (extendLie.ThetaModelValuation.first_stage_iterated_of_inputs g pairModel_property star monoElt binaryEncode progression2 off heights_statement_holds a1 a3 invariant_integrality_holds hFixed7 all full_model_reduction_of_tower coprime_similitude_spec_holds galois_level_statement_of_inputs upper_of_model a2 nm exists_twisted_conjugate2 scaleChain ack_iterate_bound)
theorem defining_matrix_height_bound_assembly (progression2 : Lattice3.BoundedWeightEigenbasis) (g : MonotoneWithAckermannLowerBound F) (hRational2 : ExistsThetaCoordModel F S) (exists_model_with_given_periods : ModelChartReductionBridge F S) (sp : ExistsSplitFrobModelLift F S) (huSpec3 : ModThreeReduction F S) (weightedColumnBlocks : BoundedGlobalChartCoverWithReduction F S) (phi : ExistsFrobFrameOperator F S) :
    X.DefiningMatrixHeightBound (hxPolar F) S := normalizationMatrix.boundedEigenbasis_of_inputs g progression2 hRational2 exists_model_with_given_periods sp huSpec3 weightedColumnBlocks phi
end PureShimuraBounds2.M
