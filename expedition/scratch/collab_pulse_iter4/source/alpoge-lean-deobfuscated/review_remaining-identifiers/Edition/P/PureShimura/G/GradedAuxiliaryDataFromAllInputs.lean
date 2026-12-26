/- Reading edition
Combines the transport, centralizer, theta ratio, invariant ring, Galois action and
reduction hypotheses with good reduction and Hecke bounds to produce graded family
auxiliary data.
-/

import P.SpecialSubvarieties.F.FinitenessBranchExistenceConsequence
import P.PureShimura.R.RootOfUnityRigidityProof
import P.PureShimura.V.ValuationCompatibleAutomorphisms
import P.PureShimura.I.IntegralClosureOfEtaleLocalization
import P.PureShimura.E.EtaleFinitenessFromDerivationCoordinates
import P.PureShimura.A.AnalyticContinuationOfEtalePoints
import P.PureShimura.S.StabilizerGeneratorsAndEtaleJoins
import P.PureShimura.C.CongruenceDifferenceQuotientLemmas
import P.PureShimura.I.IntegerMatrixReductionsModN
import P.PureShimura.A.AdjointKernelProjectorTransfer
import P.PureShimura.D.DerivationStableSubringsAndTransitions
import P.PureShimura.L.LevelSubringsUnderCommensurators
import P.PureShimura.L.LowRankUnderTranslation
import P.PureShimura.V.ValuationPointsAndGaloisConjugation
import P.PureShimura.N.NumberFieldCoordinateRings
import P.PureShimura.F.FiniteSpecializationFamiliesAtGoodPrimes
import P.PureShimura.R.ResidueAgreementSubringOfTwoPoints
import P.PureShimura.D.DescentOfChartMorphismsAlongInjections
import P.PureShimura.P.PAdicSeparationAndAlgebraicApproximation
import P.PureShimura.I.InvariantSubringOverCongruenceClasses
import P.PureShimura.R.ResidueFieldsAndGlobalChartLifting
import P.PureShimura.C.ChartPointsAndPointMorphisms
import P.PureShimura.E.EtaleChartExtensionsModuloP
import P.PureShimura.A.ArithmeticChartsAndFieldEmbeddingTransfer
import P.PureShimura.C.ChartAlgebraAmalgamation
import P.PureShimura.H.HeckeOrbitCosetFinitenessAssembly
import P.PureShimura.S.SupportingConditionsAssembly
import P.PureShimura.V.ValuativeUnitsAndChannelTransport
import P.PureShimura.I.InertiaFinitenessViaLocalCharts
import P.PureShimura.T.ThetaRatioIntegralityAndMainAssembly
import P.PureShimura.T.ThetaCoordinateProjectionConsistency
import P.PureShimura.S.SecondAuxiliaryIndexFromFirst
import P.PureShimura.E.EtaleFinitenessOfLocalizedInclusions
import P.PureShimura.A.AckermannBoundAssembly
import P.PureShimura.D.DerivationsOfMatricesAndFrameTransport
import P.PureShimura.C.ChartAlgebraPointRealization

set_option autoImplicit false
namespace PureShimura2.extendLie

theorem graded_family_of_auxiliary_results (fn : GaloisTransportOfHomomorphisms) (holds_of_chartData : LinearGroup.CorrespondenceCommutesWithCentralizer) (norm2 : H.GaloisEquivThetaRatios) (exceptionRateNNReal : FrobeniusNorm.ModularFormStatement) (vb : matrixSubring2.ExpansionWitness) (ex : SquareMatrix3.ExistsComplexFrobLift) (inj : ModPFrobenius.GoodPointStatement) (full_model_reduction_of_tower : isBoundedMeasurable2.FullModelReductionAbove)
    (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (star : isBoundedMeasurable2.vanishingCriterion) (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (exists_pow_periodic : isBoundedMeasurable2.Level3GaloisActionLift) (binaryEncode : ModPFrobenius.totalVGram) (coprime_similitude_spec_holds : Lattice3.CoprimeSimilitudeZpowersSpec) (hLattice7 : Lattice3.SpecialPointGaloisTriviality) (progression2 : Lattice3.BoundedWeightEigenbasis)
    (invariant_integrality_holds : FrobeniusNorm.invariantIntegralityAtPrimes) (S : Scheme2) (all : normProduct.GoodReductionAndHeckeBounds S) : normalizationMatrix.GradedFamilyAuxiliaryData S := by
  have := R.exists_etale_coord_derivations; have := R.etale_coordinate_ring_properties; have := R.pushout_with_derivations_exists; have := R.torsion_bound_of_projection_inputs; have := R.composeLeft; have := R.push; have := R.exists_pow_eval_lower_bound; have := R.hElim2
  have := R.cast_val_of_dvd; have := R.approxClosure_isSystem; have := R.root_of_unity_rigidity_holds; have := R.finiteness_consequence_of_existence ex; have := isAdmissible.exists_scaled_trace_projection; have := IntegralClosureEtale.etale_localization_integral_closure_holds; have := EtaleIntegralityCriteria.etale_finite_of_bounded_derivations; have := EtaleAnalyticContinuation.imp_of_const
  have := matrixSubring2.P.frame_chart_exists; have := matrixSubring2.P.transport_compatibility_assembly; have := matrixSubring2.P.int; have := hKindsBound; have hFnSpec := sigma_equivariant fn; have := point2
  have : uniformGeneralTypeBound := level2 (evalRight ‹_› ‹_›) ‹_› ‹_›
  have : GramDeterminantAndGenerationBounds := by apply HeightBoundStatement3.reg2; assumption
  have : galoisConjugationCompatibility := by apply HeightBoundStatement3.commute_conj_iff <;> assumption
  have : projectiveValuationBound := by apply ExtendStep.theorem_of_points_transfer <;> assumption
  have : lowRankChartStability := by apply pointAtSix.assemble_translate_framework <;> assumption
  have : chartDataProperties := by apply pointAtSix.valuation_point_comparison_holds <;> assumption
  have : RelativeScaledBasisBound := by apply pointAtSix.eval2 <;> assumption
  have : exists_canonical_frobenius_evaluation := by apply pointAtSix.main_assembly4 <;> assumption
  have : chartAlgebraExistence := by apply PadicChartDescent.residue_agreement_statement_of_inputs <;> assumption
  have : chartMorphismUniqueness := by apply PadicChartDescent.exists_congruence_elt_of_activity <;> assumption
  have : ChartAdmissibilityStatement := by apply PadicChartDescent.hom_isSaturated <;> assumption
  exact weightedColumnBlocks S (ThetaModelValuation.thetaPowerProducts full_model_reduction_of_tower pairModel_property star monoElt exists_pow_periodic binaryEncode coprime_similitude_spec_holds hLattice7 progression2 (agreeOff holds_of_chartData) DegreeProjectionAndEtale.heights_statement_holds DegreeProjectionAndEtale.leading_block_matrix_bound (alpha_vanishes_on_grade_two DegreeProjectionAndEtale.leading_block_matrix_bound hFnSpec norm2 exceptionRateNNReal) DegreeProjectionAndEtale.etale_reduction_and_chart_transfer (matrixSubring2.EtaleSubringBounds.ack_iterate_bound vb matrixSubring2.chart_points_realized_holds) invariant_integrality_holds S all)
    (by apply HeightBoundStatement3.hGlb <;> assumption) (by apply ArithmeticComputability.pre_finiteness_statement_holds <;> assumption) (by apply ArithmeticComputability.finiteness_statement_holds <;> assumption) (by apply ArithmeticComputability.finiteness_branch_of_auxiliary_results <;> assumption)
    (by apply ChartAmalgamation.slotLabels <;> assumption) (by apply PadicChartDescent.widthFactor <;> assumption) (by apply ExtendStep.hPowerLower2 <;> assumption) (by apply ArithmeticComputability.hLowerBound6 <;> assumption)
    (by apply ExtendCore.hC8Le <;> assumption) (by apply ChartAmalgamation.inertia_of_inputs <;> assumption) inj

end PureShimura2.extendLie
