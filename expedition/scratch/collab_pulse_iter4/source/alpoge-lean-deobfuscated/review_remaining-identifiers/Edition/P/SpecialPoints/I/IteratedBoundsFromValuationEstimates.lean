/- Reading edition
Combines valuation matrix estimates, discrete value bounds and additional arithmetic
hypotheses to obtain successive scheme estimates at enlarged iterates of the original
function.
-/

import P.SpecialPoints.G.GaloisTraceDescentAssembly
import P.PureShimura.C.ConstantScheduleRows
import P.PureShimura.E.ExplicitRelationTransfer
import P.PureShimura.H.HeightOrSubspaceExplicitBounds
import P.PureShimura.E.ExplicitConstantsForHeightBounds
import P.SpecialPoints.B.BoundedLevelThreeParameter
import P.SpecialPoints.R.ResidueFamilyBoundAssembly
import P.SpecialPoints.U.UniformHeightSubmoduleTransfer
import P.SpecialPoints.B.BoundedVanishingIdealRelations
import P.PureShimura.E.EffectiveSpecialPointJetBounds
import P.SpecialPoints.P.PowerBoundsAndBoundedGaloisFields
import P.PureShimura.A.AckermannLevelBounds
import P.PureShimura.E.EffectiveHeightBoundedSubspaces
import P.PureShimura.E.ExplicitDivisibilityDegree
import P.SpecialPoints.P.PolynomialGrowthOfExpansionBounds
import P.PureShimura.E.EffectiveSpecialPointStabilizer
import P.SpecialPoints.B.BoundedCongruenceOrbitTests
import P.SpecialPoints.T.ThetaProductsAndUniformHeightBounds
import P.SpecialPoints.H.HeightIndexBoundImplications
import P.SpecialPoints.G.GaloisScalingAtLevelThree
import P.SpecialPoints.H.HeightWitnessFromFieldAndChartInputs
import P.SpecialPoints.P.PolynomialGrowthAndHomogeneousScaling
import P.SpecialPoints.H.HeightFieldAndIterationEstimates

set_option autoImplicit false
namespace PureShimuraBounds2.H.everyAtom
open PureShimura2 PureShimura2.H
theorem htBound6 (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (hScaledBound : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound) (inducedMap : Siegel2.uniformHeightOrSubspace.IntegerLatticeCramerBounds) (hRecursiveBound : FunctionalTranscendence.recursive_bound_spec)
    (bp : Siegel2.uniformHeightOrSubspace.GoodSliceBasePointExists) (slotDegree : Siegel2.uniformHeightOrSubspace.DiagonalJoinBound) (ind : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists) (weightedColumnBlocks : FinitenessEstimates.GradedFamilyAuxiliaryData) (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) (ub : FunctionalTranscendence.UniformBounds2) (c0 : Siegel2.AnalyticUniformization.ArithmeticComputability) (c1 : FunctionalTranscendence.PointMapInjective)
    (c2 : FunctionalTranscendence.LevelFourPeriodicVectorsFixed) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (h3 : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound) (guardedPhi : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting) (f2 : ThetaMatrixArithmetic.BinaryField) (re : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer) (eq : Siegel2.uniformHeightOrSubspace.BoundedDefiningPolynomialsExist) (op : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall)
    (hs : GeneratedFieldDegreeBound) (sp : HomogeneousHeightComparison) (isFormula_set_eq : AuxiliaryVanishing) (li : TaggedLimitProperty) (monoElt : TranslationBoundsAndSubmoduleCriterion) (fr : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution) (u1 : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) (hLeMul3 : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation) (sh : Siegel2.uniformHeightOrSubspace.QuotientDensityBound)
    (un : Siegel2.uniformHeightOrSubspace.UnionDensityBound) (sc : Siegel2.FrobeniusProjectiveFiltration.ExplicitModelWithGenerator) (horizontalPoints : Siegel2.FrobeniusProjectiveFiltration.ExplicitSmallValuationElement) (st : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion) (coordWeight : Siegel2.uniformHeightOrSubspace.valuationTransfer) (eigenvalue_integral_of_conj : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (pf : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound) (powAct : ExtendAutomorphismMatchingValuation)
    (sk : GaloisConjugationStatement) (a1 : Siegel2.F.domainAutomorphismProperties) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (q : ThetaEquations) (ho : SlotPermutationRigidity) (cn : Siegel2.uniformHeightOrSubspace.CartanConjugacy) (hg : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (ta : KummerInertiaRootGeneration) (pu : DifferenceCoefficientValuationBound)
    (bi : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) (isActiveSlot : CellCommutationForAllSchemes) (co : GaloisTransportOfLieDomains) (t1 : StabilizerFixesCentralizerModLevel) : algebraicRelationHeightBound :=
  FinitenessEstimates.encodedChartWitness.height_bound4 (isActiveSlot overflow_le_bucket_capacity co t1) exists_bounded_level_three_parameter (U.combine_classification_and_both_cases overflow_le_bucket_capacity x_of_ground_relation_and_m (U.classification_of_local_bounds sc horizontalPoints st re coordWeight eigenvalue_integral_of_conj pf powAct sk a1 (E.main_proof2 chartBound_scale ub c0 c1 c2 hRecursiveBound p1 h3 guardedPhi f2 re eq op
    hs sp isFormula_set_eq li monoElt fr u1 hLeMul3 sh un (FinitenessEstimates.encodedChartWitness.geometryFromTransportAndInverse_holds hRecursiveBound bp slotDegree ind weightedColumnBlocks (G.complex_rho_grade_one_blocks ch idealUnit lv overflow_le_bucket_capacity energyBounds minLie hScaledBound inducedMap)))) (EffectiveResidueSeparation.main_statement_of_component_inputs q ho sk cn hg)
    (EffectiveResidueSeparation.residue_separation_of_auxiliary_bounds q ho sk ta pu bi hg)) FinitenessEstimates.encodedChartWitness.mem_one_of_forall_height_one_localization
variable (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : LinearGroup.WronskianNonvanishing) (disjoint_center : LinearGroup.WronskianGaloisEquivariance) (sl : LinearGroup.SL) (pc : LinearGroup.hasSizeBound)
  (hk : LinearGroup.ProjectiveHeightLaws) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (frameworkInput : F.SpecialPointCountabilityAndDensity) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) {F : ℕ → ℕ} {S : Scheme2}
include hc ce cn lv wo wz disjoint_center sl pc hk it ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput height_bound_of_offdiag
theorem norm2 (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (cm : ValuationMatrixBounds.IsSpecialPoint F) (paired_bounds_of_height_and_growth : ThetaChartSetup.TorsionEmbeddingInputs F) (va : ThetaChartSetup.CanonicalThetaValueBounds F S) (wr : ThetaChartSetup.WronskianPowerRepresentation F S) : X.GaloisEquivThetaRatios (hxPolar (hxPolar^[3] F)) S :=
  heightSubmodule.transfer_uniform_witness_bound (heightSubmodule.CoordPolynomial.assemble_height_witness_bound heightSubmodule.WeightedSlTwoNormEstimate.bounded_generated_field_properties (heightSubmodule.CoordPolynomial.assemble_galois_scaling hc ce cn lv wo wz disjoint_center sl) hc ce cn wz pc hk) (J.ground_iterated_scale g 3)
    (heightSubmodule.ThetaProductBounds.generatorInAdjoin lv it cn sl ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput height_bound_of_offdiag g nm cm paired_bounds_of_height_and_growth va wr)
theorem scheme_bound_of_valuation_and_height (a1 : Siegel2.F.domainAutomorphismProperties) (a2 : Siegel2.F.GaloisTransitivity) (bs : ThetaBaseExistence) (hFixedPair : OrbitDensityOnSubvarieties) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness) (ch : N.BoundedFrobeniusPrime) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure) (complexDimension2 : PureShimura2.F.IndependentFormCountBound)
    (m0 : LinearGroup.FrobeniusNorm) (ex : PureShimura2.heightSubmodule.ExistsLocalDifferentialModel) (cos : PureShimura2.heightSubmodule.FiniteCosetRepresentatives) (sym : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4) (bounded_growth : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy) (main_theorem8 : PureShimura2.heightSubmodule.BoundedLocalDataPrimes) (hHeightSpec7 : PureShimura2.heightSubmodule.WitnessOfCongruenceData)
    (sep : PureShimura2.heightSubmodule.TorsionReductionRigidity) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (cm : ValuationMatrixBounds.IsSpecialPoint F) (paired_bounds_of_height_and_growth : ThetaChartSetup.TorsionEmbeddingInputs F) (va : ThetaChartSetup.CanonicalThetaValueBounds F S) (wr : ThetaChartSetup.WronskianPowerRepresentation F S) :
    X.uniformCoordinateSystemBound (hxPolar (hxPolar (hxPolar^[3] F))) S :=
  heightSubmodule.scheme_bound_of_valuation_and_height (heightSubmodule.CoordPolynomial.assemble_height_transfer heightSubmodule.WeightedSlTwoNormEstimate.bounded_generated_field_properties (heightSubmodule.CuspNeighborhoods.bounded_congruence_tests_of_domain_and_valuation_inputs lv bs hFixedPair a1 (heightSubmodule.IndexBound.index_bound_of_paired_inputs K.everyAtom.valuation_equivalence_extension K.everyAtom.equivariant_exponent_bounds)) (PureShimura2.heightSubmodule.SpecialPointStabilizer.effective_stabilizer_contraction a1 heightSubmodule.WeightedSlTwoNormEstimate.bounded_generated_field_properties AuxiliaryAlgebra.growth_main)
    (heightSubmodule.CoordPolynomial.assemble_galois_scaling hc ce cn lv wo wz disjoint_center sl) (heightSubmodule.CoordPolynomial.assemble_joint_consequence ch overflow_le_bucket_capacity complexDimension2 hAnalytic32 cn cos sym bounded_growth (PureShimura2.heightSubmodule.P.effective_special_point_jet_bounds a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk
      ch hAnalytic32 complexDimension2 heightSubmodule.isChartPlace.chart_polynomial_relations ex (heightSubmodule.IndexBound.index_bound_of_single_input K.everyAtom.exists_normalized_annihilator_matrix) PureShimura2.heightSubmodule.ExpansionCoefficientBounds.exists_polynomial_expansion_bound PureShimura2.heightSubmodule.ExpansionCoefficientBounds.index_level_bound_holds heightSubmodule.WeightedSlTwoNormEstimate.bounded_generated_field_properties) heightSubmodule.isChartPlace.rel PureShimura2.heightSubmodule.ExpansionCoefficientBounds.flat_vanishing_explicit PureShimura2.heightSubmodule.encodedChartWitness.effective_height_bounded_subspaces)
    lv cn m0 pc hk cos main_theorem8 hHeightSpec7 bounded_growth sep) (J.ground_iterated_scale g 3) (heightSubmodule.ThetaProductBounds.generatorInAdjoin lv it cn sl ho overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput height_bound_of_offdiag g nm cm paired_bounds_of_height_and_growth va wr)
end PureShimuraBounds2.H.everyAtom
