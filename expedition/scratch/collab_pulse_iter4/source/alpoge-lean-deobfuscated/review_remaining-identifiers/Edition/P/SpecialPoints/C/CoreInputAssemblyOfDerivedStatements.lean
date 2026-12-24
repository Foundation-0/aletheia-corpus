/- Reading edition
Packages many analytic, arithmetic and Lie-theoretic inputs into one bundle, then derives
each intermediate statement by feeding earlier results into implication lemmas,
culminating in final height and finiteness properties.
-/

import P.PureShimura.I.ImportedInputsAssembly
import P.PureShimura.V.VanishingOrderModulesNearOrigin
import P.PureShimura.P.PoincareSeriesConvergencePart2
import P.PureShimura.C.CongruenceInvarianceAndUniversalExponent
import P.PureShimura.S.SpanningFormsAndFinalAssembly
import P.PureShimura.N.NormalizedFormsAndDimensionCounting
import P.PureShimura.A.AdaptedProfileSchemeRestatement
import P.PureShimura.T.TaggedRowsPullbackAssembly
import P.PureShimura.A.AutomorphyFactorTransfer
import P.PureShimura.E.EmbeddingTransferOfIntegralStructures
import P.PureShimura.H.HeightTransportExponentBounds
import P.PureShimura.K.KillingFormIntegralityCongruence
import P.PureShimura.A.ApproximateSubspaceRankBound
import P.PureShimura.M.ModularFormWeightedNormAlgebra
import P.PureShimura.R.ReducedBasesAndDisplacementBounds
import P.PureShimura.H.HadamardDivisionWithBoundaryGrowth
import P.PureShimura.P.ProductOfLinearFormsLowerBound
import P.PureShimura.H.HolomorphicDivisionOfBoundedQuotients
import P.PureShimura.C.ComplexStructureAlgebraicBound
import P.PureShimura.B.BoundedSymplecticBasisOfProjector
import P.PureShimura.G.GroundAlgebraRationalFibers
import P.PureShimura.I.IntegerLiftFromReduction
import P.PureShimura.U.UniformBoundFromParameterComposition
import P.PureShimura.C.ComplexStructureAssembly
import P.PureShimura.P.PowerScaledIntegralMatrices
import P.PureShimura.B.BoundedCommonMultipleAssembly
import P.PureShimura.G.GrowthClassesForPeriodForms
import P.PureShimura.A.AssemblyOfThetaAlgebraicityResult
import P.PureShimura.E.EquivariantConjugatorsAndPeriodAssembly
import P.PureShimura.P.PolynomialMatrixSquareRoots
import P.PureShimura.T.ThetaUniformBoundAssembly
import P.PureShimura.T.ThetaConstantsAndNearbyFixedPoints
import P.PureShimura.I.IntegralEndomorphismSpanningBound
import P.PureShimura.M.ModularFormTailDecayProof
import P.PureShimura.P.PoincareSeriesConvergencePart3
import P.PureShimura.S.StandardApproximationAssembly
import P.PureShimura.A.AssemblyOfMainAnalyticStatement
import P.PureShimura.I.InvariantFormDimensionProof
import P.PureShimura.A.AdicLiftGrowthAndSchwarzBounds
import P.PureShimura.B.BoundedCoordinateEmbeddingProof
import P.PureShimura.S.SectionInterpolationProof
import P.PureShimura.O.OffDiagonalHeightAssembly
import P.PureShimura.C.CongruenceLevelTransferAssembly
import P.PureShimura.W.WeightedTensorBoundsForAdicLift
import P.PureShimura.D.DescendedWitnessEmbeddingConstruction
import P.PureShimura.A.AutomorphyTransferAssembly
import P.PureShimura.I.IntegralityLevelPolynomialBound
import P.PureShimura.G.GradedRelationsMainAssembly
import P.PureShimura.P.ProductApproximationDecayProof
import P.PureShimura.L.LinearRelationFromSpanAssembly
import P.PureShimura.R.ReductionTheoryBoundsProof
import P.PureShimura.I.IntegralKernelBasisProof
import P.PureShimura.L.LipschitzNormReductionProof
import P.PureShimura.P.PointNormComparisonProof
import P.PureShimura.P.PeakSectionReductionProof
import P.PureShimura.C.ComplexEntryHeightBoundProof
import P.PureShimura.S.SymplecticBasisChangeProof
import P.PureShimura.K.KernelSumReductionProof
import P.PureShimura.S.SimultaneousGapApproximationProof
import P.PureShimura.P.ProjectionRankConclusion
import P.PureShimura.R.ResidueBasisDegreeReductionProof
import P.PureShimura.S.SymplecticPeriodRealizationProof
import P.PureShimura.S.ScalarDescentAssembly
import P.PureShimura.C.CompositionFromPositivityAndDescent
import P.PureShimura.R.RationalLevelBranchReduction
import P.PureShimura.W.WeightedWeightBasisAssembly
import P.PureShimura.W.WeightedPairSubgroupIndexBound
import P.PureShimura.T.ThetaBaseConsequence
import P.PureShimura.A.AutomorphicGrowthAssembly
import P.PureShimura.F.FinalAssemblyOfInputs
import P.PureShimura.S.SmallPointFixedLocusReduction
import P.PureShimura.G.GappedIntegerGradingCellCover
import P.PureShimura.C.CellEigenstructureEstimates
import P.PureShimura.T.ThreeBallSmallnessEstimate
import P.PureShimura.G.GrowthFunctionAndGlobalAssembly
import P.PureShimura.C.CenterConfigurationAssembly
import P.PureShimura.P.PolynomialMatrixSquareRootProof
import P.PureShimura.E.ExplicitBoundedHeightBasisAssembly
import P.PureShimura.W.WeightedHeightAssemblyChains
import P.PureShimura.T.ThetaRatioFinitenessAndLevelChange
import P.PureShimura.C.CommutingEndoThetaHeightAssembly
import P.PureShimura.I.IsogenyThetaHeightFromLevelChange
import P.PureShimura.C.ComplexStructureBoundFromAdicLift
import P.PureShimura.M.MainAssembly
import P.PureShimura.F.FundamentalCoverCounting
import P.PureShimura.S.SeparatingFormsAndNonvanishing
import P.PureShimura.C.ClosedSubmonoidsContainingExponentials
import P.SpecialPoints.C.CharacterAgreementParameterBounds
import P.SpecialPoints.P.PatchGluingAssembly
import P.SpecialPoints.A.AckermannBoundsForAlgebraicity
import P.PureShimura.S.SublevelMeasureDoublingBounds
import P.SpecialPoints.G.GramVolumeContraction
import P.PureShimura.T.TailValueTransferToSmallPoint
import P.PureShimura.T.ThetaLocalApproximationConstants
import P.SpecialPoints.U.UniformSpreadGainStatement

set_option autoImplicit false
set_option linter.all false
namespace PureShimuraBounds2.CoreInputAssembly
structure CoreSiegelAndProjectionInputs : Prop where
  hSecondAuxIndex : Siegel2.SecondAuxIndex
  hAuxiliaryData : Siegel2.AnalyticRigidity
  hAnalyticData : Siegel2.AlgebraicLocusFromLocalCharts
  hGramDeterminantBounds : Siegel2.GramDeterminantBounds
  hAdaptedPolynomialBasis : Siegel2.AdaptedPolynomialBasis
  ThetaBaseLevelProperty : Siegel2.N.ThetaBaseLevelProperty
  uniformSiegelLevelEstimates : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates
  SiegelReductionBound2 : Siegel2.N.SiegelReductionBound2
  hEntrywiseInput2 : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps
  hEntrywiseInput : PureShimura2.EntrywiseAnalyticAt.finiteCover
  hProjectiveThetaInvariance : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance
  hFiniteGeneration : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover
  hAnalyticFamily : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure
  hAnalyticFactors : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization
  hSideFactorFamily : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily
  hDefiningMatrixInput : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology
  hDefiningMatrixHeight : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound
  hFinitenessInput : PureShimura2.ThetaBaseExistence
  hGlobalSections : PureShimura2.E.GlobalSections2
  hSectionInput : PureShimura2.E.ArithmeticElementsLiftToSiegel
  hBranchF : PureShimura2.F.FiniteTranslatesMeetingReducedSet
  hPolynomialPerturbation : PureShimura2.F.SpecialLieStructure
  hCanonicalHeights : PureShimura2.F.CanonicalHeights2
  hSymplecticDiagonalization : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization
  hAuxiliaryGenerator : PureShimura2.LinearGroup.WronskianNonvanishing
  hFiniteGrowth : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed
  hFiberFactorization : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4
  hBranchH : PureShimura2.H.FiniteSiegelCellCover
  hLieInput : PureShimura2.Lie.PeriodDomainCompatibility
  hAnalyticFrame : PureShimura2.Lie.AnalyticFrameCoordinates
  hLieComparison : PureShimura2.Lie.Comparison2
  hDomainAutomorphisms : PureShimura2.N.domainAutomorphismProperties
  hFrobeniusPrime : PureShimura2.N.BoundedFrobeniusPrime
  hBinaryPolynomial : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility
  hFinitenessBasis : PureShimura2.AdaptedPolynomialBasis
  hUniformGenusBound : PureShimura2.UniformGenusBound
  hLocalProductInput : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts
  hBoundedRepresentatives : PureShimura2.HasLocalProductExpansion.boundedRepresentatives
  hLocalHeightBound : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty
  hLocalProductInput2 : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound
  hProfileInput : PureShimura2.Z.BoundedQuotientIntegralOver
  hAdaptedProfileScheme : PureShimura2.Z.AdaptedProfileScheme
theorem main_theorem (hSecondAuxIndex : Siegel2.SecondAuxIndex) (hAuxiliaryData : Siegel2.AnalyticRigidity) (hAnalyticData : Siegel2.AlgebraicLocusFromLocalCharts) (hGramDeterminantBounds : Siegel2.GramDeterminantBounds) (hAdaptedPolynomialBasis : Siegel2.AdaptedPolynomialBasis) (ThetaBaseLevelProperty : Siegel2.N.ThetaBaseLevelProperty) (uniformSiegelLevelEstimates : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates) (SiegelReductionBound2 : Siegel2.N.SiegelReductionBound2) (hEntrywiseInput2 : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps) (hEntrywiseInput : PureShimura2.EntrywiseAnalyticAt.finiteCover) (hProjectiveThetaInvariance : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hFiniteGeneration : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hAnalyticFamily : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure) (hAnalyticFactors : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization) (hSideFactorFamily : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily) (hDefiningMatrixInput : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology) (hDefiningMatrixHeight : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound) (hFinitenessInput : PureShimura2.ThetaBaseExistence) (hGlobalSections : PureShimura2.E.GlobalSections2) (hSectionInput : PureShimura2.E.ArithmeticElementsLiftToSiegel) (hBranchF : PureShimura2.F.FiniteTranslatesMeetingReducedSet) (hPolynomialPerturbation : PureShimura2.F.SpecialLieStructure) (hCanonicalHeights : PureShimura2.F.CanonicalHeights2) (hSymplecticDiagonalization : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization) (hAuxiliaryGenerator : PureShimura2.LinearGroup.WronskianNonvanishing) (hFiniteGrowth : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed) (hFiberFactorization : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4) (hBranchH : PureShimura2.H.FiniteSiegelCellCover) (hLieInput : PureShimura2.Lie.PeriodDomainCompatibility) (hAnalyticFrame : PureShimura2.Lie.AnalyticFrameCoordinates) (hLieComparison : PureShimura2.Lie.Comparison2) (hDomainAutomorphisms : PureShimura2.N.domainAutomorphismProperties) (hFrobeniusPrime : PureShimura2.N.BoundedFrobeniusPrime) (hBinaryPolynomial : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility) (hFinitenessBasis : PureShimura2.AdaptedPolynomialBasis) (hUniformGenusBound : PureShimura2.UniformGenusBound) (hLocalProductInput : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts) (hBoundedRepresentatives : PureShimura2.HasLocalProductExpansion.boundedRepresentatives) (hLocalHeightBound : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty) (hLocalProductInput2 : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound) (hProfileInput : PureShimura2.Z.BoundedQuotientIntegralOver) (hAdaptedProfileScheme : PureShimura2.Z.AdaptedProfileScheme) : CoreSiegelAndProjectionInputs :=
  ⟨hSecondAuxIndex, hAuxiliaryData, hAnalyticData, hGramDeterminantBounds, hAdaptedPolynomialBasis, ThetaBaseLevelProperty, uniformSiegelLevelEstimates, SiegelReductionBound2, hEntrywiseInput2, hEntrywiseInput, hProjectiveThetaInvariance, hFiniteGeneration, hAnalyticFamily, hAnalyticFactors, hSideFactorFamily, hDefiningMatrixInput, hDefiningMatrixHeight, hFinitenessInput, hGlobalSections, hSectionInput, hBranchF, hPolynomialPerturbation, hCanonicalHeights, hSymplecticDiagonalization, hAuxiliaryGenerator, hFiniteGrowth, hFiberFactorization, hBranchH, hLieInput, hAnalyticFrame, hLieComparison, hDomainAutomorphisms, hFrobeniusPrime, hBinaryPolynomial, hFinitenessBasis, hUniformGenusBound, hLocalProductInput, hBoundedRepresentatives, hLocalHeightBound, hLocalProductInput2, hProfileInput, hAdaptedProfileScheme⟩
variable [PureShimuraBounds2.WeightedTensor.Sc] (o : CoreSiegelAndProjectionInputs)
include o
theorem quadratic_field_extension_bound : PureShimura2.SubdataAndModularForms.QuadraticFieldExtensionBound :=
  PureShimura2.SubdataAndModularForms.A.fourPermutations
theorem bounded_theta_setup_exists2 : PureShimura2.ModularFunctionBounds.BoundedThetaSetupExists :=
  (PureShimura2.WellFormed.inner_frame_apply_eq_matrix_sum (quadratic_field_extension_bound o)).1
theorem kernel_symmetry_properties : PureShimura2.SubdataAndModularForms.ModelDimensionFormula :=
  PureShimura2.SubdataAndModularForms.A.model_dimension_formula (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput)
theorem distance_comparison_bounds : PureShimura2.SubdataAndModularForms.NumericalDomainBounds :=
  PureShimura2.GrowthHypothesis.theta_linear_bound_holds (kernel_symmetry_properties o)
theorem integer_kernel_basis_bound : PureShimura2.SubdataAndModularForms.IntegralKernelBasisBounds :=
  PureShimura2.SubdataAndModularForms.integral_kernel_basis_bounds_holds
theorem cover_bound_implication : PureShimura2.SubdataAndModularForms.CellAssignmentReduction :=
  PureShimura2.SubdataAndModularForms.U.cell_assignment_reduction_holds (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (o.hGramDeterminantBounds)
theorem linear_form_separation : PureShimura2.SubdataAndModularForms.SimultaneousGapApproximation :=
  PureShimura2.SubdataAndModularForms.simultaneous_gap_approximation_holds
theorem height_cover_bound : PureShimura2.SubdataAndModularForms.CellAssignmentCover :=
  cover_bound_implication o (distance_comparison_bounds o) (linear_form_separation o)
theorem lie_weight_log_bounds : PureShimura2.SubdataAndModularForms.CellEigenstructureBounds :=
  PureShimura2.SubdataAndModularForms.U.cell_eigenstructure_bounds_hold
theorem lie_weight_log_bounds_uniform : PureShimura2.SubdataAndModularForms.cellEigenspaceBounds :=
  PureShimura2.SubdataAndModularForms.U.cell_eigenspace_bounds
theorem model_height_bound_linear_descent : PureShimura2.SubdataAndModularForms.BoundTransferStatement :=
  PureShimura2.SubdataAndModularForms.H.subgroup_bound_of_coset_cover (lie_weight_log_bounds_uniform o)
theorem bounded_frac_span_generators : PureShimura2.SubdataAndModularForms.ProductLowerBound :=
  PureShimura2.SubdataAndModularForms.bounded_frac_span_generators2
theorem bounded_weight_generators : PureShimura2.SubdataAndModularForms.BoundedWeightDominatingSections :=
  PureShimura2.EntrywiseAnalyticAt.G.I.main_of_analytic_inputs (o.hFinitenessInput) (o.hPolynomialPerturbation) (o.hDefiningMatrixInput) (bounded_theta_setup_exists2 o) (distance_comparison_bounds o) (integer_kernel_basis_bound o) (height_cover_bound o) (lie_weight_log_bounds o) (model_height_bound_linear_descent o) (bounded_frac_span_generators o)
theorem integral_matrix_generators : PureShimura2.ModularFunctionBounds.LinearProjectiveEmbedding :=
  PureShimura2.ModularFunctionBounds.GradedRelations.mul_le_E_one (o.hFinitenessInput) (o.hBoundedRepresentatives) (o.hLocalHeightBound) (o.hLocalProductInput) (o.hProfileInput) (o.hPolynomialPerturbation) (o.hLocalProductInput2)
theorem adapted_profile_scheme2 : PureShimura2.SubdataAndModularForms.J.AdaptedProfileScheme :=
  PureShimura2.SubdataAndModularForms.J.rankStructure (o.hAdaptedProfileScheme)
theorem analytic_division_property : PureShimura2.SubdataAndModularForms.hadamardDivisionGrowth :=
  PureShimura2.SubdataAndModularForms.hadamard_division_growth
theorem common_zero_implication : PureShimura2.SubdataAndModularForms.vanishingFunctionFromDivision :=
  PureShimura2.SubdataAndModularForms.ChartAmalgamation.vanishing_order_statement_holds
theorem analytic_common_zero_function : PureShimura2.SubdataAndModularForms.growthFunctionVanishingOnZeros :=
  common_zero_implication o (analytic_division_property o)
theorem poincare_series_bound : PureShimura2.SubdataAndModularForms.PoincareSeriesProperties :=
  PureShimura2.SubdataAndModularForms.BoundedReductionData.poincare_series_of_theta_invariance (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput)
theorem orbit_separation_by_forms : PureShimura2.SubdataAndModularForms.SectionInterpolationVanishing :=
  PureShimura2.SubdataAndModularForms.J.section_interpolation_holds (o.hFrobeniusPrime) (o.hDomainAutomorphisms) (o.hLieComparison) (o.hLieInput) (o.hAnalyticFrame) (o.hCanonicalHeights) (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hDefiningMatrixHeight) (o.hSideFactorFamily) (o.hFiniteGeneration) (adapted_profile_scheme2 o) (o.hAuxiliaryGenerator) (analytic_division_property o) (o.hFinitenessInput) (analytic_common_zero_function o) (poincare_series_bound o)
theorem quotient_modular_form : PureShimura2.SubdataAndModularForms.holomorphicQuotientIsModular :=
  PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity.modular_form_division_statement (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hBranchH)
theorem paired_flag_transfer2 : PureShimura2.SubdataAndModularForms.HasPairedFlagTransfer :=
  PureShimura2.SubdataAndModularForms.A.translateWitt (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput)
theorem symmetric_period_matrix_bounds : PureShimura2.SubdataAndModularForms.HeightFiniteness :=
  PureShimura2.SubdataAndModularForms.reduction_minima_of_basis (o.hAdaptedPolynomialBasis) (o.hGramDeterminantBounds)
theorem gram_det_cauchy_schwarz : PureShimura2.SubdataAndModularForms.AdmissibilityAlongDisc :=
  PureShimura2.SubdataAndModularForms.admissibility_along_disc2
theorem local_chart_height_comparison : PureShimuraBounds2.W.LocalChart.UniformSpreadGainStatement :=
  PureShimuraBounds2.W.LocalChart.uniformSpreadGain_holds (PureShimuraBounds2.TorusRealizesGoodSet.Approx4.auxNode (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (symmetric_period_matrix_bounds o) (PureShimuraBounds2.TorusRealizesGoodSet.GramContraction.center2 (gram_det_cauchy_schwarz o) PureShimuraBounds2.TorusRealizesGoodSet.gram_volume_gain)) (PureShimuraBounds2.TorusRealizesGoodSet.Reduction27.hNormHeight2 (kernel_symmetry_properties o)) (o.SiegelReductionBound2) (o.hGramDeterminantBounds)
theorem main_bound_implication_chain : PureShimura2.SubdataAndModularForms.DimensionBoundReduction :=
  PureShimura2.SubdataAndModularForms.J.core_estimate_of_auxiliary_results (local_chart_height_comparison o) (o.hFrobeniusPrime) (o.hCanonicalHeights) (o.hPolynomialPerturbation) (o.hProjectiveThetaInvariance) (o.hSideFactorFamily) (o.hEntrywiseInput2) (o.hFiniteGeneration) (o.hAuxiliaryData)
theorem local_chart_existence : PureShimura2.SubdataAndModularForms.LocalChartExistence :=
  PureShimura2.GrowthHypothesis.theta_uniform_bound_holds (kernel_symmetry_properties o)
theorem galois_twist_scalar : PureShimura2.SubdataAndModularForms.EmbeddingConjugacy :=
  PureShimura2.SubdataAndModularForms.A.block_reduction
theorem nearby_point_implication : PureShimura2.SubdataAndModularForms.SmallPointLocusReduction :=
  PureShimura2.SubdataAndModularForms.U.small_point_locus_reduction_holds
theorem stabilizer_fixes_height : PureShimura2.SubdataAndModularForms.CellStabilizerFixesShift :=
  PureShimura2.SubdataAndModularForms.U.cell_stabilizer_fixes_shift_holds
theorem nearby_bounded_point : PureShimura2.SubdataAndModularForms.SmallPointNearFixedLocus :=
  nearby_point_implication o (distance_comparison_bounds o) (height_cover_bound o) (stabilizer_fixes_height o)
theorem decay_bound_implication : PureShimura2.SubdataAndModularForms.TailDecayReduction :=
  PureShimura2.SubdataAndModularForms.H.tail_decay_reduction_holds
theorem periodic_function_decay : PureShimura2.SubdataAndModularForms.periodicDecayBound :=
  PureShimura2.SubdataAndModularForms.periodic_decay_bound
theorem lie_direction_flow_estimate : PureShimura2.SubdataAndModularForms.EffectiveTailFlow :=
  PureShimura2.SubdataAndModularForms.H.effective_tail_flow_holds
theorem modular_form_decay : PureShimura2.SubdataAndModularForms.ModularFormTailDecay :=
  decay_bound_implication o (paired_flag_transfer2 o) (height_cover_bound o) (stabilizer_fixes_height o) (lie_weight_log_bounds o) (periodic_function_decay o) (lie_direction_flow_estimate o)
theorem height_bound_implication : PureShimura2.SubdataAndModularForms.genericPairAssembly :=
  PureShimura2.SubdataAndModularForms.E.auxNode
theorem numerical_bound : PureShimura2.SubdataAndModularForms.NumericalBounds :=
  PureShimura2.GrowthHypothesis.discriminant_estimates_le_bound (kernel_symmetry_properties o)
theorem uniform_local_chart_existence : PureShimura2.SubdataAndModularForms.RankStatement :=
  PureShimura2.GrowthHypothesis.localCharts_of_scaled_bounds (kernel_symmetry_properties o)
theorem contraction_implication : PureShimura2.SubdataAndModularForms.contractionFromAdmissibility :=
  PureShimura2.SubdataAndModularForms.E.center2
theorem contraction_fixed_point : PureShimura2.SubdataAndModularForms.isotropicDecay :=
  contraction_implication o (quadratic_field_extension_bound o) (gram_det_cauchy_schwarz o)
theorem integral_endomorphism_field : PureShimura2.SubdataAndModularForms.boundedUnitGenerators :=
  PureShimura2.BinaryField.exists_level_separating_family
theorem height_bound_output : PureShimura2.W.IsGenericPair :=
  height_bound_implication o (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (numerical_bound o) (uniform_local_chart_existence o) (symmetric_period_matrix_bounds o) (contraction_fixed_point o) (integral_endomorphism_field o)
theorem point_count_implication : PureShimura2.SubdataAndModularForms.PeakSectionReduction :=
  PureShimura2.SubdataAndModularForms.peak_section_reduction_holds (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput)
theorem rank_bound_implication : PureShimura2.SubdataAndModularForms.KernelSumReduction :=
  PureShimura2.SubdataAndModularForms.kernel_sum_reduction_holds
theorem lattice_packing_bound : PureShimura2.SubdataAndModularForms.latticePointPackingBound :=
  PureShimura2.SubdataAndModularForms.lattice_packing_bound2
theorem rank_bound2 : PureShimura2.SubdataAndModularForms.SeparatedKernelSumBound :=
  rank_bound_implication o (kernel_symmetry_properties o) (distance_comparison_bounds o) (lattice_packing_bound o)
theorem lattice_point_count : PureShimura2.SubdataAndModularForms.ReductionTheoryBounds :=
  PureShimura2.SubdataAndModularForms.reduction_theory_bounds_holds
theorem derived_point_count : PureShimura2.SubdataAndModularForms.PeakSectionApprox :=
  point_count_implication o (kernel_symmetry_properties o) (distance_comparison_bounds o) (rank_bound2 o) (lattice_point_count o)
theorem count_bound_implication : PureShimura2.SubdataAndModularForms.FixedPointCountingReduction :=
  PureShimura2.SubdataAndModularForms.U.fixed_point_counting_reduction_holds
theorem count_bound : PureShimura2.SubdataAndModularForms.BoundedFixedPointRepresentatives :=
  count_bound_implication o (distance_comparison_bounds o) (lattice_point_count o)
theorem main_height_bound2 : PureShimura2.SubdataAndModularForms.ModularFormDimSqBound :=
  main_bound_implication_chain o (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (distance_comparison_bounds o) (local_chart_existence o) (galois_twist_scalar o) (nearby_bounded_point o) (modular_form_decay o) (height_bound_output o) (derived_point_count o) (count_bound o)
theorem modular_form_generators : PureShimura2.SubdataAndModularForms.InvariantFormDimensionBound :=
  PureShimura2.SubdataAndModularForms.J.invariant_dimension_bound_holds (o.hCanonicalHeights) (o.hPolynomialPerturbation) (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hFiberFactorization) (o.hFinitenessInput) (bounded_weight_generators o) (integral_matrix_generators o) (orbit_separation_by_forms o) (main_height_bound2 o) (o.hGlobalSections)
theorem stabilizer_index_bound : PureShimura2.SubdataAndModularForms.QuotientGrowthBound :=
  PureShimura2.SubdataAndModularForms.H.boundedCoannihilator (o.hDefiningMatrixInput) (o.hDefiningMatrixHeight) (o.hFiniteGeneration) (numerical_bound o)
theorem orbit_finiteness : PureShimura2.SubdataAndModularForms.BoundedCoordinateEmbedding :=
  PureShimura2.SubdataAndModularForms.J.bounded_coordinate_embedding_holds (o.hFrobeniusPrime) (o.hLieComparison) (o.hLieInput) (o.hCanonicalHeights) (o.hPolynomialPerturbation) (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hFinitenessInput) (bounded_weight_generators o) (integral_matrix_generators o) (orbit_separation_by_forms o) (quotient_modular_form o) (modular_form_generators o) (stabilizer_index_bound o)
theorem chart_output_implication : PureShimura2.SubdataAndModularForms.LipschitzNormReduction :=
  PureShimura2.SubdataAndModularForms.lipschitz_norm_reduction_holds
theorem chart_output : PureShimura2.W.explicitLipschitzWeightedNorm :=
  chart_output_implication o (kernel_symmetry_properties o) (distance_comparison_bounds o) (local_chart_existence o)
theorem binary_field_result : PureShimura2.SubdataAndModularForms.BoundedGeneratorAlgebraField :=
  PureShimura2.BinaryField.endomorphism_field_integral_span_bound
theorem multiplicity_estimate : PureShimura2.SubdataAndModularForms.BoundedRationalFrameApprox :=
  PureShimura2.SubdataAndModularForms.M.main_theorem_of_components5 (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (distance_comparison_bounds o) (lattice_point_count o) (bounded_theta_setup_exists2 o) (paired_flag_transfer2 o) (galois_twist_scalar o) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (o.hGramDeterminantBounds) (PureShimura2.SubdataAndModularForms.M.derivation_kernel_of_local_constancy (quadratic_field_extension_bound o) (o.hFiniteGrowth)) (o.hSectionInput) (PureShimura2.SubdataAndModularForms.U.fundamental_cover_count_of_cell_cover (height_cover_bound o)) (binary_field_result o)
theorem fixed_set_implication : PureShimura2.SubdataAndModularForms.SmallFixedPointReduction :=
  PureShimura2.SubdataAndModularForms.U.small_fixed_point_reduction_holds
theorem linear_core_fact : PureShimura2.SubdataAndModularForms.UniqueFixedPointNearby :=
  PureShimura2.GrowthHypothesis.nearby_fixed_point_constant
theorem fixed_set_bound : PureShimura2.SubdataAndModularForms.SmallFixedPointApprox :=
  fixed_set_implication o (distance_comparison_bounds o) (lattice_point_count o) (integer_kernel_basis_bound o) (linear_core_fact o)
theorem reduction_result : PureShimura2.ModularFunctionBounds.CenterConfigurationExplicitStatement :=
  PureShimura2.ModularFunctionBounds.GaloisTransferData.center_configuration_holds (distance_comparison_bounds o) (binary_field_result o)
theorem vanishing_estimate : PureShimura2.SubdataAndModularForms.GaloisPointVanishingCriterion :=
  PureShimura2.ModularFunctionBounds.V.combined_bound_explicit_holds (o.hProjectiveThetaInvariance) (o.hPolynomialPerturbation) (kernel_symmetry_properties o) (distance_comparison_bounds o) (nearby_bounded_point o) (count_bound o) (modular_form_decay o) (chart_output o) (derived_point_count o) (quadratic_field_extension_bound o) (multiplicity_estimate o) (fixed_set_bound o) (reduction_result o)
theorem vanishing_core : PureShimura2.ModularFunctionBounds.V.nonvanishingNeighborhoodExplicit :=
  PureShimura2.ModularFunctionBounds.V.nonvanishing_neighborhood_explicit_holds (o.hProjectiveThetaInvariance) (o.hPolynomialPerturbation) (kernel_symmetry_properties o) (distance_comparison_bounds o) (nearby_bounded_point o) (count_bound o) (modular_form_decay o) (chart_output o) (derived_point_count o)
theorem vanishing_combined : PureShimura2.SubdataAndModularForms.SmallPointVanishingCriterion :=
  PureShimura2.ModularFunctionBounds.V.bounded_models_of_nonvanishing (vanishing_core o) (fixed_set_bound o)
theorem integral_generators_bound : PureShimura2.ModularFunctionBounds.ProjectiveEmbeddingFromForms :=
  PureShimura2.ModularFunctionBounds.GradedRelations.projectiveEmbeddingFromForms_holds (o.hFinitenessInput) (o.hBoundedRepresentatives) (o.hLocalHeightBound) (o.hLocalProductInput) (o.hProfileInput) (o.hPolynomialPerturbation)
theorem standard_estimate_first : PureShimura2.ModularFunctionBounds.LevelCongruenceCompatibility :=
  PureShimura2.ModularFunctionBounds.IntegralityLevel2.congruence_level_transfer
theorem log_disc_first_bound : PureShimura2.ModularFunctionBounds.PullbackFormTransfer :=
  PureShimura2.ModularFunctionBounds.logDisc.automorphy_transfer_holds (o.hProjectiveThetaInvariance) (kernel_symmetry_properties o) (bounded_theta_setup_exists2 o) (o.hFinitenessBasis) (o.hBranchF) (o.hAnalyticFamily) (o.hEntrywiseInput) (o.hAnalyticFactors) (o.hSideFactorFamily) (integral_generators_bound o) (standard_estimate_first o)
theorem binary_field_height : PureShimura2.SubdataAndModularForms.UniformDescentOfSections :=
  PureShimura2.BinaryField.adic_lift_of_core_statements (lattice_point_count o) (integer_kernel_basis_bound o) (log_disc_first_bound o)
theorem vanishing_second_estimate : PureShimura2.ModularFunctionBounds.nonvanishingAtTranslateExplicit :=
  PureShimura2.ModularFunctionBounds.V.nonvanishing_at_translate_explicit_holds (o.hProjectiveThetaInvariance) (o.hPolynomialPerturbation) (kernel_symmetry_properties o) (distance_comparison_bounds o) (nearby_bounded_point o) (count_bound o) (modular_form_decay o) (chart_output o) (derived_point_count o) (quadratic_field_extension_bound o) (multiplicity_estimate o)
theorem standard_estimate_second : PureShimura2.ModularFunctionBounds.LevelCongruenceExplicitStatement :=
  PureShimura2.ModularFunctionBounds.IntegralityLevel2.integrality_level_bound_holds
theorem log_disc_second_bound : PureShimura2.ModularFunctionBounds.cutOutWeightBoundExplicit :=
  PureShimura2.ModularFunctionBounds.logDisc.congruence_transfer_consequence (o.hProjectiveThetaInvariance) (kernel_symmetry_properties o) (bounded_theta_setup_exists2 o) (o.hFinitenessBasis) (o.hBranchF) (o.hAnalyticFamily) (o.hEntrywiseInput) (o.hAnalyticFactors) (o.hSideFactorFamily) (integral_generators_bound o) (standard_estimate_second o)
theorem theta_weight_property : PureShimura2.SubdataAndModularForms.nearIntegerCongruenceMembership :=
  PureShimura2.SubdataAndModularForms.T.theta_base_consequence (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty)
theorem real_part_bound : PureShimura2.SubdataAndModularForms.periodMapEquivariance :=
  PureShimura2.SubdataAndModularForms.R.weighted_pair_subgroup_index_bound (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (lattice_point_count o) (nearby_bounded_point o)
theorem uniform_weight_bound : PureShimura2.SubdataAndModularForms.automorphicFormGrowthBound :=
  PureShimura2.SubdataAndModularForms.U.automorphic_growth_bound_of_inputs (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (PureShimuraBounds2.WeightedTensor.IsRelated2.grading_rep o.uniformSiegelLevelEstimates) (o.hFinitenessBasis) (o.hUniformGenusBound) (real_part_bound o)
theorem model_chart_reduction_bridge : PureShimura2.ModelValuationsAndHeights.ModelChartReductionBridge :=
  PureShimura2.ModelValuationsAndHeights.ModelChartBridge.model_chart_reduction_bridge_holds (o.hLieComparison) (o.hLieInput) (o.hDefiningMatrixInput)
theorem uniform_weight_auxiliary : PureShimura2.SubdataAndModularForms.U.thetaQuotientRationalityStatement :=
  PureShimura2.SubdataAndModularForms.U.final_assembly_of_inputs2 (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (PureShimuraBounds2.WeightedTensor.IsRelated2.grading_rep o.uniformSiegelLevelEstimates) (o.hAnalyticData) (o.hPolynomialPerturbation) (model_chart_reduction_bridge o) (theta_weight_property o) (real_part_bound o) (uniform_weight_bound o) (integral_generators_bound o) (modular_form_generators o) (bounded_weight_generators o) (stabilizer_index_bound o)
theorem generator_degree_bound : PureShimura2.ModularFunctionBounds.GradedRelations.GaloisLiftOrbitCount :=
  PureShimura2.ModularFunctionBounds.GradedRelations.galois_lift_orbit_count_holds (quadratic_field_extension_bound o) (bounded_theta_setup_exists2 o) (count_bound o) (nearby_bounded_point o) (reduction_result o)
theorem basic_generator_fact : PureShimura2.ModularFunctionBounds.TwoConstantDiskEstimate :=
  PureShimura2.ModularFunctionBounds.degree_blockSum_ge
theorem reduction_auxiliary : PureShimura2.ModularFunctionBounds.DomainTransitionExplicitStatement :=
  PureShimura2.ModularFunctionBounds.GaloisTransferData.inverse_height_statement_holds
theorem height_reduction_result2 : PureShimura2.ModularFunctionBounds.pointNormComparisonExplicit :=
  PureShimura2.ModularFunctionBounds.point_norm_comparison_explicit_holds (local_chart_height_comparison o) (paired_flag_transfer2 o) (kernel_symmetry_properties o) (galois_twist_scalar o) (height_bound_output o) (reduction_result o) (reduction_auxiliary o)
theorem vanishing_third_estimate : PureShimura2.ModularFunctionBounds.MultiplierExistenceExplicitStatement :=
  PureShimura2.ModularFunctionBounds.V.translate_bound_assembly (o.hProjectiveThetaInvariance) (kernel_symmetry_properties o) (distance_comparison_bounds o) (local_chart_existence o) (basic_generator_fact o) (nearby_bounded_point o) (count_bound o) (modular_form_decay o) (chart_output o) (derived_point_count o) (height_reduction_result2 o) (reduction_result o)
theorem standard_combination_implication : PureShimura2.ModularFunctionBounds.productApproxReduction :=
  PureShimura2.ModularFunctionBounds.product_approx_reduction_holds
theorem projection_input_first : PureShimura2.SubdataAndModularForms.LocalIntegrality2 :=
  PureShimura2.SubdataAndModularForms.separately_near_holo_approx
theorem projection_input_second : PureShimura2.SubdataAndModularForms.liftStatement :=
  PureShimura2.SubdataAndModularForms.invariant_measure_exists_of_closed
theorem projection_combination_implication : PureShimura2.SubdataAndModularForms.kernelIntegralAssembly :=
  PureShimura2.SubdataAndModularForms.kernel_integral_assembly_holds
theorem projection_combination : PureShimura2.SubdataAndModularForms.TwistedTorsionFiberOfHeightBounds :=
  projection_combination_implication o (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (numerical_bound o) (lattice_packing_bound o)
theorem projective_image_bound : PureShimura2.SubdataAndModularForms.FiberDegreeConstancy :=
  PureShimura2.HolomorphicDomainCharts.proj (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (numerical_bound o) (uniform_local_chart_existence o) (projection_input_second o) (projection_combination o)
theorem projective_height_output : PureShimura2.W.UniformApproximationBound2 :=
  PureShimura2.HolomorphicDomainCharts.uniform_approximation_bound (o.hProjectiveThetaInvariance) (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (numerical_bound o) (uniform_local_chart_existence o) (projection_input_first o) (projective_image_bound o)
theorem local_submodule_approximation : PureShimuraBounds2.TorusRealizesGoodSet.ZeroEstimates :=
  PureShimuraBounds2.TorusRealizesGoodSet.exponent_arith_bound (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (projection_input_second o) PureShimuraBounds2.TorusRealizesGoodSet.auxiliary_bound_of_function_estimate PureShimuraBounds2.TorusRealizesGoodSet.vanishing_of_lattice_translates (PureShimura2.SubdataAndModularForms.Reduction27.nsmul_eq_zero_of_mem_kernel (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (lattice_packing_bound o))
theorem standard_generator_bound : PureShimura2.ModularFunctionBounds.approxByModularFormExplicit :=
  PureShimura2.ModularFunctionBounds.Std.approx_by_modular_form_explicit_holds (o.hProjectiveThetaInvariance) (paired_flag_transfer2 o) (kernel_symmetry_properties o) (quadratic_field_extension_bound o) (distance_comparison_bounds o) (galois_twist_scalar o) (bounded_theta_setup_exists2 o) (multiplicity_estimate o) (fixed_set_bound o) (projective_height_output o) (reduction_result o) (local_submodule_approximation o)
theorem standard_combination : PureShimura2.ModularFunctionBounds.productApproxExpDecayExplicit :=
  standard_combination_implication o (standard_generator_bound o) (modular_form_decay o)
theorem finiteness_input_fact : PureShimura2.ModularFunctionBounds.ZilberPink3 :=
  PureShimura2.ModularFunctionBounds.rank_le_of_approximating
theorem finiteness_assembly : PureShimura2.ModularFunctionBounds.linearRelationOfSpanExplicit :=
  PureShimura2.ModularFunctionBounds.linear_relation_of_span_explicit_holds (o.hProjectiveThetaInvariance) (modular_form_generators o) (standard_combination o) (vanishing_third_estimate o) (finiteness_input_fact o)
theorem auxiliary_bound_fact : PureShimura2.ModularFunctionBounds.HolomorphicDivision2 :=
  PureShimura2.ModularFunctionBounds.entireDivision_holds
theorem generator_degree_assembly : PureShimura2.ModularFunctionBounds.vanishingCutoffAgreementExplicit :=
  PureShimura2.ModularFunctionBounds.GradedRelations.graded_relations_assembly (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hPolynomialPerturbation) (generator_degree_bound o) (bounded_weight_generators o) (integral_matrix_generators o) (modular_form_generators o) (vanishing_estimate o) (vanishing_third_estimate o) (finiteness_assembly o) (auxiliary_bound_fact o)
theorem growth_bound_estimate : PureShimura2.ModularFunctionBounds.subdatumConstructionExplicit :=
  PureShimura2.ModularFunctionBounds.SameWeightHeightLe.descended_embedding_statement_holds (o.hPolynomialPerturbation) (o.hSymplecticDiagonalization) (lattice_point_count o) (integer_kernel_basis_bound o) (count_bound o) (nearby_bounded_point o)
theorem log_disc_third_bound : PureShimura2.ModularFunctionBounds.automorphyFactorPullbackExplicit :=
  PureShimura2.ModularFunctionBounds.logDisc.automorphy_transfer_holds2 (o.hProjectiveThetaInvariance) (kernel_symmetry_properties o) (bounded_theta_setup_exists2 o)
theorem log_disc_count_bound : PureShimura2.ModularFunctionBounds.approximableRestrictionExplicit :=
  PureShimura2.ModularFunctionBounds.logDisc.offdiag_height_statement_holds (lattice_point_count o) (integer_kernel_basis_bound o) (nearby_bounded_point o)
theorem core_numeric_fact : PureShimura2.SubdataAndModularForms.boundedSymplecticBasisChange :=
  PureShimura2.SubdataAndModularForms.symplectic_basis_change_holds
theorem lie_theoretic_input : PureShimura2.ModularFunctionBounds.GlobalPositivityFromOnePoint :=
  PureShimura2.LT.A.Poly2.scaled_adjoint_product_nonneg (o.hBinaryPolynomial)
theorem binary_reduction_bound : PureShimura2.ModularFunctionBounds.localNetworkTransferExplicit :=
  PureShimura2.ModularFunctionBounds.ScalarDescent.scalar_descent_of_family_and_center (binary_field_result o) (reduction_result o)
theorem submodule_system_implication : PureShimura2.ModularFunctionBounds.boundedResidueBasisDegreeReduction :=
  PureShimura2.ModularFunctionBounds.SubmoduleModel.bounded_residue_basis_reduction_holds
theorem submodule_system_bound : PureShimura2.ModularFunctionBounds.boundedResidueBasisDegreeExplicit :=
  submodule_system_implication o (quadratic_field_extension_bound o) (distance_comparison_bounds o) (lattice_point_count o) (integer_kernel_basis_bound o) (nearby_bounded_point o) (bounded_theta_setup_exists2 o)
theorem lie_derived_bound : PureShimura2.ModularFunctionBounds.rankDropBoundExplicit :=
  PureShimura2.ModularFunctionBounds.ProjectionRank.rank_statement_of_positivity (lie_theoretic_input o)
theorem submodule_auxiliary_fact : PureShimura2.ModularFunctionBounds.ClassificationStatement :=
  PureShimura2.ModularFunctionBounds.ComplexStructure.bounded_equiv_of_indep_specialization
theorem core_derived_bound : PureShimura2.ModularFunctionBounds.symplecticPeriodRealizationExplicit :=
  PureShimura2.ModularFunctionBounds.symplectic_period_realization_explicit_holds (core_numeric_fact o)
theorem growth_branch_result : PureShimura2.CommutantLifting.CompositeTransportStatement :=
  PureShimura2.CommutantLifting.compositeTransport_of_positivity (lie_theoretic_input o) (growth_bound_estimate o)
theorem submodule_assembly : PureShimura2.ModularFunctionBounds.boundedFieldConstructionExplicit :=
  PureShimura2.ModularFunctionBounds.WeightProof.global_assembly_holds (bounded_theta_setup_exists2 o) (core_numeric_fact o) (lie_theoretic_input o) (binary_reduction_bound o) (submodule_system_bound o) (lie_derived_bound o) (submodule_auxiliary_fact o) (core_derived_bound o) (reduction_result o) (growth_branch_result o)
theorem real_part_first : PureShimura2.SubdataAndModularForms.periodImagDetFactorIdentity :=
  PureShimura2.SubdataAndModularForms.R.rational_level_branch_reduction (kernel_symmetry_properties o)
theorem real_part_auxiliary : PureShimura2.SubdataAndModularForms.complexStructureEntryHeightBound :=
  PureShimura2.SubdataAndModularForms.complex_entry_height_bound_holds
theorem real_part_reduction : PureShimura2.ModularFunctionBounds.jacobianPowerRepresentationExplicit :=
  PureShimura2.SubdataAndModularForms.R.weighted_weight_basis_assembly (kernel_symmetry_properties o) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (distance_comparison_bounds o) (lattice_point_count o) (integer_kernel_basis_bound o) (real_part_auxiliary o) (nearby_bounded_point o) (fixed_set_bound o)
theorem further_property_first : PureShimura2.FurtherProperties.thetaHeightLevelChangeBound :=
  PureShimura2.SubdataAndModularForms.T.H.theta_level_change_from_finiteness (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty) (PureShimura2.SubdataAndModularForms.T.H.theta_ratio_conjugate_finiteness_proof (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty) (PureShimuraBounds2.WeightedTensor.IsRelated2.normalized_theta_galois_existence o.uniformSiegelLevelEstimates))
theorem real_part_implication : PureShimura2.SubdataAndModularForms.periodMapStructureOfInputs :=
  PureShimura2.SubdataAndModularForms.R.torsion_branch_weighted_assembly (kernel_symmetry_properties o)
theorem real_part_combination : PureShimura2.SubdataAndModularForms.periodMapLocalStructure :=
  real_part_implication o (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (distance_comparison_bounds o) (lattice_point_count o) (integer_kernel_basis_bound o)
theorem further_property_second : PureShimura2.FurtherProperties.thetaCharScaledColumnBound :=
  PureShimura2.SubdataAndModularForms.R.H.weighted_main_assembly (kernel_symmetry_properties o) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (distance_comparison_bounds o) (lattice_point_count o) (integer_kernel_basis_bound o) (nearby_bounded_point o) (fixed_set_bound o) (PureShimura2.FurtherProperties.IsCompatibleProjection.complex_structure_bound_of_adic (real_part_auxiliary o)) (real_part_combination o)
theorem general_auxiliary_fact : PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoot :=
  PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots.polynomial_matrix_square_root_exists
theorem further_property_third : PureShimura2.FurtherProperties.thetaRatioActionHeightBound :=
  PureShimura2.SubdataAndModularForms.R.H.theta_height_bounds_imply_statement (lattice_point_count o) (real_part_combination o) (PureShimura2.SubdataAndModularForms.T.H.commuting_endo_theta_height_assembly (PureShimuraBounds2.WeightedTensor.IsRelated2.base_proof o.ThetaBaseLevelProperty) (PureShimuraBounds2.WeightedTensor.IsRelated2.reduce2 o.SiegelReductionBound2) (fun g => ((PureShimuraBounds2.WeightedTensor.IsRelated2.normalized_theta_galois_existence o.uniformSiegelLevelEstimates) g).to_combined_input) (PureShimuraBounds2.WeightedTensor.IsRelated2.ht o.uniformSiegelLevelEstimates)) (PureShimura2.SubdataAndModularForms.T.H.isogeny_theta_height_from_level_change (further_property_first o) (general_auxiliary_fact o))
theorem further_property_final : PureShimura2.FurtherProperties.boundedHeightBasisExplicit :=
  PureShimura2.FurtherProperties.bounded_height_basis_explicit_of_inputs (PureShimuraBounds2.WeightedTensor.IsRelated2.grading_rep o.uniformSiegelLevelEstimates) (o.hSecondAuxIndex) (o.hGramDeterminantBounds) (o.hPolynomialPerturbation) (o.hProjectiveThetaInvariance) (o.hDefiningMatrixInput) (o.hAnalyticFamily) (theta_weight_property o) (real_part_bound o) (uniform_weight_bound o) (uniform_weight_auxiliary o) (modular_form_generators o) (quotient_modular_form o) (vanishing_combined o) (vanishing_estimate o) (generator_degree_bound o) (generator_degree_assembly o) (integral_generators_bound o) (growth_bound_estimate o) (log_disc_third_bound o) (log_disc_count_bound o) (bounded_theta_setup_exists2 o) (submodule_assembly o) (real_part_first o) (real_part_reduction o) (further_property_first o) (further_property_second o) (further_property_third o)
end PureShimuraBounds2.CoreInputAssembly
