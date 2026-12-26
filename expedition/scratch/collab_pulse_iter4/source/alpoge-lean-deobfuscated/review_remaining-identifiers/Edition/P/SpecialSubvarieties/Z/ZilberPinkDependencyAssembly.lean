/- Reading edition
Wires many imported analytic, arithmetic and algebraic inputs through a trivial assumption
structure. Assembles analytic uniformization, torsion and height bounds and counting
results into the final Zilber–Pink statement.
-/

import P.Siegel.M.ModerateGrowthSubalgebra
import P.Siegel.F.FibreInterpolationAndFinalBranch
import P.Siegel.E.EquivariantDerivativeAndAdmissibleAlgebra
import P.Siegel.C.CoverLieAndRepresentationAssembly
import P.Siegel.A.AlgebraicityCongruenceAndAssembly
import P.Siegel.U.UniformizationCoveringSections
import P.Siegel.A.AnalyticInverseAndImplicitRoots
import P.Siegel.C.ConnectedPolynomialComplement
import P.Siegel.L.LaplacianAndUpperHalfPlaneSchwarzPick
import P.Siegel.R.RealSpanRationalFunctionals
import P.Siegel.R.RationalProjectionOfInvariants
import P.Siegel.A.AdjointSpanLieSubalgebra
import P.Siegel.S.SymplecticLieSpanClosure
import P.Siegel.S.SelfAdjointNilpotentKernels
import P.Siegel.A.AnticommutantRankConstancy
import P.Siegel.R.RealMatrixEvaluationInjectivity
import P.Siegel.C.CommutatorNormalizationDescent
import P.Siegel.A.AnalyticLinearOdeUniqueness
import P.Siegel.M.MatrixValuedAlgebraicDerivatives
import P.Siegel.L.LogarithmicDerivativeAlongCurves
import P.Siegel.A.AlgebraicClosurePropertiesAndSpans
import P.Siegel.M.MatrixFormDerivativeStructure
import P.Siegel.M.MatrixOdeConjugationInvariance
import P.Siegel.F.FlagDerivativeVanishing
import P.Siegel.F.FlagRankDimensionBound
import P.Siegel.S.SolutionCoverOfMatchedLocus
import P.Siegel.L.LocalSolutionViaImplicitFunction
import P.Siegel.C.CompactFundamentalSetForSolutions
import P.Siegel.L.LocalBranchesCoverSolutions
import P.Siegel.C.ConnectedComponentStabilizerCover
import P.Siegel.A.AdjointRepresentationHodgeForm
import P.Siegel.B.BlockDiagonalRepresentationExtension
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelActionCocycle
import P.Siegel.S.SiegelDomainAnalyticity
import P.Siegel.C.ComplexStructureDerivative
import P.Siegel.L.LogGramDetLaplacian
import P.Siegel.P.ProjectionTraceNonnegativity
import P.Siegel.S.SlowGrowthLocalMaxConstancy
import P.Siegel.S.SchwarzPickEntryBounds
import P.Siegel.I.IntegerLatticeBasisMatrices
import P.Siegel.L.LogGramDetAnalyticAssembly
import P.Siegel.M.ModularActionInverseAndStripBound
import P.Siegel.C.ConstancyOfSupremumHeight
import P.Siegel.A.AnalyticSectionInLevelSet
import P.Siegel.L.LevelSetAnalyticCoordinates
import P.Siegel.A.AlgebraicFunctionIdentityPrinciple
import P.Siegel.L.LineRestrictionExpansion
import P.Siegel.A.AlgebraicAnalyticFunctionDomain
import P.Siegel.T.TranscendenceBasisForFunctionFamilies
import P.Siegel.S.SquarefreeRadicalPolynomials
import P.Siegel.D.DerivativesOfAlgebraicFunctions
import P.Siegel.N.NormalizedEvaluationExistence
import P.Siegel.I.ImplicitDataConstruction
import P.Siegel.S.SectionDataConstruction
import P.Siegel.A.AlgebraicSectionDataProperties
import P.Siegel.S.SectionTransitionMatrixAlgebraicity
import P.Siegel.M.MonodromyConjugationInvariance
import P.Siegel.C.CommutatorSpanInHolonomy
import P.Siegel.L.LieConditionPropagationAlongArcs
import P.Siegel.Z.ZeroDivisorDichotomyOnSolutions
import P.Siegel.Z.ZariskiClosureFibreLift
import P.Siegel.A.AnalyticSectionThroughClosedSet
import P.Siegel.T.ThetaPolynomialHomogenization
import P.Siegel.P.PrimeIdealOfIrreducibleThetaLocus
import P.Siegel.S.SymplecticPeriodLieAlgebra
import P.Siegel.A.AnalyticityOfExponentialSums
import P.Siegel.T.ThetaFunctionAnalyticity
import P.Siegel.T.ThetaGrowthBounds
import P.Siegel.R.RationalPointIdentityPrinciple
import P.Siegel.M.ModerateGrowthFunctionAlgebra
import P.Siegel.S.SiegelPointSizeBounds
import P.Siegel.T.ThetaCharacteristicPeriodicity
import P.Siegel.T.ThetaTransformationLaw
import P.Siegel.G.GradientNondegeneracyAssembly
import P.Siegel.A.AutomorphicMatrixLevelReduction
import P.Siegel.T.ThetaModularityFromAuxiliary
import P.Siegel.T.ThetaUniformizationAssemblyPart2
import P.Siegel.R.RatioImmersionOfThetaCoordinates
import P.Siegel.T.TranscendenceDegreeDependence
import P.Siegel.C.ClosureUnderPolynomialOperations
import P.Siegel.C.ConditionalResultsSummary
import P.Siegel.T.ThetaIdealAndGaloisConjugation
import P.Siegel.H.HolomorphicRegularityAlgebraicLocus
import P.Siegel.T.ThetaCharacteristicHeightBoundsPart2
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.Siegel.G.GaloisFixedThetaValues
import P.Siegel.C.CountingImpliesArcInstance
import P.Siegel.T.ThetaGaloisPropertySummary
import P.Siegel.C.ComplexReindexingOfIntegerPolynomials
import P.Siegel.V.ValuationsOverAlgebraicClosureExtensions
import P.Siegel.G.GaloisMatchingOfComplexEmbeddings
import P.Siegel.D.DensityBoundOverPartitionedUnions
import P.Siegel.L.LevelFourChartsAndClosedFieldMaps
import P.Siegel.I.IntegralAnalyticFunctionsOnHalfPlane
import P.Siegel.E.ExplicitCostBoundsArithmetic
import P.Siegel.B.BoundedFieldExtensionProof
import P.Siegel.R.RootsOfUnityAndHeightAbsorption
import P.Siegel.V.ValuationTransferForGeneratedField
import P.Siegel.G.GaloisMovedCoordinateTrichotomy
import P.Siegel.S.SurjectiveQuotientDensity
import P.Siegel.A.AnalyticInputsSecondAssembly
import P.Siegel.C.CongruenceAndFinalAssembly
import P.Siegel.P.PolynomialExponentDomination
import P.Siegel.T.ThetaRatioIntegralityAndFieldBounds
import P.Siegel.V.ValuationsAndThetaTransformations
import P.Siegel.L.LimitThetaRatiosAndProportionality
import P.Siegel.N.NonexplicitPairingBoxLowerBound
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative
import P.Siegel.T.ThetaConeClosureAndHolomorphicCharts
import P.Siegel.G.GeneralPositionDensityOfDomains
import P.Siegel.M.MinimalLieDomainProperties
import P.Siegel.P.ProjectionCharacterizesSpecialDomain
import P.Siegel.D.DensityOfSpecialPointsInLoci
import P.Siegel.C.CountabilityOfSpecialPoints
import P.Siegel.E.ExistenceOfLevelStructures
import P.Siegel.A.AtypicalFrameworkInputWiring
import P.Siegel.G.GaloisActionOnThetaValues
import P.Siegel.F.FrobeniusArgumentAssembly
import P.Siegel.A.AlgebraicityOfLieDomainOrbits
import P.Siegel.G.GaloisIntegralityFromConjugationAction
import P.AdditionalResults.F.FixedVectorsForLevelFourMatrices
import P.AdditionalResults.D.DerivationsOfPolynomialRelations
import P.AdditionalResults.C.ConsequenceOfSecondAuxiliaryIndex
import P.Siegel.M.ModularFormNormTransferReduction
import P.Siegel.M.ModularFormThetaPowerComparison
import P.Siegel.B.BoundedThetaZeroLocusClosure
import P.Siegel.T.ThetaLocusClosednessAssembly
import P.Siegel.M.ModularFinitenessTransferAssembly
import P.Siegel.A.AlgebraicThetaValuesAndFinalAssembly
import P.Siegel.S.SpecialOrbitDescriptionAtLevelThree
import P.Siegel.P.PolynomialAnalyticSlicePerturbations
import P.Siegel.T.TangentKernelTranscendenceBound
import P.Siegel.H.HolomorphicTranscendenceDegreeRules
import P.Siegel.S.SliceAndProjectionIdentities
import P.Siegel.A.AnalyticCurvesInSpecialSets
import P.Siegel.S.SpecialClosureDimensionInvariance
import P.Siegel.B.BoundedProjectionTensorsOnTranslates
import P.AdditionalResults.U.UniformGaussianThetaBound
import P.Siegel.T.ThetaSpecialSetAssembly
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit
import P.Siegel.C.CountableSubfieldGenericPoints
import P.Siegel.P.PrimeIdealTranscendenceDegree
import P.Siegel.H.HomogenizationIdealCorrespondence
import P.Siegel.F.FieldOfDefinitionProperties
import P.Siegel.D.DimensionAsTranscendenceDegree
import P.Siegel.N.NoetherianClosedSetDimension
import P.Siegel.S.SpecialDefectPrinciple
import P.Siegel.D.DefiningIdealFieldDescent
import P.Siegel.G.GenericPointClosures
import P.Siegel.G.GaloisConjugatePointInvariance
import P.Siegel.S.SpecialBoundsOverFiniteFields
import P.Siegel.A.AlgebraicSpecialPointFiniteness
import P.Siegel.C.CountableAlgClosedSpecialization
import P.Siegel.G.GroupSaturationOfClosedSets
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms
import P.Siegel.B.BoundedDegreeAlgebraicSpecialization
import P.Siegel.M.MainFinitenessAssembly
import P.Siegel.C.CorrespondenceTransferOfClosedSets
import P.Siegel.P.PolynomialLatticeIndexBound
import P.Siegel.T.TranscendenceInputAssembly
import P.Siegel.T.ThetaDualLatticeBound
import P.AdditionalResults.I.IntegralScalingAtHeightBound

set_option autoImplicit false
namespace ZilberPinkAssembly3

structure Hypotheses : Prop where

theorem preliminary_consequence_input (_o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  Siegel2.Relations2.adapted_polynomial_basis3
theorem core_scheme_statement (_o : Hypotheses) : Siegel2.ThetaLevelExistenceFromReduction :=
  Siegel2.level_structure_existence
theorem atypical_branch (_o : Hypotheses) : Siegel2.ThetaBaseExistence :=
  Siegel2.Relations2.main_statement_holds2
theorem core_auxiliary_statement (_o : Hypotheses) : Siegel2.FirstAuxIndex :=
  Siegel2.translation_rules_hold
theorem atypical_assembly (o : Hypotheses) : Siegel2.FrobeniusGradingExists :=
  core_scheme_statement o (atypical_branch o) (preliminary_consequence_input o) (core_auxiliary_statement o)
theorem coeff_norm_holds (_o : Hypotheses) : Siegel2.coefficientNorm2 :=
  Siegel2.complex_structure_properties
theorem prelim_auxiliary_hypothesis (_o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  Siegel2.gram_bounds
theorem scheme_setting_statement (_o : Hypotheses) : Siegel2.GaloisThetaTwist :=
  Siegel2.Relations2.galois_conjugate_theta
theorem atypical_reduction (o : Hypotheses) : Siegel2.NormalizedThetaGaloisExistence :=
  Siegel2.GaloisActionOnDomainPoints.normalized_galois_theta_existence (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_branch o) (scheme_setting_statement o)
theorem uniformization_assembly_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.UniformizationFromInputs :=
  Siegel2.AnalyticUniformization.uniformization_proof
theorem lambda_bounds_hold (_o : Hypotheses) : Siegel2.AnalyticUniformization.hLambdaBounds :=
  Siegel2.AnalyticUniformization.siegel_action_properties
theorem analytic_uniformization_step (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanLieClosure :=
  Siegel2.AnalyticUniformization.span_closed_bracket_and_symplectic
theorem torsion_values_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.CommutatorStabilityPropagationFromInputs :=
  Siegel2.AnalyticUniformization.lie_condition_propagates_along_arc
theorem one_le_j (_o : Hypotheses) : Siegel2.AnalyticUniformization.hOneLeJ :=
  Siegel2.AnalyticUniformization.complex_structure_of_siegel_point
theorem analytic_uniformization_limit (_o : Hypotheses) : Siegel2.AnalyticUniformization.SiegelAnalyticityFromInputs :=
  Siegel2.AnalyticUniformization.siegel_analyticity_proof
theorem lie_analytic_base (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNeg :=
  Siegel2.AnalyticUniformization.place_extension
theorem uniformization_jacobian_cube (o : Hypotheses) : Siegel2.AnalyticUniformization.hJCube :=
  analytic_uniformization_limit o (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o)
theorem analytic_uniformization_parameter (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstantFinrankOnConnected :=
  Siegel2.AnalyticUniformization.finrank_anticommutant_constant_proof
theorem torsion_values_of_inputs (o : Hypotheses) : Siegel2.AnalyticUniformization.hBetaLe5 :=
  torsion_values_input o (one_le_j o) (uniformization_jacobian_cube o) (analytic_uniformization_parameter o)
theorem galois_action_on_domain_points3 (o : Hypotheses) : Siegel2.GaloisCompositionAndLevelFourAction :=
  Siegel2.GaloisActionOnDomainPoints.galois_composition_and_level_four (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem aux_index_holds (_o : Hypotheses) : Siegel2.SecondAuxIndex :=
  Siegel2.theta_level_group_properties
theorem canonical_form_construction (_o : Hypotheses) : Siegel2.ConeVanishingIdealPrimeDependence :=
  Siegel2.theta_cone_prime_and_dimension_bound
theorem core_auxiliary_input (_o : Hypotheses) : Siegel2.LocalLogApproximationAndSeparation :=
  Siegel2.local_log_approximation_separation
theorem uniformization_structure_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleFromCalculus :=
  Siegel2.AnalyticUniformization.action_cocycle_from_calculus
theorem analytic_uniformization_lie_base (o : Hypotheses) : Siegel2.AnalyticUniformization.ActionCocycleIdentities :=
  uniformization_structure_fact o (lie_analytic_base o)
theorem uniformization_dimension_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.RealSpanRationalCriterion :=
  Siegel2.AnalyticUniformization.real_span_rational_criterion
theorem analytic_uniformization_inequality (_o : Hypotheses) : Siegel2.AnalyticUniformization.MultiplicityBound :=
  Siegel2.AnalyticUniformization.rational_projection_preserves_invariance
theorem analytic_uniformization_decay (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankBoundFromInputs :=
  Siegel2.AnalyticUniformization.real_eval_linear_injective
theorem analytic_uniformization_one_le_j (o : Hypotheses) : Siegel2.AnalyticUniformization.FinrankComplexImageBound :=
  analytic_uniformization_decay o (one_le_j o)
theorem analytic_uniformization_relation_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.hPos13 :=
  Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
theorem uniformization_exponential_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ExpSeriesAnalyticity :=
  Siegel2.AnalyticUniformization.exp_series_analyticity_proof
theorem analytic_uniformization_expansion (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaAnalyticFromExpSeries :=
  Siegel2.AnalyticUniformization.theta_analytic_from_exp_series
theorem analytic_uniformization_degree (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaGrowthFromAnalytic :=
  Siegel2.AnalyticUniformization.theta_growth_from_analytic
theorem uniformization_basic_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalVanishingIdentity :=
  Siegel2.AnalyticUniformization.analytic_eq_zero_of_vanish_on_rationals
theorem uniformization_degree_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.GrowthSubalgebraFromAction :=
  Siegel2.AnalyticUniformization.moderate_growth_subalgebra_exists
theorem analytic_uniformization_continuity (_o : Hypotheses) : Siegel2.AnalyticUniformization.SizeBoundsFromInputs :=
  Siegel2.AnalyticUniformization.size_bounds_from_inputs
theorem uniformization_periodicity (_o : Hypotheses) : Siegel2.AnalyticUniformization.periodicity :=
  Siegel2.AnalyticUniformization.coordinate_identity
theorem analytic_uniformization_lift (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaTransformationFromInputs :=
  Siegel2.AnalyticUniformization.theta_transformation_proof
theorem analytic_uniformization_valuation (_o : Hypotheses) : Siegel2.AnalyticUniformization.GradientNondegeneracyFromInputs :=
  Siegel2.AnalyticUniformization.gradient_nondegeneracy_from_inputs
theorem analytic_uniformization_valuation_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.AutomorphicMatrixFromInputs :=
  Siegel2.AnalyticUniformization.automorphic_matrix_proof
theorem analytic_uniformization_normalization (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModularityFromAux :=
  Siegel2.AnalyticUniformization.theta_modularity_from_aux
theorem uniformization_lattice_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.RatioImmersionFromInputs :=
  Siegel2.AnalyticUniformization.ratio_immersion_proof
theorem conjugation_reduction2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.conjugationReduction :=
  Siegel2.AnalyticUniformization.uniformization_from_theta_proof
theorem analytic_uniformization_norm (_o : Hypotheses) : Siegel2.AnalyticUniformization.PeriodLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.period_lie_algebra_from_inputs
theorem analytic_uniformization_identity (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.exists_nonzero_relation_of_inputs
theorem analytic_uniformization_partition (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaFormConstructionFromInputs :=
  Siegel2.AnalyticUniformization.theta_form_construction_proof
theorem analytic_uniformization_period (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.arithmetic_bound_of_inputs
theorem uniformization_surjectivity_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ActionDerivativeFromInputs :=
  Siegel2.AnalyticUniformization.action_derivative_from_inputs
theorem analytic_uniformization_ratio (_o : Hypotheses) : Siegel2.AnalyticUniformization.VectorFrameFromInputs :=
  Siegel2.AnalyticUniformization.admissible_algebra_step_of_inputs
theorem uniformization_compatibility_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalFormFromInputs :=
  Siegel2.AnalyticUniformization.admissible_function_result_of_inputs
theorem analytic_uniformization_lattice (_o : Hypotheses) : Siegel2.AnalyticUniformization.FrameChartFromInputs :=
  Siegel2.AnalyticUniformization.frame_chart_proof
theorem uniformization_core_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.FrameChartExistence :=
  (Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (galois_action_on_domain_points3 o) (atypical_assembly o) (aux_index_holds o) (canonical_form_construction o) (core_auxiliary_input o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (uniformization_dimension_fact o) (analytic_uniformization_inequality o) (analytic_uniformization_one_le_j o) (analytic_uniformization_relation_bound o) (uniformization_exponential_fact o) (analytic_uniformization_expansion o) (analytic_uniformization_degree o) (uniformization_basic_fact o) (uniformization_degree_fact o) (analytic_uniformization_continuity o) (uniformization_periodicity o) (analytic_uniformization_lift o) (analytic_uniformization_valuation o) (analytic_uniformization_valuation_bound o) (analytic_uniformization_normalization o) (uniformization_lattice_fact o) (conjugation_reduction2 o) (analytic_uniformization_norm o) (analytic_uniformization_identity o) (analytic_uniformization_partition o) (analytic_uniformization_period o) (uniformization_surjectivity_fact o) (analytic_uniformization_ratio o) (uniformization_compatibility_fact o) (analytic_uniformization_lattice o)).1
theorem analytic_uniformization_constant (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseDetDerivFromCalculus :=
  Siegel2.AnalyticUniformization.inverse_det_deriv_from_calculus
theorem analytic_uniformization_auxiliary3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComplexStructureDerivFromInputs :=
  Siegel2.AnalyticUniformization.complex_structure_deriv_from_inputs
theorem analytic_uniformization_series (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationFromInputs :=
  Siegel2.AnalyticUniformization.adjoint_representation_exists
theorem analytic_uniformization_residue (_o : Hypotheses) : Siegel2.AnalyticUniformization.BlockDiagonalRepresentation :=
  Siegel2.AnalyticUniformization.block_diagonal_representation_exists
theorem analytic_uniformization_index (_o : Hypotheses) : Siegel2.AnalyticUniformization.ProjectionTraceNonneg :=
  Siegel2.AnalyticUniformization.projection_trace_nonneg_proof
theorem analytic_uniformization_weight (_o : Hypotheses) : Siegel2.AnalyticUniformization.prime_ideal_trdeg_properties :=
  Siegel2.AnalyticUniformization.log_gram_det_laplacian_pairs
theorem analytic_uniformization_coset (_o : Hypotheses) : Siegel2.AnalyticUniformization.LaplacianBasicFacts :=
  Siegel2.AnalyticUniformization.laplacian_basic_facts_proof
theorem uniformization_rank_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromLaplacianFacts :=
  Siegel2.AnalyticUniformization.constancy_of_slow_growth
theorem uniformization_finiteness_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane :=
  Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
theorem analytic_uniformization_reduction (_o : Hypotheses) : Siegel2.AnalyticUniformization.ImagBoundFromSchwarzPick :=
  Siegel2.AnalyticUniformization.imag_bound_from_schwarz_pick
theorem analytic_uniformization_base3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.PolynomialComplementConnected :=
  Siegel2.AnalyticUniformization.polynomial_complement_connected_proof
theorem analytic_uniformization_homogeneity (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoverSurjectiveFromConnected :=
  Siegel2.AnalyticUniformization.H.preconnected_induction
theorem analytic_uniformization_height (_o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleFromAction :=
  Siegel2.AnalyticUniformization.H.connected_extends
theorem uniformization_holomorphy_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoveringMapFromAction :=
  Siegel2.AnalyticUniformization.H.uniformization_holds2
theorem analytic_uniformization_holomorphy (_o : Hypotheses) : Siegel2.AnalyticUniformization.LiftingFromCoveringMap :=
  Siegel2.AnalyticUniformization.H.lift_extends
theorem analytic_uniformization_coefficients (_o : Hypotheses) : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists :=
  Siegel2.AnalyticUniformization.lattice_basis_proof
theorem analytic_uniformization_cover (_o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetFromInputs :=
  Siegel2.AnalyticUniformization.log_gram_det_from_inputs
theorem analytic_uniformization_assembly (_o : Hypotheses) : Siegel2.AnalyticUniformization.CuspLogBoundFromInputs :=
  Siegel2.AnalyticUniformization.modular_action_main_assembly
theorem analytic_uniformization_recursion_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ConstancyFromInputs :=
  Siegel2.AnalyticUniformization.heightSup_constant_proof
theorem uniformization_cocycle_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLevelSection :=
  Siegel2.AnalyticUniformization.exists_analytic_section_in_level_set
theorem uniformization_period_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.SpanRigidityFromInputs :=
  Siegel2.AnalyticUniformization.level_set_points_coincide
theorem analytic_uniformization_lemma2 (_o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeInvarianceFromInputs :=
  Siegel2.AnalyticUniformization.lattice_bound_on_cover
theorem analytic_uniformization_kernel (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointCombinationFromInputs :=
  Siegel2.AnalyticUniformization.representation_bound_on_cover
theorem uniformization_density_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.RationalLieSubalgebraExists :=
  Siegel2.AnalyticUniformization.rational_lie_subalgebra_exists
theorem analytic_uniformization_density (_o : Hypotheses) : Siegel2.AnalyticUniformization.AdmissibleSpanFromInputs :=
  Siegel2.AnalyticUniformization.monodromy_lie_algebra_of_inputs
theorem canonical_height_bound_for_induced_hom (o : Hypotheses) : Siegel2.AnalyticUniformization.CanonicalHeightBoundForInducedHom :=
  Siegel2.AnalyticUniformization.induced_hom_bound_of_inputs (lie_analytic_base o) (analytic_uniformization_constant o) (one_le_j o) (lambda_bounds_hold o) (uniformization_structure_fact o) (analytic_uniformization_limit o) (analytic_uniformization_auxiliary3 o) (analytic_uniformization_series o) (analytic_uniformization_residue o) (analytic_uniformization_index o) (analytic_uniformization_weight o) (analytic_uniformization_coset o) (uniformization_rank_fact o) (uniformization_finiteness_fact o) (analytic_uniformization_reduction o) (analytic_uniformization_base3 o) (analytic_uniformization_homogeneity o) (analytic_uniformization_height o) (uniformization_holomorphy_fact o) (analytic_uniformization_holomorphy o) (analytic_uniformization_coefficients o) (analytic_uniformization_cover o) (analytic_uniformization_assembly o) (analytic_uniformization_recursion_input o) (uniformization_cocycle_fact o) (uniformization_period_fact o) (analytic_uniformization_lemma2 o) (analytic_uniformization_kernel o) (uniformization_dimension_fact o) (analytic_uniformization_inequality o) (uniformization_density_fact o) (analytic_uniformization_density o)
theorem lie_analytic_dvd_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  Siegel2.AnalyticUniformization.analytic_implicit_root_proof
theorem lie_analytic_extension (_o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  Siegel2.AnalyticUniformization.inverse_function_theorem_proof
theorem analytic_uniformization_lie (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSolutionFromImplicit :=
  Siegel2.AnalyticUniformization.matched_implicit_function_proof
theorem analytic_uniformization_span (_o : Hypotheses) : Siegel2.AnalyticUniformization.CompactFundamentalSet :=
  Siegel2.AnalyticUniformization.matched_compact_fundamental_set
theorem analytic_uniformization_derivative (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionCoverFromInputs :=
  Siegel2.AnalyticUniformization.local_branches_cover_proof
theorem analytic_uniformization_input3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.SolutionCoverFromInputs :=
  Siegel2.AnalyticUniformization.matched_locus_is_cover
theorem uniformization_normalization_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.ComponentCoverFromAction :=
  Siegel2.AnalyticUniformization.connected_component_covering
theorem analytic_gradient_stability (_o : Hypotheses) : Siegel2.AnalyticUniformization.hHost :=
  Siegel2.AnalyticUniformization.exists_holomorphic_locus_chart
theorem analytic_theta_parallelogram_bounds (_o : Hypotheses) : Siegel2.AnalyticUniformization.hNPos4 :=
  Siegel2.AnalyticUniformization.noetherian_dimension_theory
theorem analytic_uniformization_estimate (_o : Hypotheses) : Siegel2.AnalyticUniformization.relationFromInverseFunction :=
  Siegel2.AnalyticUniformization.line_restriction_from_inputs
theorem uniformization_continuity_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.algebraicityFromClosure :=
  Siegel2.AnalyticUniformization.zero_product_algebraic_proof
theorem analytic_uniformization_torsion (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsTranscendenceBasis :=
  Siegel2.AnalyticUniformization.transcendence_basis_exists
theorem analytic_uniformization_scaling (_o : Hypotheses) : Siegel2.AnalyticUniformization.existsSeparableSystem :=
  Siegel2.AnalyticUniformization.radical_polynomial_family_exists
theorem uniformization_kernel_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.derivativeAlgebraicityFromInputs :=
  Siegel2.AnalyticUniformization.derivative_algebraicity_proof
theorem analytic_uniformization_growth (_o : Hypotheses) : Siegel2.AnalyticUniformization.EvaluationBoundFromTransfer :=
  Siegel2.AnalyticUniformization.curve_extension_holds
theorem analytic_uniformization_tail (_o : Hypotheses) : Siegel2.AnalyticUniformization.ImplicitDataFromInputs :=
  Siegel2.AnalyticUniformization.tangent_derivative_holds
theorem analytic_uniformization_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataFromInputs :=
  Siegel2.AnalyticUniformization.local_nonvanishing_holds
theorem analytic_uniformization_trace (_o : Hypotheses) : Siegel2.AnalyticUniformization.SectionDataPropertiesFromInputs :=
  Siegel2.AnalyticUniformization.tangent_lift_holds2
theorem analytic_uniformization_estimate_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.TransitionMatrixFromInputs :=
  Siegel2.AnalyticUniformization.block_derivative_formula_holds
theorem analytic_uniformization_quotient (_o : Hypotheses) : Siegel2.AnalyticUniformization.importedConstantZero :=
  Siegel2.AnalyticUniformization.linear_ode_zero_uniqueness_proof
theorem analytic_uniformization_order (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivPropsFromCalculus :=
  Siegel2.AnalyticUniformization.log_derivative_matrix_proof
theorem uniformization_torsion_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.localFrameFromInputs :=
  Siegel2.AnalyticUniformization.maximal_independent_reduction
theorem analytic_uniformization_period_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.spanConstancyFromODE :=
  Siegel2.AnalyticUniformization.matrix_form_derivative_structure
theorem analytic_uniformization_holds3 (_o : Hypotheses) : Siegel2.AnalyticUniformization.logDerivLieAlgebraFromInputs :=
  Siegel2.AnalyticUniformization.matrix_differential_assembly_proof
theorem analytic_uniformization_boundary (_o : Hypotheses) : Siegel2.AnalyticUniformization.monodromyMembershipFromInputs :=
  Siegel2.AnalyticUniformization.conjugation_invariance_theorem
theorem analytic_uniformization_convergence (_o : Hypotheses) : Siegel2.AnalyticUniformization.FlagDerivativeVanishingFromInputs :=
  Siegel2.AnalyticUniformization.local_matrix_bound_holds
theorem analytic_uniformization_estimate_step (_o : Hypotheses) : Siegel2.AnalyticUniformization.normSliceDecomposition :=
  Siegel2.AnalyticUniformization.evaluation_rank_bound_proof
theorem uniformization_discreteness_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.CoverInertConjugateImplication :=
  Siegel2.AnalyticUniformization.local_core_holds
theorem algebraic_size_bounds_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.hMulLe17 :=
  Siegel2.AnalyticUniformization.algebraic_size_bounds_holds2
theorem level_bound_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.levelBoundFromInputs :=
  Siegel2.AnalyticUniformization.uniform_level_bound3
theorem uniformization_extra_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.bounded_projection_tensor_assembly :=
  Siegel2.AnalyticUniformization.lie_bound_of_level_bound
theorem uniformization_side_input (_o : Hypotheses) : Siegel2.AnalyticUniformization.arcLieBoundAssembly :=
  Siegel2.AnalyticUniformization.arc_lie_bound_assembly
theorem uniformization_final_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.analyticArcLieAlgebraBound :=
  Siegel2.AnalyticUniformization.analytic_arc_lie_bound_of_inputs (canonical_height_bound_for_induced_hom o) (lie_analytic_base o) (analytic_uniformization_constant o) (one_le_j o) (lambda_bounds_hold o) (uniformization_structure_fact o) (analytic_uniformization_limit o) (lie_analytic_dvd_input o) (lie_analytic_extension o) (analytic_uniformization_lie o) (analytic_uniformization_span o) (analytic_uniformization_derivative o) (analytic_uniformization_input3 o) (uniformization_normalization_fact o) (analytic_uniformization_height o) (uniformization_density_fact o) (analytic_uniformization_step o) (analytic_gradient_stability o) (analytic_uniformization_parameter o) (analytic_uniformization_decay o) (analytic_uniformization_relation_bound o) (analytic_theta_parallelogram_bounds o) (analytic_uniformization_estimate o) (uniformization_continuity_fact o) (analytic_uniformization_torsion o) (analytic_uniformization_scaling o) (uniformization_kernel_fact o) (analytic_uniformization_growth o) (analytic_uniformization_tail o) (analytic_uniformization_bound o) (analytic_uniformization_trace o) (analytic_uniformization_estimate_input o) (analytic_uniformization_quotient o) (analytic_uniformization_order o) (uniformization_torsion_fact o) (analytic_uniformization_period_bound o) (analytic_uniformization_holds3 o) (analytic_uniformization_boundary o) (analytic_uniformization_convergence o) (analytic_uniformization_estimate_step o) (uniformization_discreteness_fact o) (algebraic_size_bounds_input o) (torsion_values_input o) (level_bound_input o) (uniformization_extra_input o) (uniformization_side_input o)
theorem analytic_uniformization_holds (o : Hypotheses) : Siegel2.AnalyticUniformization :=
  uniformization_assembly_input o (atypical_assembly o) (lambda_bounds_hold o) (analytic_uniformization_step o) (torsion_values_of_inputs o) (uniformization_core_estimate o) (uniformization_final_estimate o)
theorem count_input2 (_o : Hypotheses) : Siegel2.CountingImpliesAnalyticArc :=
  Siegel2.Count2.countingImpliesAnalyticArc
theorem count_consequence (o : Hypotheses) : Siegel2.CountingForFixedReductionConstant :=
  Siegel2.counting_for_fixed_constant (count_input2 o)
theorem atypical_estimates (_o : Hypotheses) : Siegel2.hCoordBounds :=
  Siegel2.estimates3
theorem local_uniformization2 (_o : Hypotheses) : Siegel2.LocalUniformization :=
  Siegel2.local_uniformization
theorem polynomial_perturbation_bounds2 (_o : Hypotheses) : Siegel2.SpecialLieStructure :=
  Siegel2.projection_structure_bounds
theorem stabilizer_finiteness (_o : Hypotheses) : Siegel2.SiegelCoordinateChart :=
  Siegel2.cayley_chart_properties
theorem subalgebra_gradient_models2 (_o : Hypotheses) : Siegel2.TangentSymplecticCorrespondence :=
  Siegel2.subalgebra_gradient_models
theorem galois_twist_scalars (_o : Hypotheses) : Siegel2.MemSubvarietyIffCoordInSlice :=
  Siegel2.mem_locus_iff_coordinate_mem_slice
theorem energy_valuation_bounds2 (_o : Hypotheses) : Siegel2.SubvarietyBasicProperties :=
  Siegel2.locus_structure_properties
theorem minimal_lie_domain_properties2 (_o : Hypotheses) : Siegel2.MinimalLieDomainProperties :=
  Siegel2.minimal_lie_domain_properties
theorem block_lie_products (_o : Hypotheses) : Siegel2.BlockLieProducts :=
  Siegel2.block_lie_products_holds
theorem lie_domain_transport_by_iso (_o : Hypotheses) : Siegel2.LieDomainTransportByIsomorphism :=
  Siegel2.lie_domain_transport
theorem prelim_scaling_input (_o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  Siegel2.inverse_weighted_coercivity
theorem prelim_reduction_hypothesis (_o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  Siegel2.dominance_closure_properties
theorem reduced_metric_complex_bounds (_o : Hypotheses) : Siegel2.placesFour :=
  Siegel2.reduced_metric_and_complex_structure_bounds
theorem prelim_reduction_input (_o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  Siegel2.integer_entries_bounded_by_trace
theorem orbit_distance_holds (_o : Hypotheses) : Siegel2.CentralizerTransposeConstancy :=
  Siegel2.hodge_conj_commutant_constant
theorem core_input_statement (_o : Hypotheses) : Siegel2.ProjectionBoundFromMatrixEstimates :=
  Siegel2.projection_bound_from_matrix_estimates
theorem quadratic_projection_bound2 (o : Hypotheses) : Siegel2.QuadraticProjectionBound :=
  core_input_statement o (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (reduced_metric_complex_bounds o) (prelim_reduction_input o)
theorem galois_inverse_commutant (o : Hypotheses) : Siegel2.GaloisInverseAndCommutantTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_inverse_and_commutant (coeff_norm_holds o)
theorem algebraic_locus_from_holomorphic_regularity2 (_o : Hypotheses) : Siegel2.AlgebraicLocusFromHolomorphicRegularity :=
  Siegel2.Relations2.algebraic_locus_of_holomorphic2
theorem holomorphic_implies_cont_diff_one2 (_o : Hypotheses) : Siegel2.HolomorphicImpliesContDiffOne :=
  Siegel2.holomorphic_contDiffOn_one
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  algebraic_locus_from_holomorphic_regularity2 o (holomorphic_implies_cont_diff_one2 o)
theorem analytic_uniformization_conjugation (o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaModerateGrowth :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (galois_action_on_domain_points3 o) (atypical_assembly o) (aux_index_holds o) (canonical_form_construction o) (core_auxiliary_input o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (uniformization_dimension_fact o) (analytic_uniformization_inequality o) (analytic_uniformization_one_le_j o) (analytic_uniformization_relation_bound o) (uniformization_exponential_fact o) (analytic_uniformization_expansion o) (analytic_uniformization_degree o) (uniformization_basic_fact o) (uniformization_degree_fact o) (analytic_uniformization_continuity o) (uniformization_periodicity o) (analytic_uniformization_lift o) (analytic_uniformization_valuation o) (analytic_uniformization_valuation_bound o) (analytic_uniformization_normalization o) (uniformization_lattice_fact o) (conjugation_reduction2 o) (analytic_uniformization_norm o) (analytic_uniformization_identity o) (analytic_uniformization_partition o) (analytic_uniformization_period o) (uniformization_surjectivity_fact o) (analytic_uniformization_ratio o) (uniformization_compatibility_fact o) (analytic_uniformization_lattice o)).2).2
theorem conjugation_estimates_hold (o : Hypotheses) : Siegel2.AnalyticUniformization.ExistsLocalChart :=
  ((Siegel2.AnalyticUniformization.frame_chart_and_uniformization_of_inputs (galois_action_on_domain_points3 o) (atypical_assembly o) (aux_index_holds o) (canonical_form_construction o) (core_auxiliary_input o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (uniformization_jacobian_cube o) (uniformization_dimension_fact o) (analytic_uniformization_inequality o) (analytic_uniformization_one_le_j o) (analytic_uniformization_relation_bound o) (uniformization_exponential_fact o) (analytic_uniformization_expansion o) (analytic_uniformization_degree o) (uniformization_basic_fact o) (uniformization_degree_fact o) (analytic_uniformization_continuity o) (uniformization_periodicity o) (analytic_uniformization_lift o) (analytic_uniformization_valuation o) (analytic_uniformization_valuation_bound o) (analytic_uniformization_normalization o) (uniformization_lattice_fact o) (conjugation_reduction2 o) (analytic_uniformization_norm o) (analytic_uniformization_identity o) (analytic_uniformization_partition o) (analytic_uniformization_period o) (uniformization_surjectivity_fact o) (analytic_uniformization_ratio o) (uniformization_compatibility_fact o) (analytic_uniformization_lattice o)).2).1
theorem analytic_uniformization_comparison (_o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalityFromInputs :=
  Siegel2.AnalyticUniformization.lie_subalgebra_bound_on_cover
theorem meet_distance_bound (o : Hypotheses) : Siegel2.AnalyticUniformization.hMeetDist :=
  analytic_uniformization_auxiliary3 o (lie_analytic_base o) (one_le_j o) (uniformization_jacobian_cube o)
theorem analytic_uniformization_height_input (o : Hypotheses) : Siegel2.AnalyticUniformization.IdentityPrincipleOnCover :=
  analytic_uniformization_height o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_model (o : Hypotheses) : Siegel2.AnalyticUniformization.DerivativeSpanRigidity :=
  uniformization_period_fact o (uniformization_jacobian_cube o) (analytic_uniformization_height_input o)
theorem derivation_descent_holds (_o : Hypotheses) : Siegel2.AnalyticUniformization.hFamilyBound2 :=
  Siegel2.AnalyticUniformization.derivation_descent_proof
theorem uniformization_combined_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.MinimalLieSubalgebraCriterion :=
  analytic_uniformization_comparison o (one_le_j o) (uniformization_jacobian_cube o) (meet_distance_bound o) (analytic_uniformization_model o) (analytic_uniformization_step o) (analytic_uniformization_parameter o) (derivation_descent_holds o)
theorem lie_analytic_divisibility (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMapInjective :=
  analytic_uniformization_lie o (lie_analytic_dvd_input o) (lie_analytic_extension o)
theorem analytic_uniformization_spread (o : Hypotheses) : Siegel2.AnalyticUniformization.FiniteLocalSectionCover :=
  analytic_uniformization_derivative o (lie_analytic_divisibility o) (analytic_uniformization_span o)
theorem analytic_point_morphisms2 (o : Hypotheses) : Siegel2.AnalyticUniformization.PointMorphisms :=
  analytic_uniformization_input3 o (analytic_uniformization_lie_base o) (lie_analytic_divisibility o) (analytic_uniformization_spread o)
theorem level_four_periodic_vectors_fixed2 (o : Hypotheses) : Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed :=
  uniformization_normalization_fact o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_matrix (_o : Hypotheses) : Siegel2.AnalyticUniformization.ZeroProductFromIdentityPrinciple :=
  Siegel2.AnalyticUniformization.analytic_zero_divisor_dichotomy
theorem paired_row_product (_o : Hypotheses) : Siegel2.AnalyticUniformization.pairedRowProduct :=
  Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
theorem analytic_uniformization_relation (_o : Hypotheses) : Siegel2.AnalyticUniformization.BinaryField :=
  Siegel2.AnalyticUniformization.R.binaryField_holds
theorem analytic_uniformization_symmetry (_o : Hypotheses) : Siegel2.AnalyticUniformization.LocalSectionFromInputs :=
  Siegel2.AnalyticUniformization.analytic_section_through_closed_set
theorem analytic_uniformization_estimate_bound (_o : Hypotheses) : Siegel2.AnalyticUniformization.FiberSurjectivityFromInputs :=
  Siegel2.AnalyticUniformization.algebraic_closure_step
theorem analytic_uniformization_rank (_o : Hypotheses) : Siegel2.AnalyticUniformization.UniformizationReduction2 :=
  Siegel2.AnalyticUniformization.zero_locus_fibre_assembly
theorem analytic_uniformization_unit (_o : Hypotheses) : Siegel2.AnalyticUniformization.ThetaPolynomialCorrespondence :=
  Siegel2.AnalyticUniformization.ladder_compactness_holds
theorem uniformization_injectivity_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.PrimeIdealRealizationFromInputs :=
  Siegel2.AnalyticUniformization.prime_ideal_realization
theorem uniformization_local_fact (_o : Hypotheses) : Siegel2.AnalyticUniformization.FinalBranchFromInputs :=
  Siegel2.AnalyticUniformization.final_branch_from_inputs2
theorem analytic_uniformization_main (o : Hypotheses) : Siegel2.PrimeFiltrationFamily :=
  Siegel2.AnalyticUniformization.prime_filtration_family_of_inputs (atypical_assembly o) (scheme_setting_applied o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (analytic_uniformization_conjugation o) (conjugation_estimates_hold o) (canonical_height_bound_for_induced_hom o) (uniformization_combined_estimate o) (analytic_uniformization_torsion o) (analytic_uniformization_scaling o) (analytic_point_morphisms2 o) (analytic_uniformization_spread o) (analytic_uniformization_base3 o) (level_four_periodic_vectors_fixed2 o) (analytic_uniformization_height_input o) (analytic_uniformization_matrix o) (paired_row_product o) (analytic_uniformization_relation o) (analytic_uniformization_symmetry o) (analytic_uniformization_estimate_bound o) (analytic_uniformization_rank o) (analytic_uniformization_unit o) (uniformization_injectivity_fact o) (uniformization_local_fact o)
theorem atypical_input_alpha (_o : Hypotheses) : Siegel2.SpecialPointCountabilityAndDensity :=
  Siegel2.special_points_dense
theorem assembly_closing_statement (_o : Hypotheses) : Siegel2.SpecialPointsCountableRigid :=
  Siegel2.special_points_countable_and_degenerate
theorem galois_domain_points_consequence (o : Hypotheses) : Siegel2.GaloisSymplecticActionTransport :=
  Siegel2.GaloisActionOnDomainPoints.galois_symplectic_action_transport (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem grid_zeros_galois_domain (o : Hypotheses) : Siegel2.ArithmeticComputability :=
  Siegel2.CongruenceAndGaloisLifting.arithmetic_computability2 (prelim_auxiliary_hypothesis o) (galois_domain_points_consequence o) (galois_inverse_commutant o)
theorem integral_kernel_lifting (_o : Hypotheses) : Siegel2.IntegralKernelLifting :=
  Siegel2.CongruenceAndGaloisLifting.integral_kernel_lifting_holds
theorem grid_zeros_kernel_consequence (o : Hypotheses) : Siegel2.FieldEmbeddingTransfer :=
  Siegel2.CongruenceAndGaloisLifting.field_embedding_transfer6 (atypical_estimates o) (integral_kernel_lifting o)
theorem auxiliary_scheme_statement (_o : Hypotheses) : Siegel2.LocalFinitenessAndTranslateLifting :=
  Siegel2.local_finiteness_and_translate_lifting2
theorem gradient_stability_holds2 (_o : Hypotheses) : Siegel2.hHost :=
  Siegel2.exists_holomorphic_locus_chart
theorem core_structure_statement (_o : Hypotheses) : Siegel2.hFamily7 :=
  Siegel2.transcendence_derivations
theorem core_preliminary_statement (_o : Hypotheses) : Siegel2.ChartPullbackAndThetaConeImmersion :=
  Siegel2.chart_pullback_and_cone_immersion
theorem dominates_nine_ack_iterates3 (_o : Hypotheses) : Siegel2.DominatesNineAckIterates :=
  Siegel2.coordinates_algebraically_independent
theorem projective_theta_invariance (o : Hypotheses) : Siegel2.ProjectiveThetaImageInvariance :=
  Siegel2.ThetaImageCone.projective_theta_image_invariance (scheme_setting_applied o)
theorem defining_matrix_height_bound5 (o : Hypotheses) : Siegel2.DefiningMatrixHeightBound :=
  Siegel2.AnalyticInputs2.consequence_of_second_aux_index (aux_index_holds o)
theorem primary_structure_input (_o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  Siegel2.F.generic_extension_of_finite_type
theorem primary_structure_derived (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  Siegel2.F.prime_ideal_trdeg_properties (primary_structure_input o)
theorem auxiliary_estimate_input (_o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  Siegel2.F.irreducible_prime_ideal_correspondence
theorem combined_primary_estimate (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  Siegel2.F.dimension_equals_transcendence_degree (primary_structure_derived o) (auxiliary_estimate_input o)
theorem lie_domain_algebraicity2 (o : Hypotheses) : Siegel2.LieDomainAlgebraicityAndIrreducibility :=
  Siegel2.AnalyticInputs2.lie_domain_algebraicity (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (aux_index_holds o) (gradient_stability_holds2 o) (core_structure_statement o) (canonical_form_construction o) (core_preliminary_statement o) (dominates_nine_ack_iterates3 o) (projective_theta_invariance o) (defining_matrix_height_bound5 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o)
theorem theta_translation_level_monotone2 (o : Hypotheses) : Siegel2.ThetaTranslationAndLevelMonotonicity :=
  Siegel2.CongruenceAndGaloisLifting.theta_translation_level_mono2 (prelim_auxiliary_hypothesis o)
theorem galois_domain_points_unit (o : Hypotheses) : Siegel2.ConjugateExistenceAtEveryLevel :=
  Siegel2.GaloisActionOnDomainPoints.conjugate_existence_every_level (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_reduction o)
theorem point_morphisms_holds2 (o : Hypotheses) : Siegel2.PointMorphisms :=
  Siegel2.CongruenceAndGaloisLifting.point_morphisms2 (theta_translation_level_monotone2 o) (galois_domain_points_unit o) (grid_zeros_galois_domain o)
theorem paired_flag_transfer (_o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  Siegel2.F.correspondence_transfer
theorem grid_zeros_galois_consequence (o : Hypotheses) : Siegel2.DiagonalAbsoluteValueEstimates :=
  Siegel2.CongruenceAndGaloisLifting.slotLabels (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (auxiliary_scheme_statement o) (aux_index_holds o) (galois_action_on_domain_points3 o) (theta_translation_level_monotone2 o) (lie_domain_algebraicity2 o) (point_morphisms_holds2 o) (paired_flag_transfer o)
theorem core_preliminary_input (_o : Hypotheses) : Siegel2.GeneralPositionDensity :=
  Siegel2.general_position_density2
theorem transcendence_level_four_fixed (_o : Hypotheses) : Siegel2.LevelFourPeriodicVectorsFixed :=
  Siegel2.AnalyticInputs2.fixed_of_pow_mod_four
theorem transcendence_frame_consequence (o : Hypotheses) : Siegel2.hTwoLeC :=
  Siegel2.AnalyticInputs2.algebraic_integer_galois_of_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (orbit_distance_holds o) (transcendence_level_four_fixed o)
theorem valuative_certificate_holds2 (o : Hypotheses) : Siegel2.ValuativeCertificate :=
  Siegel2.CongruenceAndGaloisLifting.widthFactor (polynomial_perturbation_bounds2 o) (minimal_lie_domain_properties2 o) (grid_zeros_galois_domain o) (transcendence_frame_consequence o) (integral_kernel_lifting o) (grid_zeros_kernel_consequence o)
theorem grid_zeros_main_consequence (o : Hypotheses) : Siegel2.growthStatement :=
  Siegel2.CongruenceAndGaloisLifting.hPowerLower2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (core_preliminary_input o) (aux_index_holds o) (galois_action_on_domain_points3 o) (lie_domain_algebraicity2 o) (point_morphisms_holds2 o) (grid_zeros_galois_consequence o) (valuative_certificate_holds2 o) (paired_flag_transfer o)
theorem grid_zeros_auxiliary_consequence (o : Hypotheses) : Siegel2.ConjugateSubvarietyExistence :=
  Siegel2.CongruenceAndGaloisLifting.hLowerBound6 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (auxiliary_scheme_statement o) (lie_domain_algebraicity2 o) (grid_zeros_galois_domain o) (point_morphisms_holds2 o) (grid_zeros_kernel_consequence o) (grid_zeros_galois_consequence o) (grid_zeros_main_consequence o) (paired_flag_transfer o)
theorem eventual_form_representation4 (o : Hypotheses) : Siegel2.ConjugateSubvarietyRigidity :=
  Siegel2.CongruenceAndGaloisLifting.hC8Le (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (lie_domain_transport_by_iso o) (auxiliary_scheme_statement o) (grid_zeros_galois_domain o) (transcendence_frame_consequence o) (grid_zeros_kernel_consequence o) (grid_zeros_main_consequence o)
theorem inertia_finiteness3 (o : Hypotheses) : Siegel2.InertiaFiniteness :=
  Siegel2.CongruenceAndGaloisLifting.inertia_finiteness4 (atypical_estimates o) (local_uniformization2 o) (galois_inverse_commutant o) (grid_zeros_galois_domain o) (integral_kernel_lifting o)
theorem galois_transport_lie_domains (o : Hypotheses) : Siegel2.GaloisTransportOfLieDomains :=
  Siegel2.CongruenceAndGaloisLifting.final_assembly5 (atypical_assembly o) (analytic_uniformization_main o) (local_uniformization2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (atypical_input_alpha o) (assembly_closing_statement o) (grid_zeros_galois_domain o) (grid_zeros_kernel_consequence o) (grid_zeros_auxiliary_consequence o) (eventual_form_representation4 o) (inertia_finiteness3 o)
theorem dyadic_theta_frame2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.Frame :=
  ⟨(coeff_norm_holds o), (prelim_auxiliary_hypothesis o), (atypical_estimates o), (local_uniformization2 o), (polynomial_perturbation_bounds2 o), (stabilizer_finiteness o), (subalgebra_gradient_models2 o), (galois_twist_scalars o), (energy_valuation_bounds2 o), (minimal_lie_domain_properties2 o), (block_lie_products o), (lie_domain_transport_by_iso o), (prelim_scaling_input o), (prelim_reduction_hypothesis o), (reduced_metric_complex_bounds o), (prelim_reduction_input o), (orbit_distance_holds o), (quadratic_projection_bound2 o), (atypical_branch o), (preliminary_consequence_input o), (atypical_reduction o), (galois_inverse_commutant o), (galois_action_on_domain_points3 o), (galois_transport_lie_domains o)⟩
theorem uniform_height_base_statement (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FinalTheoremReduction :=
  Siegel2.uniformHeightOrSubspace.height_bound4
theorem general_field_level_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FrobeniusCharacterization :=
  Siegel2.Relations2.general_level_bound_of_input (core_auxiliary_statement o)
theorem uniform_kernel_level_bound2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformKernelLevelBound :=
  (Siegel2.ThetaAndLieBounds.uniform_bounds_of_frame (dyadic_theta_frame2 o)).1
theorem scheme_setting_uniform_height (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThetaRatioHeightBound :=
  Siegel2.Relations2.uniform_height_bound
theorem uniform_height_reduction_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound :=
  Siegel2.ValuationGaloisDescent.evalRight
theorem base_frame_input (_o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  Siegel2.F.complex_extensions_and_independence
theorem effective_conductor_inertia_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  Siegel2.ValuationGaloisDescent.x_of_ground_relation_and_m (base_frame_input o)
theorem jacobian_transfer_statement (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MainStepReduction2 :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.height_gap_alternative_of_bounds
theorem uniform_height_jacobian_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AuxReduction :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.final_assembly4
theorem frobenius_filtration_atom_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.main2
theorem frobenius_filtration_every_atom (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.AuxiliaryElementExists :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.horizontalPoints
theorem atom_star (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.star
theorem frobenius_degree_input (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hMulBound6 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound
theorem uniform_height_atom_star_relation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators :=
  Siegel2.uniformHeightOrSubspace.I.rel (frobenius_degree_input o) (atom_star o)
theorem uniform_height_atom_relation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TypePreservedUnderSpecialization :=
  Siegel2.uniformHeightOrSubspace.I.relation_transfer (uniform_height_atom_star_relation o)
theorem uniform_height_specialization (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.MainReduction10 :=
  Siegel2.uniformHeightOrSubspace.level_bound
theorem lattice_index_bound2 (o : Hypotheses) : Siegel2.LatticeIndexBound :=
  Siegel2.lattice_index_bound (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o)
theorem analytic_uniformization_assembled (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointRepresentationExists :=
  analytic_uniformization_series o (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (meet_distance_bound o)
theorem recursive_bound_spec_holds (o : Hypotheses) : Siegel2.AnalyticUniformization.recursive_bound_spec :=
  analytic_uniformization_homogeneity o (analytic_uniformization_base3 o)
theorem analytic_uniformization_lie_consequence (o : Hypotheses) : Siegel2.AnalyticUniformization.CoverIsCoveringMap :=
  uniformization_holomorphy_fact o (analytic_uniformization_lie_base o)
theorem analytic_uniformization_composite (o : Hypotheses) : Siegel2.AnalyticUniformization.AnalyticLiftingUpperHalfPlane :=
  analytic_uniformization_holomorphy o (analytic_uniformization_lie_base o) (analytic_uniformization_lie_consequence o)
theorem logarithmic_derivative_valuation (_o : Hypotheses) : Siegel2.AnalyticUniformization.MatrixInvDetDerivative :=
  Siegel2.AnalyticUniformization.matrix_inv_det_deriv_holds
theorem uniformization_adjoint_pairs2 (o : Hypotheses) : Siegel2.AnalyticUniformization.AdjointPairs :=
  analytic_uniformization_weight o (lie_analytic_base o) (logarithmic_derivative_valuation o) (analytic_uniformization_index o)
theorem analytic_uniformization_cover_assembly (o : Hypotheses) : Siegel2.AnalyticUniformization.LogGramDetSubharmonicity :=
  analytic_uniformization_cover o (lie_analytic_base o) (uniformization_jacobian_cube o) (uniformization_adjoint_pairs2 o)
theorem analytic_uniformization_tower (o : Hypotheses) : Siegel2.AnalyticUniformization.OperatorAnticommutators :=
  uniformization_rank_fact o (analytic_uniformization_coset o)
theorem product_expansion_norm_bounds (o : Hypotheses) : Siegel2.AnalyticUniformization.ProductExpansionNormBounds :=
  analytic_uniformization_reduction o (uniformization_finiteness_fact o)
theorem analytic_uniformization_combined (o : Hypotheses) : Siegel2.AnalyticUniformization.HeightLogBoundNearCusp :=
  analytic_uniformization_assembly o (analytic_uniformization_lie_base o) (analytic_uniformization_composite o) (product_expansion_norm_bounds o)
theorem analytic_uniformization_recursion (o : Hypotheses) : Siegel2.AnalyticUniformization.SubharmonicConstancy :=
  analytic_uniformization_recursion_input o (recursive_bound_spec_holds o) (analytic_uniformization_tower o) (analytic_uniformization_combined o)
theorem clifford_sums_estimate (o : Hypotheses) : Siegel2.AnalyticUniformization.LatticeSpanProperty :=
  analytic_uniformization_lemma2 o (uniformization_jacobian_cube o) (analytic_uniformization_coefficients o) (analytic_uniformization_cover_assembly o) (analytic_uniformization_recursion o) (uniformization_cocycle_fact o) (analytic_uniformization_model o)
theorem uniform_height_preliminary_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.FinitenessStatement2 :=
  Siegel2.uniformHeightOrSubspace.main_statement_of_analytic_inputs (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (lattice_index_bound2 o) (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (analytic_uniformization_assembled o) (analytic_uniformization_base3 o) (recursive_bound_spec_holds o) (analytic_uniformization_lie_consequence o) (analytic_uniformization_composite o) (clifford_sums_estimate o) (canonical_height_bound_for_induced_hom o) (uniformization_density_fact o)
theorem box_aux_index_ext (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.ext
theorem uniform_height_block_diagonal (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BlockDiagonalSymplecticEmbedding :=
  Siegel2.IsKeyConsistent.blockDiag_package
theorem doubling_compatibility_assembly2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductReduction :=
  Siegel2.IsKeyConsistent.doubling_compatibility_assembly
theorem uniform_height_doubling (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SiegelProductProjections :=
  doubling_compatibility_assembly2 o (coeff_norm_holds o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (uniform_height_block_diagonal o)
theorem model_pair_construction_holds2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ModelPairConstruction :=
  Siegel2.IsKeyConsistent.model_pair_construction_holds
theorem uniform_height_model_pair (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedModelPairsExist :=
  model_pair_construction_holds2 o (lambda_bounds_hold o) (uniform_height_block_diagonal o) (uniform_height_doubling o)
theorem height_bridge_frame_statement (o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  Siegel2.F.complex_automorphism_toolkit (base_frame_input o)
theorem key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  Siegel2.IsKeyConsistent.galois_fixed_locus_defined_over (height_bridge_frame_statement o)
theorem ten_pow_eight_le_T_holds (o : Hypotheses) : Siegel2.ThetaGaloisTransportAndAlgebraicity :=
  Siegel2.AnalyticInputs2.main_bound_of_component_statements (assembly_closing_statement o) (theta_translation_level_monotone2 o) (inertia_finiteness3 o) (height_bridge_frame_statement o)
theorem uniform_height_key_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThetaEquations :=
  Siegel2.IsKeyConsistent.theta_bound_of_descent (key_consistency o) (ten_pow_eight_le_T_holds o)
theorem mul_s2_condition (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16
theorem atom_filtration (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound
theorem additional_joint_input_proof2 (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  Siegel2.FrobeniusProjectiveFiltration.everyAtom.additional_joint_input_proof
theorem paired_row_product_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningMatrices :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.frameEquations (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)
theorem global_sections_projective_height (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.projective_height_properties
theorem paired_row_sections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.exists_finite_valuation_conditions (global_sections_projective_height o)
theorem uniform_height_index_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PeriodRepresentationOfChartBounds :=
  Siegel2.uniformHeightOrSubspace.I.cast_val_of_dvd (prelim_auxiliary_hypothesis o) (aux_index_holds o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (lie_analytic_dvd_input o) (lie_analytic_divisibility o) (level_four_periodic_vectors_fixed2 o) (conjugation_estimates_hold o) (frobenius_degree_input o) (box_aux_index_ext o) (uniform_height_block_diagonal o) (uniform_height_doubling o) (uniform_height_model_pair o) (uniform_height_key_assembly o) (uniform_height_atom_star_relation o) (paired_row_product_bound o) (paired_row_sections o)
theorem two_le_shift (o : Hypotheses) : Siegel2.ThetaAndLieBounds.hTwoLeShift :=
  Siegel2.ThetaAndLieBounds.hComp11 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o)
theorem galois_enclosure_with_lifts (_o : Hypotheses) : ThetaMatrixArithmetic.PointMorphisms :=
  ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds (galois_enclosure_with_lifts o)
theorem dyadic_uniformizer_order_bounds (o : Hypotheses) : Siegel2.ThetaAndLieBounds.IntegerRelationBound :=
  Siegel2.ThetaAndLieBounds.hSizeBound9 (reduced_metric_complex_bounds o) (binary_field o)
theorem source_three_bounds2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.sourceThreeBounds :=
  Siegel2.uniformHeightOrSubspace.R.admissible_of_index (prelim_auxiliary_hypothesis o) (frobenius_degree_input o) (atom_filtration o) (two_le_shift o) (dyadic_uniformizer_order_bounds o)
theorem uniform_height_key_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AdaptedProfileScheme :=
  Siegel2.IsKeyConsistent.theta_quartic_relation_holds
theorem uniform_height_reduction_relation (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedGeneratorsOfTorsionField :=
  Siegel2.uniformHeightOrSubspace.R.hsu (uniform_height_key_input o)
theorem uniform_height_projection_uniformization (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.jacobianIdentity :=
  Siegel2.IsKeyConsistent.projection_of_uniformization (analytic_uniformization_conjugation o)
theorem uniform_height_model_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.HomogeneousHeightComparison :=
  Siegel2.uniformHeightOrSubspace.encodedChartWitness.homogeneousHeight_holds (analytic_uniformization_height_input o) (uniformization_jacobian_cube o) (uniform_height_projection_uniformization o) (uniform_height_key_input o) (box_aux_index_ext o)
theorem exponential_decay_from_grid_zeros (_o : Hypotheses) : Siegel2.F.hMulBound6 :=
  Siegel2.F.defining_ideal_field_descent
theorem uniform_height_galois_charts (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedThetaActionMatrices :=
  Siegel2.FrobeniusInputs.bounded_theta_action_matrices (aux_index_holds o) (galois_action_on_domain_points3 o) (theta_translation_level_monotone2 o)
theorem bounded_projector_realization4 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedProjectorRealization :=
  Siegel2.uniformHeightOrSubspace.encodedChartWitness.final_statement_of_inputs (scheme_setting_applied o) (exponential_decay_from_grid_zeros o) (uniformization_jacobian_cube o) (uniform_height_projection_uniformization o) (uniform_height_galois_charts o) (prelim_auxiliary_hypothesis o)
theorem rescale_unit (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.rescaleUnit
theorem joint_index_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  Siegel2.uniformHeightOrSubspace.I.exists_growth_exponent
theorem joint_rescale_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  Siegel2.uniformHeightOrSubspace.I.exists_generic_valuation_point
theorem local_charts_cover_places2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GaloisConjugationStatement :=
  Siegel2.IsKeyConsistent.local_charts_cover_places (prelim_auxiliary_hypothesis o) (galois_action_on_domain_points3 o)
theorem uniform_height_charts_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDegreeAlgebraicRelations :=
  Siegel2.FrobeniusInputs.exists_theta_constant_bound (local_charts_cover_places2 o) (base_frame_input o) (theta_translation_level_monotone2 o)
theorem uniform_height_key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AuxiliaryVanishing :=
  Siegel2.IsKeyConsistent.galois_fixed_theta_assembly (local_charts_cover_places2 o) (uniform_height_key_input o) (uniform_height_reduction_relation o) (base_frame_input o)
theorem uniform_height_relation_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ModularDerivationStatement :=
  Siegel2.uniformHeightOrSubspace.R.modularDerivation_holds (uniform_height_key_input o) (uniform_height_projection_uniformization o)
theorem key_consistency_statement (o : Hypotheses) : Siegel2.growthProp :=
  Siegel2.reduced_level_structure_exists (prelim_auxiliary_hypothesis o) (reduced_metric_complex_bounds o) (aux_index_holds o)
theorem uniform_height_ultralimit_filtration (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TaggedLimitProperty :=
  Siegel2.uniformHeightOrSubspace.R.ultralimitFiltration (prelim_auxiliary_hypothesis o) (uniform_height_key_input o) (uniform_height_projection_uniformization o) (key_consistency_statement o) (joint_index_input o) (uniform_height_relation_input o)
theorem uniform_height_basic (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IndexBoundStatement :=
  Siegel2.uniformHeightOrSubspace.left_common_of_level_four_rigidity
theorem rounded_average (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.exists_rounded_average (uniform_height_basic o)
theorem joint_rounding_input (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  Siegel2.uniformHeightOrSubspace.I.union_density_of_piece_bounds
theorem coordinate_denominator_bound2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CoordinateDenominatorBound :=
  Siegel2.uniformHeightOrSubspace.I.sum_product_of_injective_placement
theorem uniform_height_reduction (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.thetaRigidity :=
  Siegel2.ValuationGaloisDescent.theta_congruence_up_to_sign (uniform_height_key_input o)
theorem uniform_height_relation_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnipotentMonodromyCongruence :=
  Siegel2.uniformHeightOrSubspace.R.theta_matrix_congruence_shift (coeff_norm_holds o) (prelim_auxiliary_hypothesis o)
theorem uniform_height_joint_index (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.LocalStructure3 :=
  Siegel2.uniformHeightOrSubspace.R.main_step (prelim_auxiliary_hypothesis o) (uniform_height_projection_uniformization o) (joint_index_input o) (uniform_height_relation_input o) (uniform_height_galois_charts o) (uniform_height_reduction o) (uniform_height_relation_bound o)
theorem canonical_heights_of_uniform_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CanonicalHeights2 :=
  uniform_height_specialization o (uniform_height_preliminary_bound o) (uniform_height_index_assembly o) (source_three_bounds2 o) (uniform_height_reduction_relation o) (uniform_height_model_assembly o) (bounded_projector_realization4 o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (uniform_height_charts_consequence o) (uniform_height_key_consistency o) (uniform_height_relation_input o) (uniform_height_ultralimit_filtration o) (rounded_average o) (joint_rounding_input o) (uniform_height_galois_charts o) (coordinate_denominator_bound2 o) (uniform_height_joint_index o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (recursive_bound_spec_holds o)
theorem frobenius_filtration_statement (_o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.uniformApprox :=
  Siegel2.FrobeniusProjectiveFiltration.integral_multiplier_exists
theorem uniform_height_frobenius_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.RelationTransferToFunctionField :=
  Siegel2.ValuationGaloisDescent.exists_finite_extension2 (uniform_height_reduction_relation o) (uniform_height_charts_consequence o) (frobenius_filtration_statement o) (uniform_height_key_input o)
theorem frobenius_relation_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  Siegel2.ValuationGaloisDescent.local_hull_descent_theorem (frobenius_filtration_statement o)
theorem frobenius_atom_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  ((((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).2).1 (atom_filtration o) (frobenius_degree_input o)
theorem uniform_height_inertia_component (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound :=
  (((((Siegel2.ValuationGaloisDescent.all).2).2).2).2).1 (base_frame_input o)
theorem primitive_specializations_definable2 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedExistenceStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.paired_common_condition_proof
theorem uniform_height_frobenius_jacobian (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SchemeClassFromZeroBound :=
  uniform_height_jacobian_input o (frobenius_filtration_atom_input o) (frobenius_filtration_every_atom o) (atom_star o) (uniform_height_atom_relation o) (canonical_heights_of_uniform_bound o) (uniform_height_reduction_relation o) (uniform_height_charts_consequence o) (uniform_height_frobenius_assembly o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (uniform_height_inertia_component o) (primitive_specializations_definable2 o)
theorem isometry_congruent_identity_mod_four (_o : Hypotheses) : ThetaMatrixArithmetic.hFirstFamily :=
  ThetaMatrixArithmetic.hAtZero3
theorem dyadic_theta_distance (o : Hypotheses) : Siegel2.ThetaAndLieBounds.HodgeDecomposition :=
  Siegel2.ThetaAndLieBounds.complex_rho_grade_two_blocks (coeff_norm_holds o) (galois_inverse_commutant o) (isometry_congruent_identity_mod_four o)
theorem d_one_le_d (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaHolomorphicAtIdentity :=
  Siegel2.ThetaAndLieBounds.dist2 (coeff_norm_holds o)
theorem theta_standard_rational2 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational :=
  Siegel2.ThetaAndLieBounds.theta_standard_rational (coeff_norm_holds o) (atypical_branch o) (d_one_le_d o)
theorem dyadic_theta_dependence_bound3 (o : Hypotheses) : Siegel2.ThetaAndLieBounds.ValuationFieldModels :=
  Siegel2.ThetaAndLieBounds.hComp10 (minimal_lie_domain_properties2 o) (galois_transport_lie_domains o) (theta_standard_rational2 o)
theorem dyadic_theta_transfer (o : Hypotheses) : Siegel2.ThetaAndLieBounds.PeriodMatrixStructure :=
  Siegel2.ThetaAndLieBounds.T.hDoubleG (coeff_norm_holds o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o)
theorem uniform_height_chart_data (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.orbitTransitivityUpToScale :=
  Siegel2.FrobeniusInputs.orbit_transitivity_of_common_extension (coeff_norm_holds o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (block_lie_products o) (grid_zeros_galois_domain o) (dyadic_theta_distance o) (dyadic_theta_dependence_bound3 o) (dyadic_theta_transfer o)
theorem uniform_height_chart_galois (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InertiaRelationAtAlgebraicPoint :=
  Siegel2.FrobeniusInputs.theta_galois_conclusion (local_charts_cover_places2 o) (uniform_height_chart_data o) (grid_zeros_galois_domain o) (galois_action_on_domain_points3 o) (uniform_height_key_input o)
theorem uniform_height_chart_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.RamifiedDigitRelation :=
  Siegel2.FrobeniusInputs.frobenius_main_assembly (local_charts_cover_places2 o) (uniform_height_chart_data o) (base_frame_input o) (uniform_height_key_input o)
theorem integral_conjugate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  Siegel2.ValuationGaloisDescent.exists_integral_conjugate (base_frame_input o)
theorem bounded_common_field_extension3 (_o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension :=
  ((((Siegel2.ValuationGaloisDescent.all).2).2).2).1
theorem integral_scaling_height_bound4 (_o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  ThetaMatrixArithmetic.exists_integral_scaling_height_bound
theorem bounded_field_extension_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  Siegel2.uniformHeightOrSubspace.AnalyticRigidity.bounded_field_extension_holds (integral_scaling_height_bound4 o)
theorem uniform_height_jacobian_assembly (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound2 :=
  jacobian_transfer_statement o (uniform_height_frobenius_jacobian o) (uniform_height_chart_galois o) (uniform_height_chart_assembly o) (integral_conjugate o) (bounded_common_field_extension3 o) (bounded_field_extension_statement o) (ten_pow_eight_le_T_holds o) (polynomial_perturbation_bounds2 o) (uniform_height_key_input o)
theorem dyadic_theta_uniform_height (o : Hypotheses) : Siegel2.ThetaAndLieBounds.uniformHeightOrSubspace :=
  uniform_height_base_statement o (general_field_level_bound o) (atypical_reduction o) (uniform_kernel_level_bound2 o) (scheme_setting_uniform_height o) (uniform_height_reduction_input o) (effective_conductor_inertia_bound o) (uniform_height_jacobian_assembly o) (integral_scaling_height_bound4 o) (minimal_lie_domain_properties2 o)
theorem main_theorem9 (o : Hypotheses) : Siegel2.torsionLevelFromThreeBounds :=
  ((Siegel2.ThetaAndLieBounds.uniform_bounds_of_frame (dyadic_theta_frame2 o)).2).2 (dyadic_theta_uniform_height o)
theorem lie_algebraic_input (o : Hypotheses) : Siegel2.LevelThreeSpecialSetDescription :=
  Siegel2.AnalyticInputs2.level_three_special_set_description2 (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (aux_index_holds o) (lie_domain_algebraicity2 o)
theorem base_axiom_input (_o : Hypotheses) : Siegel2.FiniteCompatibleSubspacesAtLevel :=
  Siegel2.finite_special_subalgebras_bounded_level
theorem frame_product_expansion_norm_bounds (_o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  Siegel2.F.field_of_definition_properties
theorem galois_height_input (o : Hypotheses) : Siegel2.ThetaSpecialSetSpecification :=
  Siegel2.AnalyticInputs2.theta_special_set_specification (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (atypical_input_alpha o) (base_axiom_input o) (aux_index_holds o) (lie_domain_algebraicity2 o) (frame_product_expansion_norm_bounds o) (galois_transport_lie_domains o) (ten_pow_eight_le_T_holds o) (lie_algebraic_input o)
theorem base_lemma_input (_o : Hypotheses) : Siegel2.TorsionCriterion :=
  Siegel2.projection_characterizes_domain
theorem theta_height_parallelogram_bounds4 (_o : Hypotheses) : Siegel2.F.hNPos4 :=
  Siegel2.F.noetherian_dimension_theory
theorem transcendence_setup (_o : Hypotheses) : Siegel2.existsUnitJacobianMinor :=
  Siegel2.AnalyticInputs2.polynomial_relations_of_derivations
theorem holomorphic_transcendence_degree_rules (_o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  Siegel2.AnalyticInputs2.holomorphic_trdeg_rules
theorem transcendence_bound_from_tangent_kernel2 (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  Siegel2.AnalyticInputs2.tangent_kernel_trdeg_bound (transcendence_setup o) (holomorphic_transcendence_degree_rules o)
theorem height_size_prelim (o : Hypotheses) : Siegel2.SliceAndProjectionIdentities :=
  Siegel2.AnalyticInputs2.slice_and_projection_identities (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (block_lie_products o)
theorem height_size_comparisons3 (o : Hypotheses) : Siegel2.HeightSizeComparisons :=
  Siegel2.AnalyticInputs2.modular_relation_of_countable_zeros (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (transcendence_bound_from_tangent_kernel2 o) (holomorphic_transcendence_degree_rules o) (height_size_prelim o)
theorem defining_height_consequence (o : Hypotheses) : Siegel2.hMulLe17 :=
  Siegel2.AnalyticInputs2.algebraic_size_bounds2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (aux_index_holds o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity2 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (theta_height_parallelogram_bounds4 o) (lie_algebraic_input o) (height_size_comparisons3 o)
theorem shift_algebraic_input (o : Hypotheses) : Siegel2.hBetaLe5 :=
  Siegel2.AnalyticInputs2.torsion_values_of_inputs2 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (aux_index_holds o) (paired_flag_transfer o) (lie_algebraic_input o)
theorem valuation_matrix_bounds4 (o : Hypotheses) : Siegel2.ValuationMatrixBounds :=
  Siegel2.AnalyticInputs2.bounded_projection_tensor_assembly (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (base_lemma_input o) (quadratic_projection_bound2 o) (aux_index_holds o) (lie_algebraic_input o) (defining_height_consequence o) (shift_algebraic_input o)
theorem frame_base_statement (o : Hypotheses) : Siegel2.F.GenericPointOverCountable :=
  Siegel2.F.generic_point_of_domain_automorphisms (base_frame_input o)
theorem binary_polynomial_input (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  Siegel2.F.generic_point_existence (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (exponential_decay_from_grid_zeros o) (frame_base_statement o)
theorem dyadic_theta_dependence4 (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  Siegel2.F.special_conjugation_invariance (theta_height_parallelogram_bounds4 o) (paired_flag_transfer o) (combined_primary_estimate o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o)
theorem height_bridge_discriminant_input (o : Hypotheses) : Siegel2.F.BoundedDegreeSpecialization :=
  Siegel2.F.specialize_to_bounded_degree (primary_structure_input o)
theorem dyadic_dependence_extension2 (o : Hypotheses) : Siegel2.F.hProductNonneg2 :=
  Siegel2.F.special_extends_to_finite_fields (height_bridge_discriminant_input o) (auxiliary_estimate_input o) (frame_product_expansion_norm_bounds o) (exponential_decay_from_grid_zeros o) (binary_polynomial_input o) (dyadic_theta_dependence4 o)
theorem height_bridge_flag_consequence (o : Hypotheses) : Siegel2.F.hFirstProduct2 :=
  Siegel2.F.special_algebraic_points_finite (height_bridge_frame_statement o) (dyadic_theta_dependence4 o)
theorem unramified_discriminant2 (o : Hypotheses) : Siegel2.F.hRate2 :=
  Siegel2.F.countable_algClosed_specialization (theta_height_parallelogram_bounds4 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (binary_polynomial_input o) (dyadic_theta_dependence4 o)
theorem height_bridge_main_estimate (o : Hypotheses) : Siegel2.F.OptimalFinitenessFromBounds :=
  Siegel2.F.main_finiteness_assembly (base_frame_input o) (height_bridge_frame_statement o) (theta_height_parallelogram_bounds4 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o) (dyadic_theta_dependence4 o) (dyadic_dependence_extension2 o) (height_bridge_flag_consequence o) (unramified_discriminant2 o)
theorem approximate_quadratic_form_principle2 (o : Hypotheses) : Siegel2.F.ApproximateQuadraticFormPrinciple :=
  Siegel2.F.special_defect_principle (theta_height_parallelogram_bounds4 o)
theorem height_bridge_theta_consequence (o : Hypotheses) : Siegel2.F.QuotientByGroupTransfer :=
  Siegel2.F.invariant_closed_structure_transfer (theta_height_parallelogram_bounds4 o)
theorem core_frame_statement (_o : Hypotheses) : Siegel2.ReductionTheoryFacts :=
  Siegel2.siegel_translation_and_compactness
theorem theta_bound_above_imaginary_floor (_o : Hypotheses) : Siegel2.ThetaBoundAboveImaginaryFloor :=
  Siegel2.AnalyticInputs2.theta_norm_uniform_bound
theorem derived_analytic_input (o : Hypotheses) : Siegel2.ModularAndThetaFormPowerComparison :=
  Siegel2.AnalyticInputs2.modular_theta_power_comparison (prelim_auxiliary_hypothesis o) (core_frame_statement o) (aux_index_holds o) (theta_bound_above_imaginary_floor o)
theorem theta_invariance_input (o : Hypotheses) : Siegel2.BoundedThetaFormZeroLocusClosed :=
  Siegel2.AnalyticInputs2.bounded_theta_form_zero_locus_closed (coeff_norm_holds o) (block_lie_products o) (aux_index_holds o) (projective_theta_invariance o)
theorem prelim_consequence (o : Hypotheses) : Siegel2.integralFractionGeneratorBounds :=
  Siegel2.AnalyticInputs2.reduction_of_hypotheses (prelim_auxiliary_hypothesis o)
theorem assembled_analytic_input (o : Hypotheses) : Siegel2.ModularClosedIffThetaClosedSaturated :=
  Siegel2.AnalyticInputs2.theta_locus_closedness_assembly (prelim_auxiliary_hypothesis o) (aux_index_holds o) (frame_product_expansion_norm_bounds o) (derived_analytic_input o) (theta_invariance_input o) (prelim_consequence o)
theorem transcendence_core_assembly (o : Hypotheses) : Siegel2.FinitenessTransferToModularForms :=
  Siegel2.AnalyticInputs2.finiteness_transfer_to_modular_forms (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (block_lie_products o) (aux_index_holds o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity2 o) (combined_primary_estimate o) (theta_height_parallelogram_bounds4 o) (approximate_quadratic_form_principle2 o) (height_bridge_theta_consequence o) (lie_algebraic_input o) (assembled_analytic_input o)
theorem zilber_pink_of_inputs (o : Hypotheses) : Siegel2.ZilberPink2 :=
  Siegel2.eq_top_of_base_and_generator_mem (preliminary_consequence_input o) (atypical_assembly o) (atypical_reduction o) (analytic_uniformization_holds o) (count_consequence o) (main_theorem9 o) (defining_matrix_height_bound5 o) (lie_algebraic_input o) (galois_height_input o) (valuation_matrix_bounds4 o) (dyadic_theta_dependence4 o) (height_bridge_main_estimate o) (transcendence_core_assembly o)

theorem importedMixedShimuraZilberPink : Siegel2.ZilberPink2 := zilber_pink_of_inputs ⟨⟩

end ZilberPinkAssembly3
