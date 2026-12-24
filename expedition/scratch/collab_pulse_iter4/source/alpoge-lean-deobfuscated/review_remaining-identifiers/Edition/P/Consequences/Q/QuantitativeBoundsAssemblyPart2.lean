/- Reading edition
Assembles growth closure, integral basis, trace dual and further component results into
the quantitative integral point and Thue-type bound statements for a five-fold lifted
growth function.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueAssembly
public import P.Consequences.L.LocalBoundsPipelineStatements
public import P.Consequences.I.IteratedDerivativeComplexityBounds
public import P.Consequences.T.TriangularDerivativesAndPointSelection
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements
public import P.Consequences.B.BasisHeightBoundStatements
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.S.SpecializationPipelineStatements
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.C.CurveBoundMonotonicityAndAssembly
public import P.Consequences.L.LiftedCurveBoundAssembly
public import P.Consequences.C.CombinedLocalHeightEstimates
public import P.Consequences.G.GenusBoundFromModelDegree
public import P.Consequences.T.TriangularAuxiliaryPolynomialSystem
public import P.Consequences.B.BoundedAuxiliaryCurveFunctionFamily
public import P.Consequences.B.BoundedSpanningSetsForPoleSpaces
public import P.Consequences.P.PointSelectionAndModelHeightReduction
public import P.Consequences.P.PrimitiveCurveModelsAndFiberBounds
public import P.Consequences.V.ValuationSeparationAndCurvePointFibers
public import P.Consequences.I.IntegerPolynomialDegreeAndNormBounds
public import P.Consequences.A.AsymptoticRestrictionClosureBounds
public import P.Consequences.H.HankelDeterminantPadeApproximation
public import P.Consequences.W.WeightedPolynomialAsymptoticRestrictions
public import P.Consequences.H.HankelBoundsFromRationalApproximation
public import P.Consequences.T.TruncatedExponentialKernelElimination
public import P.Consequences.W.WeightedResultantEliminationBounds
public import P.Consequences.J.JointEvaluationOnIndependentCopies
public import P.Consequences.P.PrimitiveCurveModelDegreeBounds
public import P.Consequences.C.CurveFunctionArithmeticAndValueBounds
public import P.Consequences.D.DiscriminantAndNorthcottBounds
public import P.Consequences.A.AlgebraicPowerSeriesGrowthBounds
public import P.Consequences.S.SpecializedFormsCommonZeroAssembly
public import P.Consequences.D.DualBasisDerivativeValuesAtPoints
public import P.Consequences.I.IteratedGrowthBoundAssemblyPart2
public import P.Consequences.P.PolynomialRelationsForEvaluationRatios
public import P.Consequences.L.LargeHeightPointCountAssembly
public import P.Consequences.N.NearMinimalModelHeightAndGrowthBounds
public import P.Consequences.E.ExplicitGrowthBoundForCurvePoints
public import P.Consequences.G.GrowthLiftModelBounds
public import P.Consequences.T.TranscendenceDegreeOneDifferentials
public import P.Consequences.L.LocalDerivationsAndTripleProductSpans
public import P.Consequences.T.TwoChartDifferentialAndWronskianExpansions
public import P.Consequences.S.SmallHeightLinearSolutionsPart2
public import P.Consequences.T.TwoChartDerivationCoordinateBounds
public import P.Consequences.L.LocalBoundsFromMultiplicationTables
public import P.Consequences.C.CurveBoundsFromGrowthLift
public import P.Consequences.R.RigidityOfBasisMultiplicationRelations
public import P.Consequences.T.TraceDualAdjugateFormula
public import P.Consequences.P.PolynomialMatrixDeterminantHeights
public import P.Consequences.P.PolynomialProductCoefficientHeights
public import P.Consequences.M.MultiplicationTableDerivationBounds
public import P.Consequences.T.TraceDualCoordinateComplexityBounds
public import P.Consequences.I.InverseParameterLatticeBasis
public import P.Consequences.S.ShiftedReciprocalCurveModel
public import P.Consequences.M.MonicModelDiscriminantBoundsPart2
public import P.Consequences.R.RamificationAndLocalDerivations
public import P.Consequences.V.ValuativePoleRemovalByDerivation
public import P.Consequences.D.DiscriminantReductionAndLinearOperators
public import P.Consequences.D.DegreeAndHeightBoundsForPoleRemoval
public import P.Consequences.W.WeightedLatticeBasisReplacement
public import P.Consequences.T.TraceDualBasisPolynomialBounds
public import P.Consequences.A.AsymptoticRestrictionPullback
public import P.Consequences.H.HankelCoefficientExtensionInvariance
public import P.Consequences.M.MixedDerivativeRestrictionBounds
public import P.Consequences.K.KernelMatrixEntryRepresentation
public import P.Consequences.I.InterpolatedDerivativeSpecialization
public import P.Consequences.T.TruncatedSeriesLocalBounds
public import P.Consequences.S.SpecializedLogDerivativeDeterminant
public import P.Consequences.W.WronskianLocalBoundTransfer
public import P.Consequences.H.HeightOfBoundedPolynomialEvaluation
public import P.Consequences.S.SimultaneousNonvanishingPointSelection
public import P.Consequences.F.FinitePlaceLogSumForPositiveIntegers
public import P.Consequences.O.OrderedFamiliesForPartialDerivations
public import P.Consequences.A.AbsoluteValueAsymptoticRestrictions
public import P.Consequences.B.BoundedCoordinateRatioSpecialization
public import P.Consequences.D.DegreeAndHeightBoundsForPointCovers
public import P.Consequences.Z.ZeroTranslationOfSpecializedForms
public import P.Consequences.W.WeightedRestrictionBoundsForPowers
public import P.Consequences.L.LocalEstimatesFromDerivativeRatios
public import P.Consequences.F.FactorialControlOfInverseAbsoluteValues
public import P.Consequences.N.NormalizedEvaluationValueFormula
public import P.Consequences.P.PurePowerCoefficientsOfSubstitutedForms
public import P.Consequences.S.SpecializationBoundsFromFunctionArithmetic
public import P.Consequences.R.ResultantBoundsForCurveFunctionInverses
public import P.Consequences.I.IteratedDerivativeSizeReduction
public import P.Consequences.N.NonvanishingAlgebraicSpecialization
public import P.Consequences.B.BoundedBasisCoordinatesOnTwoCharts
public import P.Consequences.C.CurveCorollaryFromAuxiliaryBounds
public import P.Consequences.G.GrowthIterateBookkeeping
public import P.Consequences.S.SmoothBasisFromModelBounds
public import P.Consequences.C.CurveRestrictionGrowthAssembly
public import P.Consequences.G.GrowthAndHeightEstimateAssembly
public import P.Consequences.T.TwoChartIntegralBasisConstruction
public import P.Consequences.T.TraceDualityByClearingDenominators
public import P.Consequences.T.TwoChartRegularTraceDualBasis
public import P.Consequences.R.RegularDifferentialsFromTraceDuality
public import P.Consequences.D.DifferentialModelBoundedness
public import P.Consequences.C.CurveBaseChangeWithDerivationExtension
public import P.Consequences.I.IndependentCopyEvaluationDeterminant
public import P.Consequences.W.WronskiansAndEvaluationCoordinates
public import P.Consequences.C.CurveModelSpecializationDichotomyProof
public import P.Consequences.P.PeriodRepresentationAssembly
public import P.Consequences.B.BirationalSpecializationReduction
public import P.Consequences.I.IndependentCurveCopiesConstruction
public import P.Consequences.C.CurveCopiesEmbeddingConstruction
public import P.Consequences.N.NumberFieldHeightFactsForCurves
public import P.Consequences.L.LocalTaylorMapsAndKernelRegularity
public import P.Consequences.K.KernelMatricesOnSpecializedFibers
public import P.Consequences.L.LocalExpansionsAndPrincipalPartExtraction
public import P.Consequences.P.PolynomialDerivationsAndMatrixSeries
public import P.Consequences.D.DirectionalTaylorAndHankelDeterminants
public import P.Consequences.C.CorrectedKernelPrincipalParts
public import P.Consequences.L.LocalRegularityOfTwistedExponentials
public import P.Consequences.T.TwistedExponentialDeterminantIdentity
public import P.Consequences.C.CoefficientwiseDerivationsOnMvPolynomials
public import P.Arithmetic.G.GenusSpecializationAssembly
public import P.Arithmetic.C.CurveForwardStepFromSpecialization
public import P.Consequences.D.DeterminantDerivativeViaDualNumbers
public import P.Arithmetic.W.WeightedMixedDifferenceEstimate
public import P.Arithmetic.W.WeightedPositiveDifferenceEstimate
public import P.Arithmetic.L.LocalLogDerivativeMaxima
public import P.Arithmetic.W.WeightedZeroSumLowerBound
public import P.Arithmetic.N.NonarchimedeanDeterminantEstimate
public import P.Arithmetic.N.NumberFieldLogProductFormula
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.A.AlgebraicLogDerivativeControl
public import P.Vojta.S.SimpleRootLogDerivativeEstimate
public import P.Vojta.S.SeparatedRootCoefficientEstimates
public import P.Vojta.C.CriticalPointAtNearestRootDistance

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

theorem quantitative_bounds_of_pipeline : QuantitativeIntegralAndThueBounds := by
  have hArithmetic4 : GrowthClosureProperties := ArithmeticCore.V.Vojta.growth_closure_properties_hold
  have hIntegralBasis : TwoChartIntegralBasisExistence := exists_two_chart_integral_basis
  have hTraceDual2 : TraceDualCriterion := trace_dual_denominator_bounds
  have hRegularDualBasis : RegularDualBasisExistence := integral_basis_to_regular_dual_basis hIntegralBasis hTraceDual2
  have hDifferentialBasis : DifferentialBasisProperties := differential_basis_of_trace_duality hTraceDual2
  have hCurveBaseChange : CurveBaseChangeWithDerivations := curve_base_change_with_derivations
  have hEvalDetNeZero : IndependentEvaluationDetNonzero := independent_evaluation_det_ne_zero
  have hEvalRatioDeriv : EvaluationRatioDerivativeProperties := coordinate_properties_of_eval_det hDifferentialBasis hEvalDetNeZero
  have hModelDichotomy : CurveModelSpecializationDichotomy := model_dichotomy_of_base_change hCurveBaseChange
  have hImported : PeriodRepresentation := embedInterval
  have hForwardStep : ForwardStep := ArithmeticCore.HankelDeterminantsAndCurves.forward_step
  have hPeriodEnergy : GenusPreservedBySpecialization := ArithmeticCore.HankelDeterminantsAndCurves.genus_specialization_reduction hRegularDualBasis hDifferentialBasis hImported hForwardStep
  have hEnergyBound5 : BirationalModelSpecialization := birational_specialization_reduction hForwardStep
  have hIndependentCopies : IndependentCurveCopiesExistence := independent_copies_of_base_change hCurveBaseChange
  have hCopiesEmbedding : CurveCopiesEmbedding := curve_copies_embedding
  have hNumberFieldHeights : NumberFieldHeightFacts := number_field_height_facts
  have hKernelLocalData : KernelLocalDataExistence := exists_local_ring_system
  have hKernelMatrix : KernelMatrixRepresentation := exists_kernel_matrix_representation
  have hDifferentialSeries : DifferentialSeriesIdentities := twisted_exp_properties_of_det_deriv deriv_det_eq_trace_mul_det
  have hWeightedDerivative : WeightedDerivativeProperties := coeff_derivation_extension_properties
  have hKernelPrincipalPart : KernelPrincipalPartExpansion := corrected_kernel_properties hDifferentialBasis hEvalDetNeZero
  have hKernelLocalSeries : KernelSeriesLocalProperties := twisted_exp_local_properties hDifferentialSeries hWeightedDerivative hKernelPrincipalPart
  have hKernelExpansion : CompatibleKernelExpansionExistence := principal_part_decomposition_reduction hKernelPrincipalPart hKernelLocalSeries
  have hKernelDetCongruence : KernelDeterminantCongruence := matrix_series_of_derivation_hypotheses hDifferentialSeries hWeightedDerivative
  have hTaylorHankel : TaylorHomAndHankelProperties := taylor_hom_and_hankel_properties
  have hTensorValuation3 : TensorValuationExtension.AlgebraicLogDerivativeControl :=
    ArithmeticCore.V.TensorValuationExtension.algebraic_control_from_root_bounds ArithmeticCore.V.TensorValuationExtension.simple_root_log_derivative_bound ArithmeticCore.V.TensorValuationExtension.separated_root_coeff_bound ArithmeticCore.V.TensorValuationExtension.nearest_root_critical_point
  have hFrame22 := ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.log_product_formula3
  have hHeightBase := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.weighted_mixed_difference_bound
  have hHeightStep4 := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.weighted_positive_difference_bound
  have hHeightAux27 := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.weighted_zero_sum_lower_bound
  have hHeightEstimate3 := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.nonarchimedean_determinant_bound
  have hHeightBound40 := ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.local_log_derivative_bounds
  have hPlaceResidue2 : PlaceResidueProperties := point_evaluation_and_fiber_bounds
  have hPolynomialBounds2 : PolynomialBoundProperties := polynomial_bound_properties
  have hSumIntClosure : SumIntDetClosure := asymp_restriction_closure_bounds
  have hHankelPade : VanishingHankelPadeExistence := pade_approx_of_vanishing_hankel_dets
  have hPolynomialExtension : PolynomialExtensionOfClosure := exists_weighted_polynomial_restriction
  have hHankelBound2 : HankelBoundOfClosure := hankel_bound_of_rational_approx
  have hTruncatedElimination : TruncatedKernelElimination := truncated_kernel_elimination
  have hWeightedResultant : WeightedResultantElimination := weighted_resultant_elimination
  have hValuationLift2 : ValuationLiftFromPlaces := joint_evaluation_of_point_properties
  have hAlpha7 : BoundedDifferentialModelAssembly := bounded_model_of_differential_basis
  have hBetaAux23 : PoleHeightBoundAssembly := function_arithmetic_and_value_bounds
  have hGamma15 : DiscriminantNorthcottStatement := discriminant_and_northcott_bounds
  have hDeltaAux20 : AlgebraicPowerSeriesAssembly := power_series_bounds_of_lift
  have hEpsilon2 : EvaluationVanishingAssembly := specialized_forms_common_zero
  have hZeta14 : DualDerivativeHeightReduction := dual_derivative_bounds_of_point_values
  have hEtaAux14 : SpecializedFormHeightReduction := auxiliary_bound_of_pole_bound
  have hTheta19 : BoundedModelConsequenceAssembly := evaluation_ratio_relation_reduction
  have hIota9 : LargeHeightPlaceCountAssembly := assemble_large_height_point_count
  have hKappaAux14 : ModelHeightBounds := assemble_model_height_bounds
  have hLambda4 : ExplicitCurvePointBoundReduction := explicit_curve_point_bound_reduction
  have hMu3 : UniformCountAssembly := model_bounds_of_lift
  have hNu4 : PointCountFromTraceDual := genus_bounds_of_lift
  have hXi12 : NumberFieldDescentAssembly := assemble_model_fiber_bounds
  have hOmicron : SmallHeightPlaceAssembly := model_bounds_from_point_selection
  have hPi3 : RegularCoefficientExpansion := integral_differential_expansion
  have hRho11 : WronskianExpansion := basis_derivative_triple_product_span
  have hSigma17 : TwoChartExpansionReduction := two_chart_expansions_of_regular_forms
  have hTau12 : LinearSystemSolutionHeightBound := small_height_solution
  have hUpsilon : ExpansionBoundsFromDenominators := two_chart_bounds_of_coordinate_bounds
  have hPhi12 : LocalBasisBoundsFromPointProperties := local_basis_value_bounds
  have hChi11 : AssembleLocalAuxiliaryBounds := curve_bound_of_iterate_bounds
  have hPsi14 : TraceDerivationUniqueness := linearized_table_solution_eq_zero
  have hOmegaAux10 : DualBasisAdjugateFormula := trace_dual_adjugate_formula
  have hAlphaPrime3 : DetAdjugateHeightBound := det_adjugate_degree_height_bounds
  have hBetaPrime5 : ProductHeightBound := ht_mul_coeff_le
  have hGammaPrime : DerivativeExpansionReduction := derivation_bounds_of_leibniz_matrix
  have hDeltaPrime5 : DualExpansionReduction := trace_dual_coordinate_bounds
  have hEpsilonPrime : InvertedParameterBasis := exists_inverse_parameter_basis
  have hZetaPrime : MonicModelReduction := exists_shifted_reciprocal_model
  have hEtaPrime : LiftedDiscriminantBounds := lifted_discriminant_bounds
  have hThetaPrime3 : LocalDerivativeFromTraceDual := local_derivation_estimates
  have hIotaPrime : PoleClearingFromLocalBounds := pole_removal_integral_of_local_bounds
  have hKappaPrime : IntegralSpanFromLocalBounds := discriminant_operator_reduction
  have hLambdaPrime3 : ClearedMonomialSizeBounds := pole_removal_monomial_bounds
  have hMuPrime : LiftedPoleSpaceSpanningBounds := bounded_pole_space_spanning_sets
  have hNuPrime3 : PoleSpaceBasisFromTwoChartExistence := basis_replacement_of_lattice_basis
  have hXiPrime : LiftedTraceAndDualBasisBounds := dual_basis_degree_compatibility
  have hOmicronPrime : AsymptoticRestrictionPullback := exists_asymptotic_restriction_pullback
  have hPiPrime2 : SpecializedHankelCoeffCompatibility := specialized_hankel_coeff_invariant
  have hRhoPrime4 : AdmissibleSetExistence := exists_bounded_auxiliary_family
  have hSigmaPrime4 : MixedDerivativeRestriction := mixed_derivative_restriction_bound
  have hTauPrime4 : RelativeKernelMatrixExistence := exists_kernel_matrix_with_entries
  have hUpsilonPrime : InterpolationDerivativeRestriction := interpolation_derivative_bound
  have hPhiPrime5 : HankelCoeffLocalBound := hankel_coeff_local_bound
  have hChiPrime : TriangularLogDerivativeDeterminant := specialized_log_deriv_det
  have hPsiPrime3 : TriangularDetSmallnessReduction := local_bound_of_log_deriv_det
  have hOmegaPrime : BoundedPolynomialEvalHeight := height_aeval_le_of_bounded
  have hFinalAux9 : CoordinateHeightBoundsReduction := local_auxiliary_triangular_system
  have hPointTupleAvoid : PointTupleAvoidanceReduction := simultaneous_nonvanishing_selection
  have hFinitePlaceLogSum : ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.InverseNatFiniteLogSum := finite_place_log_inv_sum_natCast
  have hOrderedDerivFamilies : OrderedDerivativeFamilies := assemble_ordered_derivative_families
  have hAbsValueRestriction : AbsoluteValueRestrictionExistence := exists_absolute_value_restriction
  have hEvalRatioSeparation : EvaluationRatioSeparationReduction := ratio_specialization_bounds_of_lift
  have hPointHeightSmall : PointHeightSmallnessReduction := lift_bounds_of_representation_cover
  have hHankelPower : HankelPowerReduction := specialized_forms_zero_translation
  have hPowerCoeffLocal : PowerCoeffLocalBound := weighted_restriction_pow
  have hSpecRestrictions : SpecializationRestrictionsCriterion := local_bounds_of_derivative_ratios
  have hFactorialScale : FactorialScaleExists := exists_factorial_inverse_bound
  have hInverseEvalSpec : InverseEvaluationSpecialization := normalized_eval_value_formula
  have hNonvanishing10 : NonvanishingReduction := substitution_of_specialized_forms
  have hIntegrality2 : IntegralityReduction := specialization_bounds_of_arithmetic
  have hInverseBound : InverseBound := degree_compatible_inv
  have hIterDerivBounds : IteratedDerivativeBoundsReduction := iterated_derivative_bounds_of_inverse
  have hSpecNonvanishing : SpecializedNonvanishingReduction := specialize_common_zero_relations
  have hModelDegree : Constructions3 modelDegreeBound := hAlpha7 hRegularDualBasis hDifferentialBasis
  have hModelProp2 : HasPlaneModelOfBoundedDegree modelDegreeBound := bounded_model_of_differential_model hRegularDualBasis hDifferentialBasis _ hModelDegree
  have hStepBase : DenominatorBoundsFromGrowth := by
    have h := bounded_coordinates_on_both_charts
    unfold BasisPropertiesAssembly at h
    apply h <;> assumption
  have hStepLift : LocalUnitBoundAssembly := by
    have h := curve_corollary_of_auxiliary_bounds
    unfold LocalAuxiliaryBoundsReduction at h
    apply h <;> assumption
  have hStepSplit2 : EffectiveBasisFromMonicModel := by
    have h := main_bound_assembly
    unfold EffectiveBasisBoundsAssembly at h
    apply h <;> assumption
  have hStepBound18 : SmoothBasisBounds := by
    have h := smooth_basis_bounds_of_model_bounds
    unfold EffectiveBasisFromModelReduction at h
    apply h <;> assumption
  have hStepMerge : PadeEliminationAssembly := by
    have h := assemble_curve_restriction_bounds
    unfold CurveRestrictionBounds at h
    apply h <;> assumption
  have hStepReduce : AverageHeightBoundAssembly := by
    have h := curve_bound_of_growth_and_height
    unfold PointSelectionAndSmallnessAssembly at h
    apply h <;> assumption
  have hStepCover : LocalBoundsAssembly := by
    have h := lifted_curve_bound_of_aux_estimates
    unfold DerivativeAndSpecializationAssembly at h
    apply h <;> assumption
  have hStepCombine : LocalBoundsReduction := by
    have h := hStepCover
    unfold LocalBoundsAssembly at h
    apply h <;> assumption
  have hStepFinal : IndependentEvaluationAssembly := by
    have h := assemble_local_height_estimates
    unfold MainPipelineReduction at h
    apply h <;> assumption
  have h := assemble_curve_reductions
  unfold QuantitativeIntegralAndThueAssembly at h
  apply h <;> assumption

end ArithmeticResults.Curves2
