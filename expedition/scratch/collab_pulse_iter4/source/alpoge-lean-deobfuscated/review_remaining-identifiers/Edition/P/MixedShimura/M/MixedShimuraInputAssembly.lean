/- Reading edition
Combines analytic, arithmetic, and representation results into input structures for mixed
Shimura arguments, including approximation of nilpotent exponentials and transformation of
theta values.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.Shimura.M.MixedShimuraInputBundle
import P.SpecialSubvarieties.F.FinitenessBranchAssembly
import P.SpecialSubvarieties.Z.ZilberPinkFinalAssembly
import P.SpecialSubvarieties.B.BundledAxiomProjections
import P.PureShimura.T.ThetaBaseExistenceForSiegelSpace
import P.PureShimura.T.ThetaBasesToPermutationExpansion
import P.PureShimura.Z.ZariskiClosureOfThetaImages
import P.PureShimura.P.ProductsOfThetaBases
import P.SpecialSubvarieties.A.AnalyticFramesFromAdjointEigenspaces
import P.SpecialSubvarieties.H.HermitianLiftsFromTraceForms
import P.SpecialSubvarieties.C.ComplexStructureRigidity

set_option autoImplicit false
namespace MixedShimura2.AnalyticUniformization
open Siegel2 Siegel2.AnalyticUniformization
theorem analytic_inputs_of_jet_and_ext (r : JetIndex) (e : Ext) : CompatibilityData ∧ FiniteChartCover2 ∧ LieEnvelopeDimensionCondition :=
  have hQMain : AnalyticityAndNormalSums := r.hQMain
  have hCMStatement : ThetaRatioClosureStatement := r.hCMStatement
  have hLink2 : CompatibilityData := r.hLink2 e.hJLeCube e.hOptimal
  have hPFirst : NonvanishingLocusConnected := r.hPFirst
  have hDerived8 : ThetaChartExistence := r.hDerived8 e.hL2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.hMatrixInput e.hDim3 e.hMLeB2 e.hDepth8 hPFirst hCMStatement hLink2
  have hRootOfPow : TranscendenceStatement := r.hRootOfPow
  have hPAux4 : FiniteLiftFamily := r.hPAux4 e.hDim3 e.hDimAux2
  have hProjEmbed : RationalImageAndCanonicalHeightBound := r.hProjEmbed e.hEmbedInput
  have hPEmbedStep : InvariantFunctionDescends := r.hPEmbedStep e.hDim3 e.hEmbedInput hPAux4 hProjEmbed
  have hPHeight : AlgebraicDependenceStatement2 := r.hPHeight e.hPartitionAux4 e.exists_polynomial_family e.exists_analytic_local_inverse e.hStepInput3 e.hInput28 e.binaryField e.hPart6 hRootOfPow hPEmbedStep
  have hPReduction : LocalizedChartExtension := r.hPReduction
  have hPCount : DefiningPrimeExistence := r.hPCount e.hMonomialLiftAux e.exists_analytic_local_inverse e.binaryField
  have hStep : ClosedZeroLocusOfGrowthBound := reduction_via_analytic_algebra e.hMLeB2 e.hNPos7 hQMain hCMStatement hLink2 hDerived8 hPHeight hPReduction hPCount
  have hRStep3 : GrowthDataFromUniform := r.hRStep3 e.hUnitNondegenerate e.hNorm9
  have hRBound11 : GermExistenceStatement := r.hRBound11 e.hJLeCube e.hDPos3 e.hMFourth hRStep3
  have hRJoint : ThetaInverseGrowth := r.hRJoint e.hJointInput3 e.hJ2 e.hDim3
  have hJoinStep : LiftGrowthBound := r.hJoinStep e.hJ1 e.hJ2 e.hJLeCube e.hBlockInput
  have hRSymm : BoundedGrowthProperty := r.hRSymm e.hSymmetricInput hJoinStep
  have hCombined4 : AdmissibleAlgebraExistence := r.hCombined4 e.hOptimal hPFirst hLink2 hRJoint hRSymm hPHeight
  have hFinalStep : ThetaTransformation := r.hFinalStep e.hScaledBasis e.hStepOne e.hStepTwo e.hStepThree
  have hStage7 : DetNonvanishing := r.hStage7 e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 e.hCountInput e.hOptimal e.hMLeB2 hLink2 hFinalStep
  have hAux : InvariantDiscriminantExistence := frame_existence_consequence e.hDim3 e.hCountInput e.hNPos7
  have hPDisc : ChartReindexing := r.hPDisc e.hNPos7 hPReduction
  have hDerivedSpec : FiniteChartCover2 := finite_chart_cover_implication e.frobBase e.hOptimal e.hMLeB2 e.hAnalyticInput7 hLink2 hDerived8 hCombined4 hFinalStep hStage7 hAux hPDisc hPCount
  have hEntropyBase2 : LinearFiberChangeCondition := r.hEntropyBase2
  have hUniform13 : StandardRepresentations := r.hUniform13 e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ
  have hHT : uniformHeightOrSubspace := r.hHT e.hJLeCube
  have hHeightTail : PeriodDifferenceInMonodromySpan := r.hHeightTail hUniform13 hHT e.cliffordSums
  have hHeightMain : ApproximationRationality := r.hHeightMain e.hHeightInput4 hUniform13 hHT e.hHeightAux10 hHeightTail
  have hDiscBound : MonodromyNormalizesLieAlgebra := r.hDiscBound e.hJ1 e.hJLeCube e.hA1Bound e.hGradient e.hModelAux4
  have hRBase : ThetaSubgroupExists := r.hRBase
  have hRDerived : CoordinateModelExists := r.hRDerived e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 hJoinStep hRStep3 hRBase
  have hDZeroBase : boundedFrameRescaling := r.hDZeroBase hUniform13 hHT
  have hLimitInput2 : mainStatement := r.hLimitInput2 e.hDPos3
  have hTripleNormLimit : tripleNormLimit := r.hTripleNormLimit e.hUnitNondegenerate e.hNorm9 e.hJLeCube e.hKInput2 e.cliffordSums hLimitInput2
  have hSmallHeight : MonodromyHasMeans := r.hSmallHeight hHT hDZeroBase hTripleNormLimit
  have hAnalytic23 : BoundedDescendedSections := r.hAnalytic23
  have hOrbitBase2 : CoboundaryModuloSubmodule := r.hOrbitBase2
  have hJAux8 : ShiftExistsStatement := r.hJAux8 e.hJ1 hJoinStep
  have hPGrading : SubharmonicConstancy2 := r.hPGrading e.recursiveBound2 e.hDPos3 e.hK2 hPAux4
  have hStep52 : LocalPosDefDerivativeProperty := r.hStep52 e.hUnitNondegenerate
  have hHeightAux7 : InvariantSelfAdjointProjection := r.hHeightAux7 hUniform13 hHT hTripleNormLimit
  have hHeightStep : InvariantCenterExists := r.hHeightStep e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ hPGrading hStep52 hLimitInput2 hHeightAux7
  have hCore12 : TorsionPoints2 := r.hCore12
  have hD0 : CoordinateAlgebraTraceOrthogonality := r.hD0 hCore12 hSmallHeight hOrbitBase2 hJAux8 hHeightStep
  have hAuxBase : DifferenceSpanStable := r.hAuxBase hLimitInput2 hHeightMain
  have hOneLeW4 : hWLe3 := r.hOneLeW4 hSmallHeight hAnalytic23 hOrbitBase2 hJAux8 hHeightStep hD0 hAuxBase
  have hBlockBase : HarmonicRealPartSublinear := r.hBlockBase e.hBlockInput
  have hHeightCombine : InvariantFunctionalBound := r.hHeightCombine e.hJ1 hHeightMain hHeightAux7
  have hAckSourceAux : HolomorphicImpliesContDiffOne := r.hAckSourceAux e.hUnitNondegenerate e.hJ1 e.hJLeCube hJoinStep hPGrading hBlockBase hLimitInput2 hHeightMain hHeightCombine
  have hPowDiv3 : hPowDiv2 := r.hPowDiv3 hSmallHeight hHeightMain hAnalytic23 hJAux8 hAckSourceAux
  have hConstBase : FreezeCoefficientsInModule := r.hConstBase hCore12
  have hConstStep : BoundedDegreeAlgebraicRelations := r.hConstStep hCore12 hConstBase
  have hConstMain : ModPSpanWitness := r.hConstMain e.hML2 e.hOptimalInput hCore12 hConstStep
  have hLStep : MinimalLieDataExists := minimal_lie_data_proof e.hL2 e.lieTransport e.hML2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.subvar e.subvarSpec e.hDim3 e.hModelInput3 e.hModelAux4 hHeightMain hDiscBound hRDerived hOneLeW4 hPowDiv3 hConstMain
  have hDerivedBound : CommutationCriterion := r.hDerivedBound e.hL2 e.hEnergy4 e.lieTransport e.hDerivedInput e.hOptimalInput e.hSymmetricInput
  have hEmbedBound : ConstantParametersFromGrowth := r.hEmbedBound e.hUnitNondegenerate e.hNPos7 e.hDPos3 hPEmbedStep
  have hCubeBound5 : CompatibleFromConstantParams := r.hCubeBound5 e.estimates4 e.polyBounds e.hOptimalInput
  have hStepBound6 : LogDerivativesAreUpper := r.hStepBound6 e.hUnitNondegenerate e.hNorm9 e.hML2
  have hLogLower9 : BoundedSymplecticDiagonalization := r.hLogLower9 e.hOneLeL4 e.polyBounds
  have hCubeLog : CommutingPartExists := r.hCubeLog e.estimates4 e.polyBounds
  have hFourthBound2 : QualitativeReduction := r.hFourthBound2 e.hML2 e.hMFourth e.subvarSpec hLogLower9 hCubeLog
  have hRootBound4 : uniformFromCore := r.hRootBound4 e.hML2 e.hOptimalInput e.hMFourth e.subvar hFourthBound2
  have hMidStep : LieEnvelopeDimensionCondition := lie_envelope_reduction e.hUnitNondegenerate e.hStepInput3 e.hStepAux20 e.hBLower2 e.hFinalInput3 hEntropyBase2 hRootOfPow hLStep hDerivedBound hEmbedBound hCubeBound5 hStepBound6 hRootBound4
  ⟨hLink2, hDerivedSpec, hMidStep⟩
end MixedShimura2.AnalyticUniformization
namespace MixedShimura3.InputAssembly
open PureShimura2
theorem analytic_inputs : MixedShimura2.AnalyticUniformization.CompatibilityData ∧ MixedShimura2.AnalyticUniformization.FiniteChartCover2 ∧ MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition := MixedShimura2.AnalyticUniformization.analytic_inputs_of_jet_and_ext (BundledAxiomProjections.optimal_uniformization_input ⟨⟩) (BundledAxiomProjections.optimal_uniformization_ext ⟨⟩)
theorem domain_points_have_hermitian_lifts : HermitianTransfer.DomainPointsHaveHermitianLifts := HermitianTransfer.HermitianLiftConstruction.bilin_reduction (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.local_uniformization2 ⟨⟩) (BundledAxiomProjections.energy_valuation_bounds2 ⟨⟩) (BundledAxiomProjections.block_lie_products ⟨⟩) (BundledAxiomProjections.gradient_stability2 ⟨⟩)
theorem jet_block_map_eq_top : HermitianTransfer.HermitianPointsHaveDomainLifts := HermitianTransfer.ComplexStructureRigidity.jet_block_map_eq_top (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.local_uniformization2 ⟨⟩)
theorem exists_representation_and_projection : LinearGroup.SiegelModelExists := LinearGroup.ResidueSubspaceFamily.exists_representation_and_projection (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.local_uniformization2 ⟨⟩) domain_points_have_hermitian_lifts jet_block_map_eq_top
theorem approximate_nilpotent_ad_exp : LinearGroup.ArithmeticElementsLiftToSiegel := LinearGroup.ResidueSubspaceFamily.approximate_nilpotent_ad_exp (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.prelim_auxiliary_hypothesis ⟨⟩)
theorem theta_values_galois_transform : LinearGroup.GaloisConjugationStatement := LinearGroup.ResidueSubspaceFamily.theta_values_galois_transform
  (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.prelim_auxiliary_hypothesis ⟨⟩) (BundledAxiomProjections.arithmetic_computability3 ⟨⟩) (BundledAxiomProjections.galois_action_of_prelim_auxiliary ⟨⟩) (BundledAxiomProjections.galois_action_point_morphisms_input ⟨⟩) (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩)
theorem swapLabel : LinearGroup.thetaBaseExistenceWithMatching := LinearGroup.ResidueSubspaceFamily.main_assembly3
  (BundledAxiomProjections.consequence_of_adapted_polynomial_basis ⟨⟩) (BundledAxiomProjections.aux_index_holds ⟨⟩) (BundledAxiomProjections.derived_analytic_input ⟨⟩) (BundledAxiomProjections.local_log_approximation_and_separation ⟨⟩) (BundledAxiomProjections.grid_decay_of_prelim_auxiliary ⟨⟩) (BundledAxiomProjections.arithmetic_computability3 ⟨⟩)
  (BundledAxiomProjections.galois_action_point_morphisms_input ⟨⟩) (BundledAxiomProjections.lambda_bounds_hold ⟨⟩) (BundledAxiomProjections.analytic_uniformization_conjugation ⟨⟩) (HermitianTransfer.AnalyticFrames.left_supplement_of_base domain_points_have_hermitian_lifts jet_block_map_eq_top) (ZilberPinkAssembly2.local_expansion_basis ⟨⟩)
  (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩)
theorem product_theta_system : LinearGroup.thetaBaseProductProperty := LinearGroup.ThetaProductConstruction.product_theta_system (ZilberPinkAssembly2.integer_log_height ⟨⟩)
theorem eventual_combined_estimate : LinearGroup.thetaClosedSetsProperty := LinearGroup.ThetaProductConstruction.eventual_combined_estimate
  (ZilberPinkAssembly2.scheme_setting_applied ⟨⟩) (ZilberPinkAssembly2.lie_structure_input ⟨⟩) (ZilberPinkAssembly2.lie_complement_input ⟨⟩) (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩) (ZilberPinkAssembly2.frame_from_lie_and_n ⟨⟩)
  (ZilberPinkAssembly2.frame_n_consequence ⟨⟩) (ZilberPinkAssembly2.local_expansion_basis ⟨⟩) (ZilberPinkAssembly2.local_expansion_subring ⟨⟩) (ZilberPinkAssembly2.local_product_expansion ⟨⟩) (ZilberPinkAssembly2.local_expansion_estimate ⟨⟩)
  (ZilberPinkAssembly2.finitely_generated_base ⟨⟩) (ZilberPinkAssembly2.local_valuation_bound ⟨⟩) (ZilberPinkAssembly2.integer_expansion_bound ⟨⟩)
theorem hOrderAux : LinearGroup.HasPermutationExpansion := LinearGroup.ThetaProductConstruction.hOrderAux
  (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩) (ZilberPinkAssembly2.coordinate_dependence_compare ⟨⟩) (ZilberPinkAssembly2.aux_submodule_input ⟨⟩) (ZilberPinkAssembly2.integer_log_height ⟨⟩) (ZilberPinkAssembly2.submodule_system_height ⟨⟩)
  (ZilberPinkAssembly2.aux_generator_setup ⟨⟩) eventual_combined_estimate product_theta_system swapLabel
theorem exists_small_admissible_lie : MixedShimura2.Special2.UniformFrobeniusCondition := BundledAxiomProjections.special_orbit_lower_bound ⟨⟩
section
open PureShimura2.Z
theorem eventual_height_le_epsilon_mul : Z.AuxiliaryHeightSublinear := IsNoetherNormal.auxiliary_height_assembly (ZilberPinkAssembly2.optimal_subvariety_sections ⟨⟩) MixedShimura2.Special2.K.exists_nested_height_subfields (ZilberPinkAssembly2.global_sections ⟨⟩) (ZilberPinkAssembly2.degree_filtration_input ⟨⟩) A.filteredWindow A.tame_analytic_is_rational A.bounded_quotient_integral A.evalRight
theorem is_galois_of_algebraic_alg_closed : Z.GaloisActionOnDomainPoints := logT.is_galois_of_algebraic_alg_closed (ZilberPinkAssembly2.number_field_height_props ⟨⟩) (ZilberPinkAssembly2.size_bound ⟨⟩)
theorem level2 : Z.uniformGeneralTypeBound := logT.level2 (ZilberPinkAssembly2.degree_structure_data ⟨⟩) (ZilberPinkAssembly2.number_field_expansion_subring ⟨⟩) (ZilberPinkAssembly2.base_frame_consequence ⟨⟩) A.galois_invariant_mem_definingIdeal is_galois_of_algebraic_alg_closed
theorem theta_congruence_up_to_sign : Z.thetaRigidity := logT.theta_congruence_up_to_sign (ZilberPinkAssembly2.degree_structure_data ⟨⟩) (ZilberPinkAssembly2.number_field_expansion_subring ⟨⟩) A.den A.hPolar
theorem append2 : Z.ExistsAdaptedTranscendenceBasis :=
  have cn := ZilberPinkAssembly2.degree_structure_data ⟨⟩
  have hAssemblyCore := ZilberPinkAssembly2.number_field_expansion_subring ⟨⟩
  have hAssemblyStep := ZilberPinkAssembly2.side_factor_family ⟨⟩
  have hAssemblyInput := ZilberPinkAssembly2.number_field_lie_input ⟨⟩
  Place2.analytic_side_assembly wittDen.wronskian_frame_change wittDen.finiteness_main A.filteredWindow hAssemblyCore hAssemblyInput cn (ZilberPinkAssembly2.degree_height_comparison ⟨⟩) L.canonical_heights_holds3 (ZilberPinkAssembly2.optimal_subvariety_input2 ⟨⟩) (Lattice5.convolveMatrix cn hAssemblyCore) Lattice5.chart_translation_jacobian
    (wittDen.vertexProduct cn Lattice5.mid Lattice5.chart_translation_jacobian) (Lower.normalization_scale (everyAtom.theta_size_bound cn hAssemblyCore hAssemblyStep) cn) (wittDen.aevalTower_aeval_scaled (everyAtom.dependsOn cn hAssemblyCore hAssemblyStep (ZilberPinkAssembly2.height_bridge ⟨⟩))
      (Lower.jacobianBound_scale (everyAtom.low cn hAssemblyCore hAssemblyStep) (everyAtom.theta_size_bound cn hAssemblyCore hAssemblyStep) Lattice5.chart_translation_jacobian (ZilberPinkAssembly2.number_field_lie_refined ⟨⟩) hAssemblyInput cn)) (logT.exists_int_lift_of_reduction hAssemblyInput (ZilberPinkAssembly2.lie_analytic_extension ⟨⟩))
    (RelationPropagation.local_relation_propagation (ZilberPinkAssembly2.prelim_compactness_input ⟨⟩) L.bounded_frobenius_prime_holds L.domain_automorphism_properties3 (ZilberPinkAssembly2.g_side_frame ⟨⟩) (ZilberPinkAssembly2.g_side_compactness ⟨⟩) (ZilberPinkAssembly2.lie_analytic_bound ⟨⟩)) logT.boundedMeasurable_holds level2
end
theorem hcLe2 (S : Scheme2) (e : uniformKernelLevelBound S) : torsionLevelFromThreeBounds S := ZilberPinkAssembly2.aux_flag_consequence ⟨⟩ S e (ZilberPinkAssembly2.height_branch_assembly ⟨⟩ S e) (ZilberPinkAssembly2.effective_companion_assembly ⟨⟩ S)
theorem consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector := ZilberPinkAssembly2.common_shared_consequence2 ⟨⟩
theorem valuation_bound_of_height : MixedShimura2.Special2.ValuationDominationCountStatement := BundledAxiomProjections.valuation_domination_count ⟨⟩
theorem fillSegmentVertices : Siegel2.AlgebraicLocusFromLocalCharts := ZilberPinkAssembly2.scheme_setting_applied ⟨⟩
theorem isActiveSlot (S : Scheme2) (D : Datum2) : H.PowerValuesCommuteWithCells (S.C D) := ZilberPinkAssembly2.active_slot ⟨⟩ (ZilberPinkAssembly2.frame_from_lie_and_n ⟨⟩) (ZilberPinkAssembly2.aux_generator_assembly ⟨⟩) (ZilberPinkAssembly2.aux_final_consequence ⟨⟩) S D
end MixedShimura3.InputAssembly
namespace MixedShimura3
open InputAssembly
theorem geometric_arithmetic_inputs : OptimalSubvarietyInputs := ⟨
  (BundledAxiomProjections.optimal_assembled_bundle ⟨⟩), (BundledAxiomProjections.optimal_lie_block_assembly ⟨⟩), (BundledAxiomProjections.optimal_theta_assembly ⟨⟩), (BundledAxiomProjections.optimal_minor_assembly ⟨⟩), (BundledAxiomProjections.optimal_fiber_composite ⟨⟩), (BundledAxiomProjections.optimal_fiber_dimension ⟨⟩),
  analytic_inputs.1, (BundledAxiomProjections.special_base_input ⟨⟩), (BundledAxiomProjections.global_sections ⟨⟩)⟩
theorem lie_and_local_inputs : LieAndAnalyticInputs := ⟨
  (ZilberPinkAssembly2.lie_structure_input ⟨⟩), (ZilberPinkAssembly2.lie_complement_input ⟨⟩), (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩), (ZilberPinkAssembly2.frame_from_lie_and_n ⟨⟩), (ZilberPinkAssembly2.frame_n_consequence ⟨⟩),
  (ZilberPinkAssembly2.frame_lie_n_bound ⟨⟩), (ZilberPinkAssembly2.frame_lie_consequence ⟨⟩), (ZilberPinkAssembly2.frame_constant_input ⟨⟩), (ZilberPinkAssembly2.lie_pair_consequence ⟨⟩), (ZilberPinkAssembly2.prime_filtration_find ⟨⟩),
  (ZilberPinkAssembly2.prime_filtration_assembly ⟨⟩), (ZilberPinkAssembly2.prime_filtration_refinement ⟨⟩), (ZilberPinkAssembly2.factorization_data_holds ⟨⟩), (ZilberPinkAssembly2.preliminary_consequence2 ⟨⟩), (ZilberPinkAssembly2.degree_bridge_consequence ⟨⟩),
  (ZilberPinkAssembly2.reduction_transfer ⟨⟩), (ZilberPinkAssembly2.finitely_generated_base ⟨⟩), (ZilberPinkAssembly2.local_expansion_closure ⟨⟩), (ZilberPinkAssembly2.curve_valuation_ratio ⟨⟩), (ZilberPinkAssembly2.n_side_input ⟨⟩),
  (ZilberPinkAssembly2.n_side_base ⟨⟩), (ZilberPinkAssembly2.n_side_composite ⟨⟩), (ZilberPinkAssembly2.n_side_slice ⟨⟩), (ZilberPinkAssembly2.row_schedule ⟨⟩), (ZilberPinkAssembly2.n_side_schedule_aux ⟨⟩),
  (ZilberPinkAssembly2.degree_structure_data ⟨⟩), (ZilberPinkAssembly2.degree_lie_analytic ⟨⟩), (ZilberPinkAssembly2.number_field_expansion_subring ⟨⟩), (ZilberPinkAssembly2.number_field_lie_input ⟨⟩),
  (ZilberPinkAssembly2.uniform_bounds ⟨⟩), (ZilberPinkAssembly2.number_field_lie_refined ⟨⟩), (ZilberPinkAssembly2.number_field_scheme_setting ⟨⟩), (FinitenessBranchAssembly.number_field_p_transfer ⟨⟩), (FinitenessBranchAssembly.has_invariant_placement_size ⟨⟩),
  (ZilberPinkAssembly2.g_side_compactness ⟨⟩), (ZilberPinkAssembly2.local_expansion_basis ⟨⟩), (ZilberPinkAssembly2.local_expansion_subring ⟨⟩), (ZilberPinkAssembly2.local_product_expansion ⟨⟩),
  (ZilberPinkAssembly2.local_expansion_estimate ⟨⟩), (ZilberPinkAssembly2.coordinate_dependence_compare ⟨⟩), (ZilberPinkAssembly2.integer_expansion_bound ⟨⟩), (ZilberPinkAssembly2.step_index_canonical ⟨⟩)⟩
theorem auxiliary_generator_inputs : AuxiliaryConstructionInputs := ⟨
  (ZilberPinkAssembly2.aux_submodule_input ⟨⟩), (ZilberPinkAssembly2.integer_log_height ⟨⟩), (ZilberPinkAssembly2.aux_degree_approximation ⟨⟩), exists_representation_and_projection, approximate_nilpotent_ad_exp, theta_values_galois_transform, swapLabel, product_theta_system, eventual_combined_estimate, hOrderAux,
  (ZilberPinkAssembly2.size_bound ⟨⟩), (ZilberPinkAssembly2.eval_graph_closure ⟨⟩), (ZilberPinkAssembly2.aux_graph_input ⟨⟩), (ZilberPinkAssembly2.iterated_contraction ⟨⟩),
  (ZilberPinkAssembly2.scale_chain ⟨⟩), (ZilberPinkAssembly2.aux_contraction_base ⟨⟩), (ZilberPinkAssembly2.aux_contraction_main ⟨⟩), (ZilberPinkAssembly2.aux_generator_field ⟨⟩), (ZilberPinkAssembly2.aux_generator_count ⟨⟩),
  (ZilberPinkAssembly2.aux_reverse_input ⟨⟩), (ZilberPinkAssembly2.aux_generator_setup ⟨⟩), (ZilberPinkAssembly2.aux_cover_assembly ⟨⟩), (ZilberPinkAssembly2.aux_generator_finiteness_frame ⟨⟩), (ZilberPinkAssembly2.aux_generator_assembly ⟨⟩),
  (ZilberPinkAssembly2.defect_ideal ⟨⟩)⟩
theorem o : CoordPolynomial := ⟨
  (ZilberPinkAssembly2.aux_reduction_step ⟨⟩), (ZilberPinkAssembly2.aux_reduction_contraction ⟨⟩), (ZilberPinkAssembly2.orthogonal_zilber_pink ⟨⟩), (ZilberPinkAssembly2.orthogonal_all_statements ⟨⟩), analytic_inputs.2.1, analytic_inputs.2.2,
  (FinitenessBranchAssembly.g_side_base_frame ⟨⟩), (BundledAxiomProjections.uniform_level_existence ⟨⟩), exists_small_admissible_lie, valuation_bound_of_height, eventual_height_le_epsilon_mul, append2, level2, is_galois_of_algebraic_alg_closed, theta_congruence_up_to_sign, PureShimura2.Z.A.inertia_prime_dvd_discriminant,
  (ZilberPinkAssembly2.scheme_height_bound ⟨⟩), hcLe2, consequence_of_common_and_shared, isActiveSlot, fillSegmentVertices⟩
end MixedShimura3
