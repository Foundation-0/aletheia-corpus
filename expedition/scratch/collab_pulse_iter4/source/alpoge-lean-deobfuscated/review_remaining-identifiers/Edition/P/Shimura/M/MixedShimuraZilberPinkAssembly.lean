/- Reading edition
Combines height estimates, optimal subvariety results, matrix presentations and relation
inputs to deduce mixed Shimura Zilber–Pink from the existence of a suitable parameter.
-/

import P.MixedShimura.M.MixedShimuraInputAssembly
import P.Shimura.A.AnalyticInputAssembly
import P.Shimura.R.RelationCoordinatesAndKernelBounds
import P.Shimura.D.DerivationFlowVanishingArguments
import P.Shimura.N.NormalizedHeightsAcrossThetaLevels
import P.Shimura.R.RealPeriodDomainModularForms
import P.Shimura.S.SiegelReductionComparisons
import P.Shimura.C.CountabilityAndAuxiliaryAssembly
import P.Shimura.G.GaloisDescentForSpecialCorrespondences
import P.Shimura.U.UltralimitsOfSpecialPointSystems
import P.Shimura.A.AtypicalityAssemblyTheorem
import P.Shimura.F.FiberConditionAssembly
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions
import P.Shimura.T.TransporterSubspacesAndCountableFields
import P.Shimura.O.OrbitClosureOfAdmissibleSlices
import P.Shimura.L.LocalCurveTranscendenceLemmas
import P.Shimura.C.CountingFamilyBoundReduction
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.Shimura.L.LocalFinitenessOfArithmeticTranslates
import P.Shimura.T.TranslationBoundLocalCharts
import P.Shimura.T.ThetaModelsAndOrbitCriteria
import P.Shimura.S.SegreCoordinatesAndFieldDefinedLoci
import P.PureShimura.T.ThetaProductModelAssembly
import P.Shimura.S.SliceGrowthReductionAssembly
import P.Shimura.S.SpecialPointPullbacks
import P.Shimura.T.ThetaCoordinateFieldsAndRankTransfer
import P.Shimura.P.ProjectiveThetaProductConjugacy
import P.Shimura.T.ThetaConjugacyForProductSchemes
import P.Shimura.A.ArithmeticSaturationOfAdmissibleLoci
import P.Shimura.F.FiltrationHeightBoundAssembly
import P.Shimura.A.AutomorphicFormsFromTaggedFunctions
import P.Shimura.C.CountingPlacesReductions
import P.PureShimura.A.AdaptedPrimeSetsAndAssembly
import P.PureShimura.G.GaloisLocalExpansionAssembly
import P.PureShimura.L.LevelBoundAssemblyPart2
import P.Shimura.F.FieldExtensionHeightAssembly
import P.PureShimura.I.InertiaApproxPlaceSets
import P.PureShimura.R.ResidueTowerPlaceCover
import P.Shimura.R.RootDiscriminantGrowthEstimates
import P.Shimura.C.CentralizerDivisibilityAndDoubleBrackets
import P.Shimura.P.PolynomialGrowthAndArithmeticSubgroups
import P.Shimura.P.PeriodDomainChartAssembly
import P.Shimura.S.SiegelCoordinateEmbeddingOfPeriodDomain
import P.Shimura.F.FrameCoordinatesAndModerateGrowth
import P.Shimura.E.EmbeddingDomainsAndTangentDimensions
import P.Shimura.C.ChartInputAssembly
import P.Shimura.A.AssemblyOfPeriodFrameResults
import P.Shimura.D.DistinguishedSetsAreSubvarietiesProof
import P.Shimura.C.CongruenceLiftsAndTranslationFibers
import P.Shimura.L.LocalExpansionAssembly
import P.Shimura.P.ProportionalThetaProducts
import P.Shimura.D.DiagonalBlockLieEmbedding
import P.MixedShimura.L.LevelSaturatedSlicesClosure

set_option autoImplicit false
set_option linter.unusedVariables false
namespace MixedShimura3.ZilberPinkAssembly
open PureShimura2
structure AssemblyContext : Prop where
theorem local_product_reduction (n : AssemblyContext) : mixedShimuraReduction :=
  MixedShimura3.HasLocalProductExpansion.local_expansion_holds geometric_arithmetic_inputs
theorem heights_statement (n : AssemblyContext) : FormCharacterization :=
  MixedShimura3.D.heights_statement_holds geometric_arithmetic_inputs
theorem height_consequence (n : AssemblyContext) : frameTransportUnderBasisChange :=
  MixedShimura3.D.trace_mul_neg geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (heights_statement n)
theorem linear_input_of_heights (n : AssemblyContext) : SpecialSubvarietyAxioms :=
  MixedShimura3.L.assemble_mixed_locus_properties geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n)
theorem model_input (n : AssemblyContext) : ProductModelAndOrbitCriterion :=
  MixedShimura3.M.product_model_criterion geometric_arithmetic_inputs
theorem height_reduction_of_model (n : AssemblyContext) : SliceDimensionReduction :=
  MixedShimura3.LevelStructure4.slice_dimension_reduction geometric_arithmetic_inputs lie_and_local_inputs (model_input n)
theorem lie_input_of_heights (n : AssemblyContext) : SpecialLocalParametrization :=
  MixedShimura3.LocalUniformization.local_statement_of_inputs geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n)
theorem model_compatibility (n : AssemblyContext) : CoordinateComparisonAndActionGraphs :=
  MixedShimura3.M.coordinate_comparison_holds geometric_arithmetic_inputs lie_and_local_inputs
theorem lie_input_of_height_consequence (n : AssemblyContext) : LocalFinitenessOfTranslates :=
  MixedShimura3.LocalUniformization.local_finiteness_of_translates geometric_arithmetic_inputs lie_and_local_inputs (height_consequence n)
theorem auxiliary_geometric_input (n : AssemblyContext) : ClosedPullbackFromCombinedDomain :=
  MixedShimura3.keyEstimate.closedPullback_of_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (BundledAxiomProjections.derived_analytic_input ⟨⟩) (BundledAxiomProjections.lambda_bounds_hold ⟨⟩) (BundledAxiomProjections.analytic_uniformization_conjugation ⟨⟩) (HermitianTransfer.AnalyticFrames.left_supplement_of_base InputAssembly.domain_points_have_hermitian_lifts InputAssembly.jet_block_map_eq_top)
theorem optimal_subvariety_input (n : AssemblyContext) : LevelSaturatedSlicesClosed :=
  MixedShimura2.LevelSaturatedSlices.level_saturated_slices_proof geometric_arithmetic_inputs
theorem combined_height_input (n : AssemblyContext) : CountableFieldSliceGrowthBound :=
  MixedShimura3.LevelStructure4.countable_field_slice_growth_bound geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n) (linear_input_of_heights n) (lie_input_of_heights n) (model_compatibility n) (auxiliary_geometric_input n) (optimal_subvariety_input n)
theorem height_reduction_result (n : AssemblyContext) : SliceSubvarietyAndDimension :=
  (height_reduction_of_model n) (height_consequence n) (linear_input_of_heights n) (lie_input_of_heights n) (model_compatibility n) (lie_input_of_height_consequence n) (combined_height_input n)
theorem model_height_consequence (n : AssemblyContext) : FamilyCriterionAndCountableCover :=
  MixedShimura3.LevelStructure4.family_criterion_countable_cover geometric_arithmetic_inputs lie_and_local_inputs (height_consequence n) (linear_input_of_heights n) (model_input n) (height_reduction_result n)
theorem base_structure_input (n : AssemblyContext) : coordinateEmbeddingExists :=
  MixedShimura3.S.coordinate_embedding_exists geometric_arithmetic_inputs auxiliary_generator_inputs
theorem derived_linear_input (n : AssemblyContext) : embeddingDomainCorrespondence :=
  MixedShimura3.EmbeddingDomains.embedding_domain_correspondence2 geometric_arithmetic_inputs lie_and_local_inputs (linear_input_of_heights n)
theorem structural_identity (n : AssemblyContext) : domainAutomorphismProperties :=
  MixedShimura3.S.isAut_unipotent_real
theorem coefficient_input (n : AssemblyContext) : convexFrameParametrization :=
  MixedShimura3.S.ChartAmalgamation.convex_frame_parametrization
theorem product_coefficient_result (n : AssemblyContext) : formClosureAndSeparation :=
  MixedShimura3.productCoeff.automorphic_separation_main (ZilberPinkAssembly2.degree_structure_data ⟨⟩) (coefficient_input n) (structural_identity n)
theorem projective_variety_input (n : AssemblyContext) : compatibleLevelsExist :=
  MixedShimura3.ProjectiveVarieties2.group_compatibility_of_lifts geometric_arithmetic_inputs lie_and_local_inputs
theorem structural_consequence (n : AssemblyContext) : CoordinateClosedImpliesGrowthClosed :=
  MixedShimura3.EmbeddingCompatibility.coordinate_closed_implies_growth_closed (structural_identity n) geometric_arithmetic_inputs lie_and_local_inputs
theorem denominator_input (n : AssemblyContext) : ThetaHeightBoundOfGeneratingSet :=
  MixedShimura3.PeriodFrames.den geometric_arithmetic_inputs lie_and_local_inputs (structural_identity n)
theorem denominator_companion (n : AssemblyContext) : polynomialFrameExists :=
  MixedShimura3.PeriodFrames.assemble_polynomial_frame_result geometric_arithmetic_inputs lie_and_local_inputs (structural_identity n)
theorem base_denominator_consequence (n : AssemblyContext) : linearPeriodDecomposition :=
  MixedShimura3.PeriodFrames.imag_part_invariant_aut geometric_arithmetic_inputs (structural_identity n)
theorem combined_lie_result (n : AssemblyContext) : FormClosedImpliesCoordinateClosed :=
  MixedShimura3.LocalUniformization.assembly_of_chart_inputs geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n) (height_consequence n) (lie_input_of_height_consequence n) (model_input n) (model_compatibility n) (height_reduction_result n) (derived_linear_input n) (structural_identity n) (product_coefficient_result n) (denominator_input n) (denominator_companion n) (base_denominator_consequence n)
theorem combined_structure_result (n : AssemblyContext) : distinguishedSetsAreSubvarieties :=
  MixedShimura3.Sc.distinguished_sets_are_subvarieties geometric_arithmetic_inputs lie_and_local_inputs (LocalUniformization.anchor geometric_arithmetic_inputs) (heights_statement n) (height_consequence n) (lie_input_of_height_consequence n) (model_compatibility n) (height_reduction_result n) (structural_identity n) (projective_variety_input n) (denominator_input n) (denominator_companion n) (base_denominator_consequence n) (product_coefficient_result n) (base_structure_input n) (derived_linear_input n)
theorem parameter_reduction (n : AssemblyContext) : SchemeSpecializationReduction :=
  MixedShimura3.ThetaConjugacy.transcendence_assembly geometric_arithmetic_inputs lie_and_local_inputs
theorem conjugation_height_input (n : AssemblyContext) : FundamentalSetCover :=
  MixedShimura3.D.reduction_input_holds geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs
theorem auxiliary_lie_input (n : AssemblyContext) : AnalyticCountableUnionCriterion :=
  MixedShimura3.LocalUniformization.countable_union_statement geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n)
theorem auxiliary_linear_input (n : AssemblyContext) : BoundedComplexityFiniteness :=
  MixedShimura3.L.assemble_mixed_locus_bounds geometric_arithmetic_inputs lie_and_local_inputs
theorem auxiliary_height_input (n : AssemblyContext) : SpecialPointDensity :=
  MixedShimura3.LevelStructure4.special_points_assembly geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n)
theorem parameter_conjugation_input (n : AssemblyContext) : SpecialThetaRatiosAlgebraic :=
  MixedShimura3.ThetaConjugacy.isAlgebraic_of_galois_equivariant geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs
theorem uniform_parameter_input (n : AssemblyContext) : ∀ S, SchemeConjugationCompatibility S :=
  fun S => MixedShimura3.ThetaConjugacy.scheme_conjugation_compatibility geometric_arithmetic_inputs auxiliary_generator_inputs S
theorem parameter_reduction_result (n : AssemblyContext) : ∀ S, SchemeSpecializationData S :=
  fun S => (parameter_reduction n) auxiliary_generator_inputs.conj (height_consequence n) (conjugation_height_input n) (linear_input_of_heights n) (lie_input_of_heights n) (auxiliary_lie_input n) (auxiliary_linear_input n) (model_input n) (model_compatibility n) (height_reduction_result n) (auxiliary_height_input n) (parameter_conjugation_input n) S ((uniform_parameter_input n) S)
theorem zilber_pink_reduction (n : AssemblyContext) : ConclusionFromSpecialSet :=
  (local_product_reduction n) lie_and_local_inputs.base (height_consequence n) (linear_input_of_heights n) (model_height_consequence n) (base_structure_input n) (derived_linear_input n) (structural_identity n) (product_coefficient_result n) (projective_variety_input n) (structural_consequence n) (combined_lie_result n) (combined_structure_result n) (parameter_reduction_result n)
theorem three_term_reduction (n : AssemblyContext) : FinalLiftAssembly :=
  MixedShimura3.uniform_family_holds
theorem three_term_bound_distinct (n : AssemblyContext) : uniformLevelBound :=
  MixedShimura3.core_of_theta_comparison_and_special_of_geometric_inputs geometric_arithmetic_inputs.G geometric_arithmetic_inputs.k
theorem three_term_companion (n : AssemblyContext) : optFiniteOfCoreAndLift :=
  MixedShimura3.finiteness_proof geometric_arithmetic_inputs.G geometric_arithmetic_inputs.k
theorem model_comparison_reduction (n : AssemblyContext) : ComparisonAssembly :=
  MixedShimura3.orbit_slice_statement_of_inputs geometric_arithmetic_inputs (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩)
theorem linear_height_consequence (n : AssemblyContext) : LiftDimensionFormula :=
  MixedShimura3.L.assemble_doubled_locus_consequence geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n)
theorem geometric_reduction_of_heights (n : AssemblyContext) : GeometryFromTransportAndInverse :=
  MixedShimura3.assemble_mixed_model_consequence geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n) (lie_input_of_heights n) (model_input n)
theorem eq_zero_of_zsmul_eq_zero2 (n : AssemblyContext) : ProductCompatibility4 :=
  MixedShimura3.T.eq_zero_of_zsmul_eq_zero geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (linear_input_of_heights n)
theorem torsion_consequence (n : AssemblyContext) : ProductCorrespondenceClosedOverField :=
  MixedShimura3.T.consequence_of_branch_hypotheses geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (linear_input_of_heights n) (model_compatibility n) (height_reduction_result n) (auxiliary_height_input n) (eq_zero_of_zsmul_eq_zero2 n)
theorem base_linear_height_input (n : AssemblyContext) : ProjectionDimensionBound :=
  MixedShimura3.L.second_coordinate_slice_properties geometric_arithmetic_inputs (heights_statement n)
theorem atlas_linear_result (n : AssemblyContext) : CurveTranscendenceBound :=
  MixedShimura3.A.curve_transcendence_of_inputs geometric_arithmetic_inputs lie_and_local_inputs o.atlas o.en (linear_input_of_heights n) (auxiliary_lie_input n) (base_linear_height_input n)
theorem atlas_geometric_result (n : AssemblyContext) : EventualDomainAndChartBounds :=
  MixedShimura3.G.eventual_domain_and_chart_bounds geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (A.indexEmbed lie_and_local_inputs) (heights_statement n) o.atlas o.flow_dimension_from_factorization (height_consequence n) (linear_input_of_heights n) (lie_input_of_heights n) (auxiliary_lie_input n) (model_compatibility n) (height_reduction_result n) (model_height_consequence n) (torsion_consequence n) (atlas_linear_result n)
theorem geometric_reduction_result (n : AssemblyContext) : OptimalFiniteness2 :=
  (geometric_reduction_of_heights n) (height_consequence n) (linear_input_of_heights n) (auxiliary_lie_input n) (model_compatibility n) (height_reduction_result n) (model_height_consequence n) (atlas_geometric_result n)
theorem model_state_input (n : AssemblyContext) : ProductModelCriterion :=
  MixedShimura3.M.stateAt
theorem combined_model_state_result (n : AssemblyContext) : SliceCorrespondenceWithDimension :=
  MixedShimura3.refinement_of_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (heights_statement n) (height_consequence n) (linear_input_of_heights n) (linear_height_consequence n) (model_state_input n) (model_input n) (parameter_conjugation_input n) (torsion_consequence n) (model_height_consequence n) (height_reduction_result n)
theorem model_comparison_result (n : AssemblyContext) : LiftFamilyComparison :=
  (model_comparison_reduction n) (height_consequence n) (linear_input_of_heights n) (linear_height_consequence n) (height_reduction_result n) (model_height_consequence n) (geometric_reduction_result n) (combined_model_state_result n)
theorem conjugation_reduction (n : AssemblyContext) : SpecialLiftAssembly :=
  MixedShimura3.input_of_height_bound geometric_arithmetic_inputs lie_and_local_inputs (ZilberPinkAssembly2.iterated_contraction ⟨⟩) (ZilberPinkAssembly2.common_shared_consequence2 ⟨⟩)
theorem conjugation_reduction_result (n : AssemblyContext) : LiftFamilySpecial :=
  (conjugation_reduction n) auxiliary_generator_inputs.conj (height_consequence n) (conjugation_height_input n) (linear_input_of_heights n) (auxiliary_linear_input n) (linear_height_consequence n) (height_reduction_result n) (uniform_parameter_input n) (combined_model_state_result n)
theorem state_reduction (n : AssemblyContext) : ArithmeticLiftAssembly :=
  MixedShimura3.ThetaConjugacy.theta_field_transfer_of_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs
theorem state_reduction_result (n : AssemblyContext) : LiftFamilyArithmetic :=
  (state_reduction n) (linear_input_of_heights n) (model_state_input n) (model_compatibility n) (height_reduction_result n)
theorem three_term_reduction_result (n : AssemblyContext) : SpecialConclusionAssembly :=
  (three_term_reduction n) (three_term_bound_distinct n) (three_term_companion n) (model_comparison_result n) (conjugation_reduction_result n) (state_reduction_result n)
theorem joint_height_input (n : AssemblyContext) : integralBaseChangeFinite :=
  MixedShimura3.D.finite_integralChange_cover geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs
theorem base_joint_input (n : AssemblyContext) : integralChangeProduct :=
  MixedShimura3.D.product_integralChange_input geometric_arithmetic_inputs auxiliary_generator_inputs
theorem joint_reduction (n : AssemblyContext) : CountingAndFamilyBoundReduction :=
  MixedShimura3.J.counting_family_reduction geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (lie_input_of_heights n) (joint_height_input n) (base_joint_input n)
theorem joint_conjugation_input (n : AssemblyContext) : ExpansionContextExists :=
  MixedShimura3.D.main_reduction auxiliary_generator_inputs
theorem joint_atlas_result (n : AssemblyContext) : CurveCriterionForLift :=
  MixedShimura3.J.curve_criterion_of_inputs geometric_arithmetic_inputs lie_and_local_inputs (height_consequence n) (linear_input_of_heights n) (lie_input_of_heights n) (auxiliary_lie_input n) (model_input n) (atlas_linear_result n) (height_reduction_result n)
theorem linear_lie_consequence (n : AssemblyContext) : CountingGivesAnalyticCurve :=
  MixedShimura3.N.main_counting_statement geometric_arithmetic_inputs lie_and_local_inputs (linear_input_of_heights n) (lie_input_of_heights n)
theorem joint_reduction_result (n : AssemblyContext) : ProductFamilyBoundCriterion :=
  ((joint_reduction n) (joint_conjugation_input n) (height_consequence n) (conjugation_height_input n) (linear_input_of_heights n) (auxiliary_lie_input n) (model_input n) (model_compatibility n) (height_reduction_result n) (eq_zero_of_zsmul_eq_zero2 n) (joint_atlas_result n) (linear_lie_consequence n)).2
theorem base_relation_input (n : AssemblyContext) : UniformFiberHeightBound :=
  MixedShimura3.RelationInput.hDistSwap geometric_arithmetic_inputs (BundledAxiomProjections.special_valuation_bound ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.lie_analytic_base ⟨⟩ | with_reducible exact BundledAxiomProjections.special_place_extension ⟨⟩) (ZilberPinkAssembly2.optimal_subvariety_sections ⟨⟩) (BundledAxiomProjections.special_valuation_input ⟨⟩) (BundledAxiomProjections.special_derivation_bounded_relations ⟨⟩) (BundledAxiomProjections.special_derivation_input ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.aux_certificate_assembly ⟨⟩ | with_reducible exact BundledAxiomProjections.special_kernel_bound ⟨⟩) (BundledAxiomProjections.special_kernel_input ⟨⟩) (BundledAxiomProjections.special_lifting_input ⟨⟩)
theorem congruence_relation_input (n : AssemblyContext) : ThetaHeightComparison :=
  MixedShimura3.RelationInput.assemble_theta_level_estimates geometric_arithmetic_inputs lie_and_local_inputs o.level2 o.theta_congruence_up_to_sign
theorem combined_relation_input2 (n : AssemblyContext) : FiberConditionOfNoLift :=
  MixedShimura3.fiber_condition_of_inputs geometric_arithmetic_inputs lie_and_local_inputs (heights_statement n) (height_consequence n) (linear_input_of_heights n) (base_linear_height_input n) (model_compatibility n) (model_input n) (height_reduction_result n)
theorem joint_relation_consequence (n : AssemblyContext) : CountingImpliesPositiveDimensionalLift :=
  ((joint_reduction n) (joint_conjugation_input n) (height_consequence n) (conjugation_height_input n) (linear_input_of_heights n) (auxiliary_lie_input n) (model_input n) (model_compatibility n) (height_reduction_result n) (eq_zero_of_zsmul_eq_zero2 n) (joint_atlas_result n) (linear_lie_consequence n)).1
theorem residue_family_reduction (n : AssemblyContext) : R.MainStepReduction2 :=
  MixedShimura3.R.C.height_gap_alternative_of_bounds
theorem weighted_height_reduction (n : AssemblyContext) : R.AuxReduction :=
  MixedShimura3.R.C.final_assembly4 (ZilberPinkAssembly2.atom_frobenius_input ⟨⟩) (ZilberPinkAssembly2.horizontal_points ⟨⟩) (ZilberPinkAssembly2.atom_star ⟨⟩) (ZilberPinkAssembly2.relation_condition4 ⟨⟩) (ZilberPinkAssembly2.frobenius_relation_consequence ⟨⟩) (ZilberPinkAssembly2.frobenius_atom_consequence ⟨⟩) (ZilberPinkAssembly2.prime_ideal_input ⟨⟩) (ZilberPinkAssembly2.height_unit_base ⟨⟩) (ZilberPinkAssembly2.frame_from_lie_and_n ⟨⟩)
theorem weighted_height_input (n : AssemblyContext) : CartanTransferAlongBracket :=
  MixedShimura3.EffectiveDivisibility.double_bracket_compatibility (ZilberPinkAssembly2.aux_generator_setup ⟨⟩) (ZilberPinkAssembly2.aux_generator_field ⟨⟩) (ZilberPinkAssembly2.aux_cover_assembly ⟨⟩)
theorem canonical_height_reduction (n : AssemblyContext) : R.MainReduction10 :=
  MixedShimura3.R.level_bound (ZilberPinkAssembly2.cast_val_dvd ⟨⟩) (ZilberPinkAssembly2.height_shift_estimate ⟨⟩) (ZilberPinkAssembly2.height_unit_base ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.coordinate_selection_consequence ⟨⟩ | with_reducible exact ZilberPinkAssembly2.coordinate_selection_height ⟨⟩) (ZilberPinkAssembly2.height_unit_combined ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.optimal_subvariety_base ⟨⟩ | with_reducible exact ZilberPinkAssembly2.ultralimit_filtration ⟨⟩) (ZilberPinkAssembly2.joint_expansion_height ⟨⟩) (ZilberPinkAssembly2.rescale_unit ⟨⟩) (ZilberPinkAssembly2.joint_index_input ⟨⟩) (ZilberPinkAssembly2.joint_rescale_input ⟨⟩) (ZilberPinkAssembly2.rounded_average ⟨⟩) (ZilberPinkAssembly2.joint_rounding_input ⟨⟩) (ZilberPinkAssembly2.number_field_sl2_input ⟨⟩)
theorem canonical_height_aux_reduction (n : AssemblyContext) : R.GeometryFromTransportAndInverse :=
  MixedShimura3.R.assemble_mixed_model_consequence (ZilberPinkAssembly2.canonical_heights_holds ⟨⟩) (ZilberPinkAssembly2.frame_n_consequence ⟨⟩) (ZilberPinkAssembly2.frame_lie_n_bound ⟨⟩) (ZilberPinkAssembly2.defect_ideal ⟨⟩) (ZilberPinkAssembly2.number_field_sl2_input ⟨⟩) (ZilberPinkAssembly2.joint_approximation ⟨⟩) (ZilberPinkAssembly2.bool_indicator ⟨⟩) (ZilberPinkAssembly2.sl2_height_bound ⟨⟩) (ZilberPinkAssembly2.sl2_weight_input ⟨⟩) (ZilberPinkAssembly2.mono_element ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.sl2_eigen_input ⟨⟩ | with_reducible exact BundledAxiomProjections.uniform_height_of_prelim_auxiliary ⟨⟩) (ZilberPinkAssembly2.sl2_kernel_input ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.sl2_assembly ⟨⟩ | with_reducible exact BundledAxiomProjections.uniform_height_combination ⟨⟩) (ZilberPinkAssembly2.sl2_column_consequence ⟨⟩) (ZilberPinkAssembly2.sl2_auxiliary ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.growth_placement_height ⟨⟩ | with_reducible exact BundledAxiomProjections.uniform_height_or_subspace_main ⟨⟩) (by first | with_reducible exact ZilberPinkAssembly2.n_side_input ⟨⟩ | with_reducible exact ZilberPinkAssembly2.sl2_n_side ⟨⟩ | with_reducible exact BundledAxiomProjections.bounded_frobenius_prime ⟨⟩) (ZilberPinkAssembly2.sl2_gram_consequence ⟨⟩)
theorem canonical_height_aux_input (n : AssemblyContext) : StabilizerSubspaceBound :=
  MixedShimura3.EffectiveDivisibility.centralizer_divisibility_bound (ZilberPinkAssembly2.frame_from_lie_and_n ⟨⟩)
theorem canonical_height_aux_result (n : AssemblyContext) : R.FinitenessStatement2 :=
  (canonical_height_aux_reduction n) (canonical_height_aux_input n)
theorem canonical_heights (n : AssemblyContext) : R.CanonicalHeights2 :=
  (canonical_height_reduction n) (canonical_height_aux_result n)
theorem weighted_height_result (n : AssemblyContext) : R.SchemeClassFromZeroBound :=
  (weighted_height_reduction n) geometric_arithmetic_inputs.wt o.valuation_bound_of_height (weighted_height_input n) (canonical_heights n)
theorem residue_subspace_family_true (n : AssemblyContext) : R.ResidueSubspaceFamily true :=
  MixedShimura3.R.main_of_theta (BundledAxiomProjections.special_base_input ⟨⟩) (ZilberPinkAssembly2.global_sections ⟨⟩) (ZilberPinkAssembly2.shift_lemma_input ⟨⟩) (ZilberPinkAssembly2.combined_height_bound ⟨⟩) (ZilberPinkAssembly2.integral_conjugate ⟨⟩)
theorem residue_family_false_reduction (n : AssemblyContext) : R.otherPrimeFamilyFromInputs :=
  MixedShimura3.R.other_prime_family (ZilberPinkAssembly2.pair_height_input ⟨⟩) (ZilberPinkAssembly2.key_consistent_height ⟨⟩) (ZilberPinkAssembly2.prime_ideal_auxiliary ⟨⟩)
theorem residue_family_false_input (n : AssemblyContext) : R.jacobsonEtaleLiftsUnderLocalization :=
  MixedShimura3.R.jacobson_etale_lifts_localize (ZilberPinkAssembly2.shift_lemma_input ⟨⟩) (ZilberPinkAssembly2.frame_degree_height ⟨⟩) (ZilberPinkAssembly2.combined_height_bound ⟨⟩) (ZilberPinkAssembly2.pair_model_property ⟨⟩) (ZilberPinkAssembly2.prime_ideal_bound ⟨⟩) (ZilberPinkAssembly2.prime_ideal_n_side ⟨⟩)
theorem residue_subspace_family_false (n : AssemblyContext) : R.ResidueSubspaceFamily false :=
  (residue_family_false_reduction n) geometric_arithmetic_inputs.wt geometric_arithmetic_inputs.h0 (residue_family_false_input n)
theorem residue_result_of_parameter (n : AssemblyContext) : ∀ S, uniformKernelLevelBound S → SmallOrValuationBound S :=
  fun S e => (residue_family_reduction n) geometric_arithmetic_inputs.wt (weighted_height_result n) (residue_subspace_family_true n) (residue_subspace_family_false n) S (o.isActiveSlot S) (o.hCoordBound11 S) e
theorem matrix_parameter_reduction (n : AssemblyContext) : DiscriminantEstimateAssembly :=
  MixedShimura3.R.xLeft.discriminant_estimate_of_inputs geometric_arithmetic_inputs (ZilberPinkAssembly2.key_consistency ⟨⟩) (ZilberPinkAssembly2.paired_row_from_product ⟨⟩) o.inertia_prime_dvd_discriminant
theorem matrix_presentation_input (n : AssemblyContext) : RootDiscriminantBound :=
  MixedShimura3.MatrixPresentation.aux_statement_of_inputs geometric_arithmetic_inputs
theorem uniform_matrix_parameter_result (n : AssemblyContext) : ∀ S, HeightBoundByDiscriminant S :=
  fun S => (matrix_parameter_reduction n) o.eventual_height_le_epsilon_mul o.plus o.level2 o.is_galois_of_algebraic_alg_closed o.theta_congruence_up_to_sign (matrix_presentation_input n) S
theorem matrix_presentation_reduction (n : AssemblyContext) : FieldExtensionHeightStep :=
  MixedShimura3.MatrixPresentation.height_step_of_bundles geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (ZilberPinkAssembly2.paired_row_from_product ⟨⟩)
theorem matrix_result_of_parameter (n : AssemblyContext) : ∀ S, uniformKernelLevelBound S → InertConjugateAlternative S :=
  fun S e => (matrix_presentation_reduction n) lie_and_local_inputs.red lie_and_local_inputs.exists_cell_projection_bound auxiliary_generator_inputs.conj auxiliary_generator_inputs.m0 auxiliary_generator_inputs.k auxiliary_generator_inputs.exists_point5 auxiliary_generator_inputs.t1 o.t2 o.hEstimate13 o.zilber_pink_of_orthogonal_to_both o.all_statements_of_orthogonal_to_both auxiliary_generator_inputs.scaleChain auxiliary_generator_inputs.self_correspondence_preserves_leaves (matrix_presentation_input n) S ((residue_result_of_parameter n) S e) ((uniform_matrix_parameter_result n) S)
theorem relation_result_of_parameter (n : AssemblyContext) : ∀ S, uniformKernelLevelBound S → PolynomialBoundOrSmallConjugate S :=
  fun S e => MixedShimura3.RelationInput.relation_bound_of_local_control geometric_arithmetic_inputs lie_and_local_inputs o.statement_of_large_index o.exists_small_admissible_lie (base_relation_input n) (congruence_relation_input n) (model_input n) (combined_relation_input2 n) (joint_relation_consequence n) S ((uniform_parameter_input n) S) ((parameter_reduction_result n) S) ((residue_result_of_parameter n) S e) ((uniform_matrix_parameter_result n) S) ((matrix_result_of_parameter n) S e) (o.hcLe2 S e)
theorem combined_result_of_parameter (n : AssemblyContext) : ∀ S, uniformKernelLevelBound S → SpecialSetConclusion S :=
  fun S e => (three_term_reduction_result n) (model_input n) (height_reduction_result n) (geometric_reduction_result n) (joint_reduction_result n) S ((parameter_reduction_result n) S) ((relation_result_of_parameter n) S e)
theorem zilber_pink_of_witness_in_context (n : AssemblyContext) : ConclusionFromUniformKernel :=
  fun h => h.elim fun S e => (zilber_pink_reduction n) (model_input n) (height_reduction_result n) ⟨S, (combined_result_of_parameter n) S e⟩
theorem zilber_pink_transfer (n : AssemblyContext) : zilberPinkTransfer :=
  MixedShimura3.C.real_zilber_pink_of_complex
theorem zilber_pink_of_exists_parameter : ConclusionFromUniformKernel := zilber_pink_of_witness_in_context ⟨⟩
theorem importedMixedShimuraZilberPink (h : ∀ S, uniformKernelLevelBound S) : ZilberPink2 := (ZilberPinkAssembly2.rank_structure ⟨⟩).elim fun S => zilber_pink_of_exists_parameter ⟨S, h S⟩
end MixedShimura3.ZilberPinkAssembly
