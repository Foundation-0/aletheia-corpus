/- Reading edition
Assembles the full chain of hypothesis bundles, each stage proved from the previous one,
and concludes completeness, comparability of heights and existence of the normalised
height function.
-/

import P.Arithmetic.L.LargeDegreeDivisorApproximation
import P.Arithmetic.R.RamificationGenusFormula
import P.Arithmetic.V.ValuationExtensionAndCompactness
import P.Arithmetic.R.RatioSubringCoversOfValuations
import P.Arithmetic.G.GoodChartAlgebraicProperties
import P.Arithmetic.B.BoundedFibersOfGeneratedRings
import P.Arithmetic.B.BasicGenerationOfResidueData
import P.Arithmetic.C.ClosureFromBasicGeneration
import P.Arithmetic.F.FrameFromClosure
import P.Arithmetic.L.LatticeFinitenessViaDualBases
import P.Arithmetic.D.DerivationsOnValuationRings
import P.Arithmetic.P.ParameterLocalRingProperties
import P.Arithmetic.L.LocalRingBranchPlaceRealization
import P.Arithmetic.L.LocalityFromBasisBounds
import P.Arithmetic.F.FullPairWitnessFromLocality
import P.Arithmetic.D.DivisorSpecializationAndPoleTwists
import P.Arithmetic.G.GenusBoundViaCompatibleSections
import P.Arithmetic.G.GenusCountClosingCondition
import P.Arithmetic.L.LiftFromAdmissibleZeta
import P.Arithmetic.F.FinitePointsFromLift
import P.Arithmetic.R.ResidueLiftingAndLocalParameters
import P.Arithmetic.C.CommonTranscendentalParameter
import P.Arithmetic.S.SemistableReductionStep
import P.Arithmetic.C.ChangeOfDerivationsFromSemistability
import P.Arithmetic.B.BoundedPrimitiveDifferentialModels
import P.Arithmetic.I.IntegralPlaneChartExistence
import P.Arithmetic.B.BranchDivisorsAndSpecializationData
import P.Arithmetic.I.IntegralPowerBasesWithUnitDiscriminant
import P.Arithmetic.D.DivisorSplittingWithIntegralResidues
import P.Arithmetic.U.UniformGroupLawsFromGeneration
import P.Arithmetic.C.ChartIntegralClosureAndCoefficientTests
import P.Arithmetic.T.TensorGluingOfTwoCharts
import P.Arithmetic.F.FiniteAtlasFromWeightedSpans
import P.Arithmetic.V.VarietyChartAndMorphismExistence
import P.Arithmetic.C.ChartRingDerivationsAndEtaleEquations
import P.Arithmetic.A.AtlasSpaceExistence
import P.Arithmetic.F.FiberConnectednessByAffineCharts
import P.Arithmetic.N.NodalDifferentialExistence
import P.Arithmetic.E.EtaleMarkingFromChartAtlas
import P.Arithmetic.L.LogAmplePresentationFromCharts
import P.Arithmetic.M.MarkedCurveFiberRealization
import P.Arithmetic.F.FunctionFieldGeneratorsWithDegreeBounds
import P.Arithmetic.C.CoefficientSizeTransferAcrossPlaces
import P.Arithmetic.S.SeparableSpecializationOfCurves
import P.Arithmetic.G.GenericSequenceFromNoetherianSpecialization
import P.Arithmetic.D.DescentOfSplittingsToNumberFields
import P.Arithmetic.C.CompletenessFromHeightFamilies
import P.Arithmetic.S.SmoothCurveHeightComparability
import P.Curves.U.UniformMordellBoundsFromFiniteFamilies

namespace ArithmeticCore.Pipeline

theorem holds_base : HypBase := ⟨⟩

theorem holds_combination_system : HypCombinationSystem := ⟨holds_base, large_degree_formula_and_approx holds_base⟩

theorem holds_fiber_cardinality : HypFiberCardinality := ⟨holds_combination_system, ramification_genus_formula holds_combination_system⟩

theorem holds_valuation_compactness : HypValuationCompactness := ⟨holds_fiber_cardinality, valuation_extension_and_compactness holds_fiber_cardinality⟩

theorem holds_tensor_cone : HypTensorCone := ⟨holds_valuation_compactness, tensor_cone_of_compactness holds_valuation_compactness⟩

theorem holds_free_coordinates : HypFreeCoordinates := ⟨holds_tensor_cone, good_chart_algebraic_properties holds_tensor_cone⟩

theorem holds_bounded_fibers : HypBoundedFibers := ⟨holds_free_coordinates, bounded_fibers_of_free_coordinates holds_free_coordinates⟩

theorem holds_basic_generated : HypBasicGenerated := ⟨holds_bounded_fibers, basic_generated_holds holds_bounded_fibers⟩

theorem holds_closure : HypClosure := ⟨holds_basic_generated, closure_of_basic_generated holds_basic_generated⟩

theorem holds_frame : HypFrame := ⟨holds_closure, frame_of_closure holds_closure⟩

theorem holds_scaled_periods : HypScaledPeriods := ⟨holds_frame, scaled_periods_of_frame holds_frame⟩

theorem holds_derivation_reduction : HypDerivationReduction := ⟨holds_scaled_periods, residue_derivation_of_valuation_data holds_scaled_periods⟩

theorem holds_valuation_bounds : HypValuationBounds := ⟨holds_derivation_reduction, parameter_local_ring_properties holds_derivation_reduction⟩

theorem holds_basis_bounds : HypBasisBounds := ⟨holds_valuation_bounds, local_ring_branch_place_realization holds_valuation_bounds⟩

theorem holds_locality : HypLocality := ⟨holds_basis_bounds, locality_of_basis_bounds holds_basis_bounds⟩

theorem holds_full_pair_witness : HypFullPairWitness := ⟨holds_locality, full_pair_witness_of_locality holds_locality⟩

theorem holds_regular_functions : HypRegularFunctions := ⟨holds_full_pair_witness, divisor_specialization_properties holds_full_pair_witness⟩

theorem holds_genus_bound : HypGenusBound := ⟨holds_regular_functions, genus_bound_of_regular_functions holds_regular_functions⟩

theorem holds_admissible_zeta : HypAdmissibleZeta := ⟨holds_genus_bound, admissible_zeta_of_hypothesis holds_genus_bound⟩

theorem holds_lift : HypLift := ⟨holds_admissible_zeta, lift_of_admissible_zeta holds_admissible_zeta⟩

theorem holds_finite_points : HypFinitePoints := ⟨holds_lift, transcendental_specialization_of_extension holds_lift⟩

theorem holds_residue_gluing : HypResidueGluing := ⟨holds_finite_points, residue_lifting_and_parameters holds_finite_points⟩

theorem holds_finite_union_of_residual_loci : HypFiniteUnionOfResidualLoci := ⟨holds_residue_gluing, exists_common_parameter_of_finite holds_residue_gluing⟩

theorem holds_semistable : HypSemistable := ⟨holds_finite_union_of_residual_loci, semistable_of_serre_uniformity holds_finite_union_of_residual_loci⟩

theorem holds_change_of_derivations : HypChangeOfDerivations := ⟨holds_semistable, change_of_derivations_of_semistable holds_semistable⟩

theorem holds_primitive_model : HypPrimitiveModel := ⟨holds_change_of_derivations, primitive_model_of_change_of_derivations holds_change_of_derivations⟩

theorem holds_monic_generating_model : HypMonicGeneratingModel := ⟨holds_primitive_model, exists_integral_plane_chart holds_primitive_model⟩

theorem holds_imported_charts : HypImportedCharts := ⟨holds_monic_generating_model, nodal_specialization_and_charts holds_monic_generating_model⟩

theorem holds_support_point : HypSupportPoint := ⟨holds_imported_charts, support_point_of_imported_charts holds_imported_charts⟩

theorem holds_generation : HypGeneration := ⟨holds_support_point, generation_of_integral_splitting holds_support_point⟩

theorem holds_group_laws : HypGroupLaws := ⟨holds_generation, uniform_group_laws_of_generation holds_generation⟩

theorem holds_concrete_estimates : HypConcreteEstimates := ⟨holds_group_laws, chart_closure_and_integrality_test holds_group_laws⟩

theorem holds_lattice_estimate : HypLatticeEstimate := ⟨holds_concrete_estimates, lattice_estimate_of_concrete_estimates holds_concrete_estimates⟩

theorem holds_finite_atlas : HypFiniteAtlas := ⟨holds_lattice_estimate, finite_atlas_of_lattice_estimate holds_lattice_estimate⟩

theorem holds_projective_charts : HypProjectiveCharts := ⟨holds_finite_atlas, variety_chart_and_morphism_existence holds_finite_atlas⟩

theorem holds_chart_ring : HypChartRing := ⟨holds_projective_charts, chart_ring_of_projective_charts holds_projective_charts⟩

theorem holds_atlas_space : HypAtlasSpace := ⟨holds_chart_ring, atlas_space_of_chart_ring holds_chart_ring⟩

theorem holds_geometric_connectedness : HypGeometricConnectedness := ⟨holds_atlas_space, connected_fibers_of_chart_criterion holds_atlas_space⟩

theorem holds_nodal_differential : HypNodalDifferential := ⟨holds_geometric_connectedness, nodal_differential_existence holds_geometric_connectedness⟩

theorem holds_etale_marking : HypEtaleMarking := ⟨holds_nodal_differential, etale_marking_of_nodal_differential holds_nodal_differential⟩

theorem holds_log_ample : HypLogAmple := ⟨holds_etale_marking, log_ample_of_etale_marking holds_etale_marking⟩

theorem holds_model_refinement : HypModelRefinement := ⟨holds_log_ample, marked_curve_fiber_realization holds_log_ample⟩

theorem holds_uniform_model_bounds : HypUniformModelBounds := ⟨holds_model_refinement, bounded_generators_of_divisor_data holds_model_refinement⟩

theorem holds_coefficient_transfer : HypCoefficientTransfer := ⟨holds_uniform_model_bounds, coefficient_transfer_of_model_bounds holds_uniform_model_bounds⟩

theorem holds_specialization : HypSpecialization := ⟨holds_coefficient_transfer, separable_specialization_of_transfer holds_coefficient_transfer⟩

theorem holds_generic_sequence : HypGenericSequence := ⟨holds_specialization, transcendental_image holds_specialization⟩

theorem holds_all_stages : HypDescent := ⟨holds_generic_sequence, valuation_domination_of_generic_sequence holds_generic_sequence⟩

end ArithmeticCore.Pipeline

namespace ArithmeticCore.SmoothCurveData

theorem importedComplete : Complete2 := Pipeline.complete_of_descent_hypotheses Pipeline.holds_all_stages

theorem importedComparable : Comparable2 := Pipeline.smooth_curve_comparable Pipeline.holds_all_stages

theorem importedPsiExists : PsiExists2 := uniform_comparison_of_complete_family importedComplete importedComparable importedSplittingProperties

theorem importedPsiOfOne : PsiOfOne2 := presentation_transfer_of_comparable importedComparable importedSplittingProperties

end ArithmeticCore.SmoothCurveData
