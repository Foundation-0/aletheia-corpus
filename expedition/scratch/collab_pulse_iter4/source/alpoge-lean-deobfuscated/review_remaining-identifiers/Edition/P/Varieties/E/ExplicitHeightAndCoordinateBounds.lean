/- Reading edition
Builds the arithmetic and search tools for the height argument, constructs Jacobian data and bounds its parameters.
Proves controlled approximation and applies the field case to obtain the counting bound for varieties of general type.
-/

import P.Varieties.A.AsymptoticRestrictionProof
import P.Varieties.S.SectionsImplyGeneralType
import P.Varieties.V.ValuativeHomogeneousLifts
import P.Varieties.G.GeneralTypeYieldsSections
import P.Varieties.P.PrimalityViaBoundedDegree
import P.Varieties.D.DefinabilityOfSectionData
import P.Varieties.D.DefinabilityOfBoundedLinearApproaches
import P.Varieties.D.DefinabilityOfProjections
import P.Varieties.D.DefinabilityOfFiltrationApproach
import P.Varieties.E.EventualLinearApproach
import P.Varieties.B.BaseChangeOfLinearApproach
import P.Varieties.N.NonarchimedeanProductBounds
import P.Varieties.E.EventualBoundedProjection
import P.Varieties.H.HeightModelFromProjection
import P.Varieties.I.IntegralModelWitnessBounds
import P.Varieties.F.FiltrationApproachAssembly
import P.Varieties.H.HeightRelationAssembly
import P.Varieties.N.NormalizingIntegralGenerators
import P.Varieties.S.SupportedRelationFromNormalization
import P.Varieties.B.BoundedProjectionHypersurface
import P.Varieties.A.AutomorphismCountOfGenericPoints
import P.Varieties.C.CountingBoundedRamificationFields
import P.Varieties.C.CountingFieldFamilies
import P.Varieties.A.AssemblingExplicitBounds
import P.Varieties.S.SecondCountingConditionProof
import P.Varieties.H.HeightInputsAndCountingConditions
import P.Varieties.P.PairedSubspaceBoundAssembly
import P.Varieties.F.FlaggedBoxBoundAssembly
import P.Varieties.G.GoodReductionMainResult
import P.Hypersurfaces.E.EffectiveHeightBoundAssembly
import P.UniformPoints.P.ProjectiveLevelAndGeneralPositionAssembly
import P.UniformPoints.S.SmoothChartsFromHyperbolicLog

open SmoothHypersurfaces2.Vojta

namespace ProjectiveVarieties2.K

theorem proof_roadmap : C.ProofRoadmap where
  gauge := C.hasFrameWitness_of_foundations
  asympRestrict := C.general_type_of_sections
  foundation := C.valuative_homogeneous_lift
  asympLift := C.sections_of_general_type
  baseTheory := C.prime_iff_prime_to_degree
  branchA := C.section_definability
  branchB := C.approach_definable_of_search
  branchC := C.projection_definable
  branchCombine := C.filtration_approach_definable
  auxBound2 := C.eventually_bounded_approach
  auxHeight3 := C.approach_base_change_iff
  auxDegree := C.product_bound_of_foundations
  auxSize := C.eventually_bounded_projection
  auxCount := C.projection_height_model
  auxFinite := C.integral_model_witnesses_of_foundations
  completeness := C.filtration_yields_approach
  combine5 := C.integral_model_height_relation
  joint := C.normalized_integral_generators
  jointInput2 := C.bounded_relation_with_support
  finiteness2 := C.exists_bounded_projection_of_inputs
  tailBound2 := C.automorphism_count_bound
  explicitConst := C.bounded_ramification_field_count
  explicitBound := C.family_count_by_fields
  effective := C.combined_explicit_bounds_of_counts
  inst := C.model_implies_derivationGenerated

theorem core_foundations_hold : C.CoreFoundations :=
  have o := to_combined_input
  have e := E.arithmetic_toolkit_holds
  have l := E.height_constants_input
  have b := B.algebraic_component_inputs
  have hB := B.imported_foundations
  have hL := l.conductorInput o e
  have hOrbit := b.areaExport hB
  have ib := b.baseExport hB
  have ge := UniformPoints2.Top.general_position_of_smooth_charts (UniformPoints2.smooth_charts_of_hyperbolic_log SmoothHypersurfaces2.explicit_bounds_of_ingredients.smoothModelMonomial)
  ⟨hB, e, hL, l.conductor o e hL (l.conductorAux o e), l.isSmooth_iff_imported o e, l.recursionAux o e, l.jacobianInput o e hL,
    l.gridAux o e (l.gridInput o e), l.gridInput o e, l.valuationInput o e, l.directionAux o e, ib, hOrbit, b.periodExport hB, b.fieldData5 hB,
    b.secondExport hB hOrbit (b.periodExport hB) (b.idempotenceCondition hB) (b.companionExport hB (b.jointExport hB ib)) (b.dualExport hB),
    height_estimates_input.uniformBound4 o uniform_bound_inputs_holds hB.patchData, height_estimates_input.patchCompatibility o uniform_bound_inputs_holds (height_estimates_input.directionsBound o) hB.patchData,
    SmoothHypersurfaces2.algebraic_component_inputs.traceDual o.heightInput, SmoothHypersurfaces2.field_and_counting_inputs.hull SmoothHypersurfaces2.field_and_counting_inputs.hullInput, ge.1, ge.2.2⟩

theorem search_foundations_hold : C.SearchFoundations :=
  have f := E.definability_toolkit_holds
  have l := E.height_constants_input
  ⟨f, l.searchInput f, l.searchAux f, l.jointSearchAux f (l.searchInput f) (l.searchAux f)⟩

theorem height_tail_compactness_consequence : JacobianDataOfFrames :=
  eventually_certificate_of_cells E.arithmetic_toolkit_holds.sized E.arithmetic_toolkit_holds.diagonalRestriction (cell_decomposition_from_height_tails ArithmeticCore.ImportedLogarithmicSpecialAck.local_normal_crossing_frame SmoothHypersurfaces2.explicit_bounds_of_ingredients.compactness)

theorem point_bound_consequence : JacobianParameterHeightBound := primrec_parameter_height_bound arithmetic_computability word_polynomial_bounds (log_height_le_of_bounded_relation word_polynomial_bounds) (log_height_bound_of_local_estimates E.arithmetic_toolkit_holds.valuationCriterion) ArithmeticCore.PointBounds2.explicit_tangent_and_radical_bounds

end ProjectiveVarieties2.K

namespace ProjectiveVarieties2.HeightResults

theorem controlled_approximation : ControlledApproximation :=
  have z := SmoothHypersurfaces2.explicit_bounds_of_ingredients
  K.PairedSubspaceBounds.weightedPerturbation_of_inputs to_combined_input E.arithmetic_toolkit_holds E.definability_toolkit_holds E.height_constants_input (irred_of_directions_included to_combined_input) (valuation_model_implications.stabilizer4 to_combined_input.linearSubst4)
    (valuation_model_implications.stabilizerInput to_combined_input.toFormLaws to_combined_input.tangentInput) ⟨matrix_traced_height_zero2, chart_cover_of_implications SmoothHypersurfaces2.algebraic_component_inputs (analytic_component_inputs.primaryReduction z.slopeOneCover
      (ArithmeticCore.Hyperbolic2.hyperbolicity_proof_steps.paired_pointwise_condition z.pointwiseInput z.exists_local_sheets_of_covering)) equation_law_implications algebraic_component_inputs,
      uniform_frame_exists SmoothHypersurfaces2.algebraic_component_inputs ProjectiveVarieties2.compactness_consequences.1 (SmoothHypersurfaces2.OperatorModel.schwarz_disk_bound_of_support_rules SmoothHypersurfaces2.OperatorModel.log_support_rules) ProjectiveVarieties2.compactness_consequences.2 equation_law_implications algebraic_component_inputs, K.height_tail_compactness_consequence⟩
    main_results2.1 K.rational_frame_integrality K.point_bound_consequence B.imported_foundations.etaInput B.imported_foundations.additionLawsExistIff F.good_reduction_main

theorem importedLogarithmicGeneralBound : FieldCase2.ImportedGeneralCase := (F.cases_of_input_bound B.imported_foundations.additionLawsExistIff F.good_reduction_main).2.2
  (K.GeneralPosition2.combine_explicit_coordinate_bounds K.core_foundations_hold K.search_foundations_hold K.proof_roadmap (E.height_constants_input.search E.definability_toolkit_holds) B.integral_log_tensor_expansion K.rational_frame_integrality K.height_tail_compactness_consequence K.point_bound_consequence)

theorem count2 : GeneralTypeCase2.Count2 := (G.cases_of_input_bound K.general_type_estimate_input K.general_type_chart_input).1 importedLogarithmicGeneralBound

end ProjectiveVarieties2.HeightResults
