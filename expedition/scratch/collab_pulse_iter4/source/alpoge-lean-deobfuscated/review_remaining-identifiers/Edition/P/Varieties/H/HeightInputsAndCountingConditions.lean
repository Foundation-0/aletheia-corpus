/- Reading edition
Combines chart and height data to establish computable model finiteness, birational Szpiro results and the special
case bound. The general type conclusions are finiteness up to equivalence and generation by derivations from a model.
-/

import P.Varieties.L.LogTensorExpansionDescent
import P.Varieties.D.DenseGroupActionSpecialization
import P.Varieties.I.IntegralHomogeneousGeneratorsAfterMove
import P.Varieties.U.UniformProjectionSpecialization
import P.Varieties.G.GenericFamilySpanTransport
import P.Varieties.P.ProjectionComponentFiniteness
import P.Varieties.V.ValuationRingAtGenericPoint
import P.Varieties.D.DerivationValuationCompatibility
import P.Varieties.V.ValuationComparisonViaDerivationsPart2
import P.Varieties.N.NearIdentityAutomorphismTriviality
import P.Varieties.I.InertiaAutomorphismRigidity
import P.Varieties.G.GeneralCaseBirationalFiniteness
import P.Varieties.L.LocalRingExistenceForTuples
import P.Varieties.C.ChartExistenceFromLocalRings
import P.Varieties.C.ChartMaximalityAcrossModels
import P.Varieties.L.LocalRingInclusionFromCharts
import P.Varieties.S.SurfaceJacobianDropHolds
import P.Varieties.V.ValuativeIntegralityCriterionHolds
import P.Varieties.S.SurfaceLocalRingInclusion
import P.Varieties.C.CanonicalModelsAreGeneral
import P.Varieties.B.BirationalRepresentativeSelection
import P.Varieties.S.SecondCountingConditionProofPart2
import P.Varieties.H.HeightResultsAssembly
import P.Varieties.L.LogFrameSpecializationBounds
import P.Varieties.R.ReductionInputAssembly

open ArithmeticCore

namespace ProjectiveVarieties2.K

theorem special_case_component_input : D.SpecializationInputs where
  localData7 := D.log_tensor_descent_of_inputs
  localAction := D.action_specialization_of_density
  pairData := D.exists_integral_generators_after_move
  baseData7 := D.uniform_projection_polynomial_of_inputs
  assembleLocal := D.finite_projection_polynomials_of_inputs
  components := D.birational_finiteness_of_hypotheses
  orbitData := D.exists_valuation_of_generic_point
  closedOrbitData := D.derivations_compatible_with_valuation
  globalData := D.unique_valuation_of_derivation_bounds
  auxData4 := D.automorphism_trivial_of_inputs
  assembleGlobal := D.inertia_lifts_agree_of_inputs
  toProjectiveFiniteness := D.general_case_of_specialization_inputs

theorem general_type_chart_input : G.ChartConstructionInputs where
  basePoint := G.local_ring_exists
  chartAt := G.chart_exists_of_local_ring
  chartData5 := G.chart_maximal_of_chart_exists
  chartMap := G.local_ring_inclusion_of_charts
  residue2 := G.jacobian_strict_drop
  ambientData := G.integrality_criterion_holds
  assembleChart := G.surface_local_ring_inclusion
  pointData3 := G.canonical_implies_general
  pick := G.exists_representatives_in_family
  inst := G.model_implies_derivationGenerated

theorem general_type_estimate_input : G.GeometricInputs :=
  ⟨geometric_hypotheses_hold, height_estimates_input.directionsBound to_combined_input, height_estimates_input.patchCompatibility to_combined_input uniform_bound_inputs_holds (height_estimates_input.directionsBound to_combined_input) B.imported_foundations.patchData⟩

theorem birational_compactness_input : B.SpecializedRatioHeightBound := specialized_ratio_height_bound rational_frame_integrality ProjectiveVarieties2.compactness_consequences.1.frameHeightBound

theorem special_case_height_input : D.FramedHeightBoundHolds := log_frame_bound_of_frames rational_frame_integrality (D.bounded_coefficients_of_frames to_combined_input ImportedLogarithmicSpecialAck.frames_of_log_jacobian_bounds B.adjoin_height_control
  (D.local_derivation_estimates_of_inputs to_combined_input SmoothHypersurfaces2.explicit_bounds_of_ingredients.compactness ImportedLogarithmicSpecialAck.local_normal_crossing_frame (valuation_containment_bound to_combined_input)))

end ProjectiveVarieties2.K

namespace ProjectiveVarieties2.HeightResults

theorem common_condition_proof : ComputableModelFiniteness := common_condition_of_inputs to_combined_input height_estimates_input valuation_model_implications main_results2.1 (K.height_bound_of_specialized_ratio K.birational_compactness_input)

theorem height_results_main : BirationalCase2.Szpiro2 ∧ BirationalCase2.FinitenessOverClosure ∧ BirationalCase2.EquivalentFormFiniteness :=
  B.cases_of_input_bound B.imported_foundations B.algebraic_component_inputs B.integral_log_tensor_expansion K.birational_compactness_input

theorem special_case_common_condition : ProjectiveFiniteness.ComputableModelFiniteness := fun a b ha hb =>
  D.base_supplement_proof a b ha (D.reduction_inputs.positivePairCriterion D.core_hypotheses main_results2.1 K.special_case_height_input a b ha hb)

theorem special_case_imported_bound : ProjectiveFiniteness.ImportedGeneralCase :=
  D.general_case_of_all_inputs D.core_hypotheses K.geometric_hypotheses_hold D.reduction_inputs K.special_case_component_input D.height_extension_bound D.bounded_height_finiteness B.integral_log_tensor_expansion K.special_case_height_input

theorem finite_up_to_equivalence : GeneralTypeCase2.FinitelyManyUpToEquivalence := (G.cases_of_input_bound K.general_type_estimate_input K.general_type_chart_input).2 special_case_imported_bound

theorem model_implies_derivation_generated : GeneralTypeCase2.ModelImpliesDerivationGenerated :=
  K.general_type_chart_input.inst K.general_type_estimate_input (K.general_type_chart_input.basePoint K.general_type_estimate_input) (K.general_type_chart_input.chartAt K.general_type_estimate_input (K.general_type_chart_input.basePoint K.general_type_estimate_input))

end ProjectiveVarieties2.HeightResults
