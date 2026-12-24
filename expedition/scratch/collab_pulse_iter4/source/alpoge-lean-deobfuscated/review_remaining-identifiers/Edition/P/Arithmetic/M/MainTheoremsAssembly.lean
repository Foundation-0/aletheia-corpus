/- Reading edition
Assembles the proved inputs and ingredient lemmas to derive the density obstruction,
finiteness theorems, height and criterion statements, a weighted example, and
characterizations of bounded form subfields.
-/

import P.Arithmetic.I.ImportedInputsAssembly
import P.Arithmetic.M.ModelTransportAlongIsomorphism
import P.Arithmetic.D.DiagonalCubicValuationObstruction
import P.Arithmetic.F.FiniteTranscendenceDegreeOfModel
import P.Arithmetic.O.OrthogonalCoreCenters
import P.Arithmetic.D.DiscreteValuationAtCenters
import P.Arithmetic.M.ModelCentersHeightOne
import P.Arithmetic.D.DivisorialValuationAssembly
import P.Arithmetic.F.FiniteNonUnitCenterSupport
import P.Arithmetic.D.DivisorialValuationRestrictionPart2
import P.Arithmetic.C.ChartRefinementByProductModel
import P.Arithmetic.P.PolynomialWithUnitPartial
import P.Arithmetic.F.FiniteSpecializationBound
import P.Arithmetic.R.ResidueIndependenceAtCenters
import P.Arithmetic.S.SmoothSubfieldModelAssembly
import P.Arithmetic.D.DifferentialCoordinatesFromGenerators
import P.Arithmetic.W.WedgeExpansionInDifferentialBasis
import P.Arithmetic.J.JacobianDerivativeBounds
import P.Arithmetic.P.PluriformPowerBaseChange
import P.Arithmetic.I.IteratedRegularityFromChainRule
import P.Arithmetic.J.JacobianOrderAtUniformizer
import P.Arithmetic.A.AdaptedParametersAtValuationCenters
import P.Arithmetic.W.WeightedValuationBoundsForPullbacks
import P.Arithmetic.W.WeightedExpansionRegularity
import P.Arithmetic.L.LogDerivativeWedgeRegularity
import P.Arithmetic.D.DescentOfWeightedBoundedForms
import P.Arithmetic.S.SubfieldModelExistence
import P.Arithmetic.A.AlgebraicClosureOfParameters
import P.Arithmetic.E.EmptySystemBoundedForms
import P.Arithmetic.T.TupleRestrictionEquivalence
import P.Arithmetic.I.IntermediateFieldWitnessEquivalence
import P.Arithmetic.B.BoundedFormCriterionAssembly
import P.Arithmetic.S.SexticPluriformRegularity
import P.Arithmetic.R.RegularLocalPlaceConstruction
import P.Arithmetic.C.ChartPointRelationTransfer
import P.Arithmetic.S.SimpleRelationFromLift
import P.Arithmetic.P.PlacesThroughRationalPoints
import P.Arithmetic.R.RelationsOverFiniteCoefficientSets
import P.Arithmetic.F.FieldOfDefinitionDescent
import P.Arithmetic.F.FiniteDefinitionOfAdjoinedFields
import P.Arithmetic.I.ImageCoordinateSpecialization
import P.Arithmetic.S.SIntegralToTIntegralTransfer
import P.Arithmetic.N.NoDenseRigidSpecialisations
import P.Arithmetic.H.HeightTransferBetweenModels
import P.Arithmetic.B.BoundedFormsImageFiniteness
import P.Arithmetic.I.IntermediateFieldCriterionAssembly
import P.Arithmetic.S.SexticDivisorOnTheProjectiveLine

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.PluriformRegularity

theorem pluriform_reduction_steps : PluriformReductionSteps where
  trdeg := exists_trdeg_of_nonempty_model
  centre := exists_closed_point_local_ring_subset
  discrete := constants_and_uniformizer_of_model_divisor
  valuationBound3 := model_centers_divisorial
  localBound8 := divisorial_valuation_criterion2
  finiteSupport := finite_support_of_discrete
  restriction := divisorial_restriction_of_subfield
  refine := exists_refinement_deciding_finite_set
  dependent := exists_poly_with_unit_partial
  dependence := model_divisor_of_residue_independence
  restrictionData := generic_residue_independence2
  transcendence3 := smooth_subfield_model_exists
  derivations := local_derivations_of_differential_span
  expand := pluriform_power_expansion
  chain := jacobian_comparison_of_differential_facts
  ne_zero_and_algebraic_independent_ratios := independent_ratios_base_change
  differentialChain := iterated_regularity_of_chain_rule
  order := valuation_bound_of_restricted_derivations
  discreteData := local_parameter_result_of_discreteness
  orderExpansion := weighted_bound_of_local_estimates
  localData12 := weighted_expansion_is_regular
  logForms2 := bounded_log_derivative_outside_ring
  logDerivativeControl := weighted_forms_descend
  complementData := subfield_model_exists
  baseField := descend_to_param_closure
  centreRefinement := empty_system_forms_bounded
  local_global_criteria_agree := tuple_restriction_of_center_and_bounds
  weighted_form_criterion := model_criterion_of_tuple_equivalence
  bounded_form_criterion := bounded_form_criterion2
  sextic_transcendental_criterion := sextic_pluriform_bound
  regularityInput := regular_local_place_exists
  baseCase3 := chart_point_relations
  simple := simple_relation_of_lift
  regularity3 := point_extends_to_place
  definition := relations_defined_over_finite
  parameterClosure := descent_to_subfield
  constants := finite_descent_of_adjoin_and_algebraicity
  setup10 := image_coordinates_specialize
  specializationData := s_integral_implies_t_integral
  integrality6 := no_dense_rigid_specialisations
  transfer := dense_points_transfer
  constantFieldData := bounded_forms_image_finite
  projective_height_bound2 := field_result_of_model_and_descent
  dense_weighted_example_exists := consequence_of_sextic_model

theorem number_field_density_obstruction : NumberFieldDensityObstruction := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).1

theorem bounded_forms_image_non_dense : BoundedFormsImageNonDense := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.1

theorem weighted_density_obstruction : WeightedDensityObstruction := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.1

theorem weighted_image_finiteness : WeightedImageFiniteness := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.1

theorem projective_height_bound2 : ProjectiveHeightBound2 := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.1

theorem weighted_form_criterion : WeightedFormCriterion := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.2.1

theorem bounded_form_criterion : BoundedFormCriterion := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.2.2.1

theorem dense_weighted_example_exists : DenseWeightedExample := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.2.2.2.1

theorem sextic_transcendental_criterion : SexticTranscendentalCriterion := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.2.2.2.2.1

theorem local_global_criteria_agree : LocalGlobalCriteriaAgree := (conclusions_of_inputs_and_proofs inputs pluriform_reduction_steps).2.2.2.2.2.2.2.2.2

theorem weighted_self_finiteness : WeightedSelfFiniteness :=
  have chain := jacobian_comparison_of_differential_facts inputs.differentials
  have derivations := local_derivations_of_differential_span inputs.differentials inputs.generate
  transport_main inputs.differentials chain
    (weighted_bound_of_local_estimates constants_and_uniformizer_of_model_divisor
      (divisorial_valuation_criterion2 inputs.height10 inputs.heightReduction inputs.heightEstimate) derivations pluriform_power_expansion
      (iterated_regularity_of_chain_rule inputs.differentials chain) (valuation_bound_of_restricted_derivations exists_poly_with_unit_partial) (local_parameter_result_of_discreteness constants_and_uniformizer_of_model_divisor))
    local_global_criteria_agree
    (bounded_forms_image_finite (descent_to_subfield exists_trdeg_of_nonempty_model (simple_relation_of_lift inputs.parameters chart_point_relations)
      (point_extends_to_place derivations regular_local_place_exists chart_point_relations) relations_defined_over_finite) finite_descent_of_adjoin_and_algebraicity image_coordinates_specialize)
    s_integral_implies_t_integral

theorem noBigForms_iff_noIndependentPowers (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (h : Nonempty (ImportedModel L K)) :
    NoBigFormSubfields L K ↔ ImportedLogarithmicSpecialAck.NoIndependentRegularPowers L K := (bounded_form_criterion L K h).1

theorem universal_solution_gives_big_forms (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t u x y : K)
    (h : DiagonalCubicParameters.UniversalSolution L t u x y) : HasBigBoundedForms (IntermediateField.adjoin L {t}) := by
  refine sextic_transcendental_criterion L K t (h.2.1.transcendental 0) fun O hO => DiagonalCubicParameters.solution_valuation_square_bound K O t u 1 x y 1 ?_
    (Or.inr one_ne_zero) (Or.inr (Or.inr one_ne_zero)) h.2.2
  have h₁ := (O.valuation_le_one_iff _).2 (hO 6)
  have h₂ := (O.valuation_le_one_iff _).2 (hO 6⁻¹)
  have h₃ : O.valuation (algebraMap L K 6) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (by norm_num))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h₃)] at h₂
  simpa only [map_ofNat] using le_antisymm h₁ h₂

end ArithmeticCore.PluriformRegularity
