/- Reading edition
Instantiates the ingredient structure by supplying each proved lemma, certifying that
every component statement of the main argument holds.
-/

import P.AdditionalResults.D.DiscriminantBoundFromEmbeddingSpread
import P.AdditionalResults.F.FinitePlaceLemmaInstantiations
import P.AdditionalResults.C.CurvePairRationalRepresentation
import P.AdditionalResults.C.CurveEstimateInstantiations
import P.AdditionalResults.B.BivariateBoxEvaluationSpaces
import P.AdditionalResults.G.GenericFiberCardinality
import P.AdditionalResults.S.SectionMassDefectEstimates
import P.AdditionalResults.C.ChordalCentreAndComplexPairs
import P.AdditionalResults.A.AuxiliaryPolynomialNonvanishing
import P.AdditionalResults.S.SpreadSetCardinalityBound
import P.AdditionalResults.S.SpecializationNormBoundProof
import P.AdditionalResults.C.CurveHeightComparisonStep
import P.AdditionalResults.O.OrbitClosureErrorSet
import P.AdditionalResults.G.GaloisStabilizerFromDistanceBounds
import P.AdditionalResults.S.StabilizedForwardClosure
import P.AdditionalResults.T.TwistedBlockOrbitSums
import P.AdditionalResults.N.NonarchimedeanCountingLemmas
import P.AdditionalResults.P.PolarPairContradiction
import P.AdditionalResults.R.RationalMapClosenessCounting
import P.AdditionalResults.A.AdaptedPolynomialGivesMobiusRelation
import P.AdditionalResults.A.AlgebraicDescentAndMobiusRelation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation.Resultant3

theorem proof_ingredients_hold : ProofIngredients where
  p1 := P.finite_place_prime_bounds
  p2 _ := P.exists_ultrametric_generic_shift
  dyadic_theta_dependence_of_components := P.chordal_distance_properties
  localStep _ := P.embedding_dist_pseudometric
  grid := P.swapped_interval_data_exists
  pairStep _ _ := P.pair_distance_zero_on_paired_image
  weight_quintic := P.ramified_prime_close_embeddings
  decay_rate _ := P.discriminant_log_bound_holds
  discr_bound_no_gain := P.discriminant_bound_of_spread
  x1 := X.exists_bounded_inverse_submatrix
  scaled_C_zero_add_beta_le_C_zero_aux _ := X.log_ratio_le_det_defects2
  ratioReps := X.mass_defect_le_row_heights
  framesOfTwoLeX _ := X.log_derivation_frames_holds
  weighted_distance_sum_bound := weighted_distance_sum_bound
  bound6 := C.box_closure_properties
  comparison2 _ := C.generic_fiber_properties
  extension2 _ := C.grid_interpolation_properties
  transfer7 _ := C.product_basis_span_eq_box
  c1 _ := C.exists_ne_zero_dvd_of_finrank_lt
  c2 _ _ _ := C.curve_intersection_count_bound
  finiteness_branch_of_auxiliary_results _ _ := C.fibre_interpolation_transfer
  slotLabels := C.siegel_small_kernel_vector
  widthFactor _ _ _ _ := C.valuative_certificate_holds
  box_fact _ := C.rational_substitution_preserves_zeros
  box_consequence _ := C.curve_factor_decomposition
  fiber_root_step _ _ _ := C.generic_fibre_card_eq_degree
  stage_gain_bound _ _ := C.twisted_block_rational_rep
  s1 := exists_balanced_subset
  s2 := exists_vanishing_relation_of_balanced
  conclusion_of_auxiliary_hypotheses := conclusion_of_auxiliary_hypotheses
  hFrame6 := hFrame6
  exists_balanced_complex_pair := exists_balanced_complex_pair
  card_bound_of_small_evaluation_basis := card_bound_of_small_evaluation_basis
  e1 := exists_generic_height_ratio
  e2 := e2
  fiber_step_height_and_distance_bounds := fiber_step_height_and_distance_bounds
  generic_fiber_closure := generic_fiber_closure
  sum_fiber_discrepancy_eq_zero := sum_fiber_discrepancy_eq_zero
  hSix2 := hSix2
  nonarch_poly_perturbation_holds := nonarch_poly_perturbation_holds
  related_pairs_lower_bound_holds := related_pairs_lower_bound_holds
  padic_ratio_count_bound_holds := padic_ratio_count_bound_holds
  finite_place_log_sum_le_height := finite_place_log_sum_le_height
  rational_map_close_values_holds := rational_map_close_values_holds
  hProduct4 := hProduct4
  hScaleEstimate2 := hScaleEstimate2
  polynomial_descent_holds := polynomial_descent_holds
  key := height_bound_of_local_estimates4

end TwoEmbeddingInterpolation.Resultant3
