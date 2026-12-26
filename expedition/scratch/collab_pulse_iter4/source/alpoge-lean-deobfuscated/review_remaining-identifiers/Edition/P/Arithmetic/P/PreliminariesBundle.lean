/- Reading edition
Packages the required derivation, completion, valuation, frame reduction and centre
results into a single preliminaries structure.
-/

module
public import P.Arithmetic.M.MainAtlasBoundsAssembly
public import P.Arithmetic.P.ProductDerivativeValuationEstimate
public import P.Arithmetic.F.FormallySmoothDerivationLifting
public import P.Arithmetic.A.AdicCompletionDerivationExtension
public import P.Arithmetic.D.DominatingValuationExtension
public import P.Arithmetic.U.UnitJacobianSubframeSelection
public import P.Arithmetic.L.LocalFrameDerivationReduction
public import P.Arithmetic.V.ValuativeCenterExistence
public import P.Arithmetic.R.RegularFractionOnAffine
public import P.Arithmetic.A.AffineCoordinatesExistence
public import P.Arithmetic.C.ClosedCenterDominatingValuation
public import P.Arithmetic.L.LocalDifferentialBasisFromFractions
public import P.Arithmetic.C.ClosedPointDifferentialParameters
public import P.Arithmetic.D.DifferentialRankEqualsDimension
public import P.Arithmetic.A.AffineNormalCrossingReduction
public import P.Arithmetic.A.AffineCanonicalFormReduction
public import P.Arithmetic.R.RationalPlacesFactsProof
public import P.Arithmetic.L.LiftEntropyTransfer
public import P.Arithmetic.L.LiftedPairInequalityTransfer
public import P.Arithmetic.L.LiftedPlaceBoundTransfer
public import P.Arithmetic.T.TruncatedLogJacobianTransferProof
public import P.Arithmetic.S.SigmaHeightBoundAssembly
public import P.Arithmetic.P.PointSpecializationTransferProof
public import P.Arithmetic.A.AtlasLogDerivFrameReductionProof
public import P.Arithmetic.D.DualDerivationBasisReduction
public import P.Arithmetic.S.SmallPointBoundProof
public import P.Arithmetic.I.IdealAtlasTransferAssembly
public import P.Arithmetic.C.CommonValuationDenominator
public import P.Arithmetic.T.TraceBoundedPolynomialProof
public import P.Arithmetic.V.ValuationBoundRankReduction
public import P.Arithmetic.A.AtlasExistenceReduction
public import P.Arithmetic.B.BigByReductionProof
public import P.Arithmetic.A.AdjoinBoundedValuesProof
public import P.Arithmetic.A.AffinePartitionOfUnity
public import P.Arithmetic.L.LocalWeilBoundTransfer
public import P.Arithmetic.W.WeilFunctionPointwiseControl
public import P.Arithmetic.G.GenericPointClosedSetFacts
public import P.Arithmetic.P.PlacesOverFiniteSetBound
public import P.Arithmetic.A.AtlasToHeightBounds
public import P.Arithmetic.H.HeightBoundConsequences

@[expose] public section

namespace ArithmeticCore.Complete2

theorem basicSubs : Preliminaries where
  localData14 := product_deriv_valuation_bound
  localModel := formally_smooth_derivation_extend
  localCoordinates := extend_derivation_adic_completion
  localBasis := extend_dominating_valuation
  frameData3 := select_unit_jacobian_subframe
  localFrame := local_frame_reduction
  centre := valuative_center_exists
  first3 := regular_fraction_on_affine
  embedCoordVars := affine_coordinates_exist
  fieldData3 := closed_center_dominating
  transcendenceBasis := local_diff_basis_of_fractions
  parameters := closed_point_parameters_exist
  rank := rank_differentials_eq_dim
  slotData := affine_normal_crossing_reduction
  slotLabels2 := affine_canonical_form_reduction
  slot_optional_label_card_le := product_formula_properties_hold
  familyData2 := lift_transfers_bound
  placeLogSum := pair_inequality_transfer
  genericData := lifted_place_bound_holds
  genericFiber := truncated_log_jacobian_transfer_holds
  genericCoordinates := sigma_height_bound_holds
  genericPoint := point_specialization_transfer_holds
  basis6 := atlas_log_deriv_frame_reduction_holds
  dualBasis := dual_derivation_basis_reduction
  dualData := small_point_bound_holds
  init4 := ideal_atlas_inequality_transfer
  linearSystemData := exists_common_valuation_denominator
  linearSystemSpec := trace_is_bounded_polynomial
  linearSystem := rank_bound_of_denominator_and_aux
  atlas := atlas_existence_reduction2
  atlasData := big_by_reduction
  adjoin_bounded_values := adjoin_bounded_values_proof
  modelData2 := affine_partition_of_unity
  local_weil_equation_bound := local_weil_bound_reduction
  placeData3 := weil_finite_support_of_places_facts
  placeExtension := generic_closed_facts_hold
  placesOver := places_over_finite_set_sum_bound
  residueData3 := height_bounds_of_atlas_inequalities
  component5 := height_bound_consequences

end ArithmeticCore.Complete2
