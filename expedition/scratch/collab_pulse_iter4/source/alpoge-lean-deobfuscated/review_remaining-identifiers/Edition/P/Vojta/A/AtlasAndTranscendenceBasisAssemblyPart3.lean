/- Reading edition
Combines polynomial bounds, absolute values, dual basis data and an atlas obtained by
normalization to establish three conditional conclusions.
-/

import P.Arithmetic.A.AtlasExistenceReduction
import P.Arithmetic.B.BigByReductionProof
import P.Arithmetic.P.ProductDerivativeValuationEstimate
import P.Arithmetic.A.AffineCanonicalFormReduction
import P.Arithmetic.V.ValuativeCenterExistence
import P.Arithmetic.C.ClosedCenterDominatingValuation
import P.Arithmetic.C.ClosedPointDifferentialParameters
import P.Arithmetic.A.AdicCompletionDerivationExtension
import P.Arithmetic.L.LocalDifferentialBasisFromFractions
import P.Arithmetic.A.AffineCoordinatesExistence
import P.Arithmetic.A.AffineNormalCrossingReduction
import P.Arithmetic.D.DualDerivationBasisReduction
import P.Arithmetic.D.DifferentialRankEqualsDimension
import P.Arithmetic.L.LocalFrameDerivationReduction
import P.Arithmetic.U.UnitJacobianSubframeSelection
import P.Arithmetic.R.RationalPlacesFactsProof
import P.Arithmetic.A.AtlasToHeightBounds
import P.Arithmetic.P.PlacesOverFiniteSetBound
import P.Arithmetic.C.CommonValuationDenominator
import P.Arithmetic.V.ValuationBoundRankReduction
import P.Arithmetic.A.AdjoinBoundedValuesProof
import P.Arithmetic.A.AffinePartitionOfUnity
import P.Arithmetic.H.HeightBoundConsequences
import P.Arithmetic.F.FormallySmoothDerivationLifting
import P.Arithmetic.R.RegularFractionOnAffine
import P.Arithmetic.T.TraceBoundedPolynomialProof
import P.Arithmetic.G.GenericPointClosedSetFacts
import P.Arithmetic.D.DominatingValuationExtension
import P.Arithmetic.W.WeilFunctionPointwiseControl
import P.Arithmetic.L.LocalWeilBoundTransfer
import P.Vojta.H.HeightsOfMinimalPolynomialCoefficients
import P.Arithmetic.T.TangentCramerBoundProof
import P.Arithmetic.P.PadicRowReductionDeterminant
import P.Vojta.D.DerivationBasisFromDifferentialRank
import P.Vojta.D.DerivationDeterminantPairing
import P.Vojta.N.NonzeroIntegralPrimitiveElement
import P.Vojta.W.WedgeSumsViaDeterminants
import P.Vojta.F.FinitePlaceRamificationAndDiscriminants
import P.Vojta.C.CountingPrerequisitesConstructionPart3
import P.Vojta.Q.QuantitativeAtlasAssemblyInputs
import P.Vojta.P.PlaceLogSumHeightMajorant

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects

theorem bounded_parameter_data : BoundedParameterInputs :=
  have s := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  { growth_properties_hold3 := growth_properties_hold3
    bounded := polynomial_bound_properties2
    parameters := counting_prerequisites.parameters
    finitePlaceDiscriminantBounds := AbcCriteria.Compatibility.finite_place_ramification_discriminant_bounds
    padicRowReduction := One.padic_row_reduction
    minpoly := Main7.Compatibility.minpoly_coefficient_height_bound
    placeLogSum := SmallHeight.place_log_sum_le_sum_heights
    quot := s.height
    tangent := PrimeDefects.QuantitativeMatrixDescent.tangent_uniqueness_and_bounds_after_step
    root := s.root }

open ArithmeticCore.Complete2

theorem absolute_value_and_basis_data : AbsoluteValueAndBasisInputs :=
  have basis := local_diff_basis_of_fractions regular_fraction_on_affine
  { productFormulaProperties := product_formula_properties_hold
    dual := dual_derivation_basis_reduction rank_differentials_eq_dim derivation_basis_exists LogJacobianBounds.dual_derivations_exist
    logNorm3 := fun h => h valuative_center_exists rank_differentials_eq_dim det_pairing_exists
      (affine_canonical_form_reduction closed_center_dominating basis wedge_sum_collapse)
      (affine_normal_crossing_reduction (local_frame_reduction product_deriv_valuation_bound formally_smooth_derivation_extend extend_derivation_adic_completion
        extend_dominating_valuation select_unit_jacobian_subframe) closed_center_dominating basis closed_point_parameters_exist
        rank_differentials_eq_dim wedge_sum_collapse) }

theorem three_conclusions_of_atlas_data (h : positivity_explicit2) : boundedDegreeLocalHeightBound ∧ boundedDegreeProximityBound ∧ boundedDegreeTruncatedCountBound := by
  have atlas := atlas_existence_reduction2 exists_integral_primitive_element affine_coordinates_exist regular_fraction_on_affine
    (local_diff_basis_of_fractions regular_fraction_on_affine)
  have poly := adjoin_bounded_values_proof product_formula_properties_hold
  have of := height_bounds_of_atlas_inequalities product_formula_properties_hold atlas
    (big_by_reduction (rank_bound_of_denominator_and_aux exists_common_valuation_denominator trace_is_bounded_polynomial) atlas absolute_value_and_basis_data.dual
      valuative_center_exists) absolute_value_and_basis_data.dual rank_differentials_eq_dim det_pairing_exists poly
    (local_weil_bound_reduction product_formula_properties_hold poly affine_partition_of_unity) generic_closed_facts_hold _ h.2
  have pr := height_bound_consequences product_formula_properties_hold (weil_finite_support_of_places_facts product_formula_properties_hold) generic_closed_facts_hold
    (places_over_finite_set_sum_bound product_formula_properties_hold)
  have hOf := (of _).1 h.1
  exact ⟨hOf, pr.1 hOf⟩

end ArithmeticCore.V.AtlasAssembly
