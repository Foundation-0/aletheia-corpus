/- Reading edition
Assembles many derivation, valuation, and integrality lemmas into the auxiliary parameter
estimates, then combines them with atlas and coordinate ingredients to prove the explicit
inequalities.
-/

import P.Arithmetic.P.ProofPipelineAssembly
import P.Arithmetic.E.ExplicitInequalitiesAssembly
import P.Arithmetic.P.PreliminariesBundle
import P.Arithmetic.A.AffineValuationCenter
import P.Arithmetic.D.DivisorialValuationRestriction
import P.Arithmetic.D.DivisorialityOverNumberFieldBases
import P.Arithmetic.L.LogDerivativeEscapeReduction
import P.Arithmetic.I.IdealLogJacobianValuationBound
import P.Arithmetic.A.AffineIdealGermsAndGenerators
import P.Arithmetic.L.LocalWeilGeneratorComparison
import P.Arithmetic.V.ValuationJacobianWitnessConstruction
import P.Arithmetic.V.ValuationWitnessTransferToPlaces
import P.Arithmetic.P.PairToIdealAtlasHeightTransfer
import P.Arithmetic.I.IdealPairHeightTransfers
import P.Arithmetic.U.UnitIdealWeilFunction
import P.Arithmetic.E.ExplicitBoundsAndAckermannEstimates
import P.Arithmetic.E.EffectiveBoundsFinalAssembly
import P.Vojta.T.TranscendenceDegreeOverRationals
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms
import P.Arithmetic.T.TranscendenceBasisAlgSize
import P.Arithmetic.D.DerivativeUnitDescent
import P.Arithmetic.V.ValuationIntegralityCriterion
import P.Arithmetic.V.ValuationPowerRelation
import P.Arithmetic.V.ValuationCenterAndDomination
import P.Arithmetic.C.CoordinateValuationHelpers
import P.Arithmetic.L.LogDerivativeAdaptedElements
import P.Arithmetic.I.IntegralClosureAdjoin
import P.Arithmetic.I.IteratedDerivationValuation
import P.Arithmetic.I.IteratedImplicitDerivativeBounds
import P.Arithmetic.D.DerivationDeterminantCriterion
import P.Arithmetic.C.ChangeOfTranscendenceBasis
import P.Arithmetic.E.EffectiveMonicRelation
import P.Arithmetic.S.SizeBoundedIntegralityTransfer
import P.Arithmetic.T.TrailingCoefficientValuationCriterion
import P.Arithmetic.V.ValuationJacobianBounds
import P.Arithmetic.P.PlacewiseReductionStep
import P.Arithmetic.U.UnitHeightStep
import P.Arithmetic.P.PlacewiseRegularityBounds
import P.Arithmetic.L.LocalHeightEstimateAtPlaces
import P.Arithmetic.D.DivisorialPlaceEstimate
import P.Arithmetic.P.PairGrowthBound
import P.Arithmetic.B.BasisElementSizeBound
import P.Arithmetic.G.GlobalHeightSummation
import P.Arithmetic.M.MainArgumentAssembly
import P.Arithmetic.L.LiftedLangVojtaBounds
import P.Arithmetic.L.LangVojtaToBombieriLang

namespace ArithmeticCore.EffectiveSectionBounds
open V V.SchemeSetting2 ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

open Complete2 Complete2.IdealSheafHeightBounds in
theorem ideal_height_prerequisites : IdealHeightPrerequisites :=
  ⟨affine_valuation_center, divisorial_comap_of_algebraic, divisorial_over_number_field, derive_log_derivative_escape,
      derive_ideal_jacobian_valuation_bound,
    ideal_support_and_generators, local_weil_bound_reduction, derive_valuation_jacobian_witness,
        transfer_jacobian_witness_to_places, ideal_atlas_inequality_transfer,
    ideal_atlas_to_height_transfer, remove_auxiliary_ideal⟩

open ProofSteps in
theorem auxiliary_parameter_estimates2 : ProofSteps.ExplicitInequalitySteps :=
  ⟨transcendence_basis_alg_size, derivative_unit_drop, valuation_integrality_criterion, valuation_power_relation, valuation_domination,
    coordinate_valuation_props, log_derivative_extension, derivative_clears_integral_elements, derivation_integrality, iterated_derivative_bounds,
    derivation_det_facts, change_of_transcendence_basis, effective_monic_relation, integrality_transfer, small_derivative_criterion,
    valuation_jacobian_bound, placewise_reduction, unit_height_step, placewise_regularity_bound, local_height_estimate,
    divisorial_place_estimate, specialisation_step, basis_size_bound, global_height_sum, assembled_main_proof,
    lifted_lang_vojta_bounds, lang_vojta_to_bombieri_lang⟩

theorem explicit_inequalities_proved : ProofSteps.ExplicitInequalities2 :=
  ProofSteps.explicit_atlas_bounds_holds Complete2.counting_prerequisites ExplicitBoundAssembly.counting_prerequisites
      EffectiveDerivationBounds.derivation_height_steps Complete2.basicSubs ideal_height_prerequisites
    ⟨TensorValuationExtension.algebraic_control_from_root_bounds TensorValuationExtension.simple_root_log_derivative_bound
        TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point,
        TensorValuationExtension.derivation_lift_to_algebraic_closure,
      LogJacobianBounds.finite_dual_derivations_exist, Vojta.Field.generator_bound_holds,
          importedCharts.trunc_count_properties, trdeg_over_rational,
      rational_derivation_basis, pluriform_evaluation_of_basis⟩ auxiliary_parameter_estimates2 intermediate_growth_bound
          combined_computable_growth_bound

end ArithmeticCore.EffectiveSectionBounds
