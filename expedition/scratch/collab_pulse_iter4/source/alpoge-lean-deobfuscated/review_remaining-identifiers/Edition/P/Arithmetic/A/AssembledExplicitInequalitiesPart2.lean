/- Reading edition
Assembles all proof steps into the explicit inequality package and extracts Lang–Vojta and
Bombieri–Lang style statements with the explicit function ack 17 (g + 5).
-/

import P.Arithmetic.E.ExplicitInequalitiesAssemblyPart4
import P.Arithmetic.T.TranscendenceBasisAlgSize
import P.Arithmetic.D.DerivativeUnitDescent
import P.Arithmetic.V.ValuationIntegralityCriterionPart2
import P.Arithmetic.V.ValuationPowerRelationPart2
import P.Arithmetic.V.ValuationCenterAndDomination
import P.Arithmetic.C.CoordinateValuationHelpers
import P.Arithmetic.L.LogDerivativeAdaptedElements
import P.Arithmetic.I.IntegralClosureAdjoin
import P.Arithmetic.I.IteratedDerivationValuation
import P.Arithmetic.I.IteratedImplicitDerivativeBoundsPart2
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
import P.Arithmetic.B.BasisElementSizeBoundPart2
import P.Arithmetic.G.GlobalHeightSummation
import P.Arithmetic.M.MainArgumentAssembly
import P.Arithmetic.L.LiftedLangVojtaBoundsPart2
import P.Arithmetic.L.LangVojtaToBombieriLang
import P.Vojta.B.BombieriLangFromChartHeightBounds

namespace ArithmeticCore.ProofSteps
open ArithmeticCore.V ArithmeticCore.V.Vojta

theorem explicit_inequality_ingredients : ExplicitInequalitySteps :=
  ⟨transcendence_basis_alg_size, derivative_unit_drop, valuation_integrality_criterion, valuation_power_relation, valuation_domination,
    coordinate_valuation_props, log_derivative_extension, derivative_clears_integral_elements, derivation_integrality, iterated_derivative_bounds,
    derivation_det_facts, change_of_transcendence_basis, effective_monic_relation, integrality_transfer, small_derivative_criterion,
    valuation_jacobian_bound, placewise_reduction, unit_height_step, placewise_regularity_bound, local_height_estimate,
    divisorial_place_estimate, specialisation_step, basis_size_bound, global_height_sum, assembled_main_proof,
    lifted_lang_vojta_bounds, lang_vojta_to_bombieri_lang⟩

theorem explicit_inequalities_hold : ExplicitInequalities2 := explicit_inequalities explicit_inequality_ingredients

theorem ackermann_first_bound : ImportedPairHeightWith fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (explicit_inequalities_hold.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (EffectiveHeights.LiftedPairHeightBounds.exceptional_mono (effective_bound_le_ack g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (effective_bound_le_ack _))
    (add_nonneg zero_le_one (EffectiveHeights.LiftedPairHeightBounds.log_abs_discr_nonneg36 F))

theorem importedQuantitativeLangVojtaProof : ImportedLangVojtaWith fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (explicit_inequalities_hold.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (EffectiveHeights.LiftedPairHeightBounds.exceptional_mono (effective_bound_le_ack g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (effective_bound_le_ack _)) (EffectiveHeights.LangVojtaReduction.truncCount_nonneg P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (effective_bound_le_ack _))
      (add_nonneg zero_le_one (EffectiveHeights.LiftedPairHeightBounds.log_abs_discr_nonneg36 F))

theorem importedQuantitativeBombieriLangProof : SchemeSetting2.ImportedBombieriLangWith fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hx2 F _ _ _ x hx hxb
  refine (explicit_inequalities_hold.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf hx2 F x hx hxb).imp
    (EffectiveHeights.LiftedPairHeightBounds.exceptional_mono (effective_bound_le_ack g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (effective_bound_le_ack _))
    (add_nonneg zero_le_one (EffectiveHeights.LiftedPairHeightBounds.log_abs_discr_nonneg36 F))

theorem importedBombieriLangProof : SchemeSetting2.ImportedBombieriLang := SchemeSetting2.bombieri_lang_of_chart_height _ importedQuantitativeBombieriLangProof

end ArithmeticCore.ProofSteps
