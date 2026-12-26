/- Reading edition
Assembles geometric and arithmetic inputs to establish explicit atlas estimates, ideal
sheaf height inequalities, Weil function existence, and criteria for the valuative
condition.
-/

import P.Arithmetic.A.AssembledArithmeticResultsPart2
import P.Arithmetic.I.IdealHeightBoundAssembly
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
import P.Arithmetic.W.WeilFunctionsFromAffineIdealGenerators
import P.Arithmetic.W.WedgeDeterminantsAndUnitWeights
import P.Arithmetic.C.CotangentCriterionForIdealLogCanonicity
import P.Arithmetic.E.ExplicitBoundsAndAckermannEstimatesPart2
import P.Arithmetic.E.EffectiveBoundsFinalAssembly

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

theorem ideal_sheaf_inputs : IdealHeightPrerequisites where
  map7 := affine_valuation_center
  comap := divisorial_comap_of_algebraic
  base := divisorial_over_number_field
  auxEstimate := derive_log_derivative_escape
  relations2 := derive_ideal_jacobian_valuation_bound
  generators := ideal_support_and_generators
  local_weil_equation_bound := local_weil_bound_reduction
  isGaussian := derive_valuation_jacobian_witness
  firstPart := transfer_jacobian_witness_to_places
  init4 := ideal_atlas_inequality_transfer
  inputBound := ideal_atlas_to_height_transfer
  input_bound_double_exp := remove_auxiliary_ideal

theorem explicit_inequalities_hold : ExplicitInequalities2 :=
  explicit_atlas_bounds_holds counting_prerequisites ExplicitBoundAssembly.counting_prerequisites EffectiveDerivationBounds.derivation_height_steps basicSubs ideal_sheaf_inputs intermediate_growth_bound combined_computable_growth_bound

theorem sharp_ideal_pair_inequality : SharpIdealPairInequality := (ideal_inequalities_of_explicit_bounds counting_prerequisites basicSubs ideal_sheaf_inputs Complete2.explicit_inequalities_hold explicit_inequalities_hold).1

theorem uniform_ideal_pair_inequality : UniformIdealPairInequality :=
  (ideal_inequalities_of_explicit_bounds counting_prerequisites basicSubs ideal_sheaf_inputs Complete2.explicit_inequalities_hold explicit_inequalities_hold).2.1

theorem sharp_ideal_inequality : SharpIdealInequality := (ideal_inequalities_of_explicit_bounds counting_prerequisites basicSubs ideal_sheaf_inputs Complete2.explicit_inequalities_hold explicit_inequalities_hold).2.2

theorem effective_bound_le_ack (g : ℕ) : weakAckermannBound g ≤ ack 17 (g + 5) := ExplicitBoundAssembly.iterate_jump_le_ack 3 g

theorem weil_function_exists : WeilFunctionsExist := weil_function_exists_reduction basicSubs.slot_optional_label_card_le finite_atlas_existence adjoin_bounded_values ideal_support_and_generators

theorem unit_weight_criterion : UnitWeightLogCanonicalCriterion :=
  derive_unit_weight_criterion normal_crossing_divisor_exists_holds canonical_divisor_exists basicSubs.embedCoordVars basicSubs.rank
    (basicSubs.slotData (basicSubs.localFrame basicSubs.localData14 basicSubs.localModel basicSubs.localCoordinates
      basicSubs.localBasis basicSubs.frameData3) basicSubs.fieldData3 (basicSubs.transcendenceBasis basicSubs.first3)
      basicSubs.parameters basicSubs.rank counting_prerequisites.wedge)

theorem cotangent_independence_criterion : CotangentLogCanonicalCriterion :=
  derive_cotangent_criterion basicSubs.fieldData3 basicSubs.parameters basicSubs.embedCoordVars
    (basicSubs.transcendenceBasis basicSubs.first3) counting_prerequisites.wedge basicSubs.frameData3 basicSubs.rank ideal_support_and_generators

end ArithmeticCore.Complete2.IdealSheafHeightBounds
