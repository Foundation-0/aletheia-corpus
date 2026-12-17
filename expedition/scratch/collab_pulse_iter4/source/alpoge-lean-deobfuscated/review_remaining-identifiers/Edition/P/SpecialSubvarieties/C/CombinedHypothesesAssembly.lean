/- Reading edition
Characterizes membership in the admissible family of index sets, proves the explicit tower
bound, and bundles many intermediate statements into one hypothesis structure used to
derive combined explicit bounds.
-/

import P.SpecialSubvarieties.F.FrameAndCountingInputAssembly
import P.SpecialSubvarieties.T.TranscendenceSpecializationProofs
import P.AdditionalResults.Q.QuarticThetaAdditionFormula
import P.AdditionalResults.C.CharacteristicReductionBySums
import P.AdditionalResults.B.BoundedDefiningEquationsStatement

set_option autoImplicit false
namespace GrowthBounds.J
open Siegel2 ZilberPinkAssembly3

theorem profileMoment : P.ThetaAnalyticFoundations := P.M.exp_growth_properties_hold (uniformization_exponential_fact ⟨⟩)
theorem mem_admissible_iff (g M : ℕ) (hM : 0 < M) (T : Finset (LayeredIndex g M)) : T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T :=
  mem_halfCharacteristicSets.trans (Relations2.frame_set_iff_alt hM T)
theorem htBound6 : algebraicRelationHeightBound := explicit_bound_of_core_inputs explicit_bounds_bundle.2.2.2.2.2.1 ThetaAndLieBounds.siegel_entry_bound_holds

structure CombinedHypotheses : Prop where
  top : uniformFromCore
  good : unipotentGrowth
  baseEstimate : P.NormalizedThetaEstimates
  shiftDerivation : P.WeightZeroQuotientFromInputs
  stepEstimate2 : P.AlgebraicDependenceFromInputs
  weight_bound_assembly : P.ThetaSystemFromInputs
  left_independent_input_proof : SmallPointGapAndCounting
  lieTrace_divisibility_bound : TracePairingDivisibilityBound
  cut : Q.BoundedDefiningEquations
  eqn : Q.ThetaRatioEquationsOfThetaAndDefiningEquations

theorem combine_explicit_coordinate_bounds (o : CombinedHypotheses) : CombinedExplicitBoundsForm :=
  have c := P.thetaDecomposition_holds profileMoment
  o.top o.good uniform_coordinate_bounds_of_core explicit_projection_entry_bound
    (o.weight_bound_assembly profileMoment o.baseEstimate (o.shiftDerivation profileMoment c o.baseEstimate (P.quartic_relation_proof profileMoment c P.theta_quartic_addition_holds o.baseEstimate)) (o.stepEstimate2 profileMoment c o.baseEstimate)) tower_bound_of_regular_zero_estimates o.left_independent_input_proof
    (ThetaAndLieBounds.tower_bound_from_frame dyadic_theta_frame o.lieTrace_divisibility_bound) (o.eqn (uniform_height_key_assembly ⟨⟩) o.cut) htBound6 (ThetaAndLieBounds.explicit_bound_from_frame dyadic_theta_frame)

end GrowthBounds.J
