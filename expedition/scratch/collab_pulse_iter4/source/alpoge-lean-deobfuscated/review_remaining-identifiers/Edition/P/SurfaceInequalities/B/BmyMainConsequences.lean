/- Reading edition
Derives from a bounded tensor sublattice package the local property transfer, conductor
and degree height bounds, finiteness of curves with spread gain, explicit rational
examples, and a log pluriform criterion.
-/

import P.SurfaceInequalities.C.CurveDegreeBoundsAndFiniteFamilies
import P.SurfaceInequalities.V.ValuationCoreAssembly
import P.SurfaceInequalities.H.HeightBoundTransfers
import P.SurfaceInequalities.L.LogDifferentialMembership
import P.SurfaceInequalities.C.ChartPointsAndCurveExistence

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Inputs

theorem local_property_transfer : AmpleMassImpliesIndependentMass :=
  BoundedTensorSublattice.done scheme_inputs_hold (second_effective_companion scheme_inputs_hold change).saturated_of_lift_base (EquivariantFiltrationPair.dualising_smoothness_reduction_holds final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2)

theorem height_bound_from_degrees : HeightBoundFromDegrees := BoundedTensorSublattice.model_integral_pos local_property_transfer model_integral_pos

theorem height_bound_from_conductor_sum : AmpleSzpiroBound := BoundedTensorSublattice.szpiro_of_model_integral_bound local_property_transfer szpiro_of_model_integral_bound

theorem height_bound_from_conductor : HeightBoundFromConductor := BoundedTensorSublattice.squareThickening local_property_transfer weighted_local_curve_bound

theorem finitely_many_curves_with_gain : FinitelyManyCurvesWithGain := BoundedTensorSublattice.finite_pairs local_property_transfer finite_family_of_scaled_local_bounds

theorem spread_gain_examples_exist : SpreadGainExamplesExist :=
  BoundedTensorSublattice.curve_existence_of_inputs (second_effective_companion scheme_inputs_hold change) point_bound_inputs.compat11 final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

theorem exists_genus_three_ample_mass_two : ExistsGenusThreeAmpleMassTwo := BoundedTensorSublattice.final_consequence spread_gain_examples_exist

theorem log_pluriform_criterion : LogPluriformCriterion := BoundedTensorSublattice.log_pluriform_criterion scheme_inputs_hold

end ArithmeticCore.BogomolovMiyaokaYauTheory
