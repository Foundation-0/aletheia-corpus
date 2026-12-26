/- Reading edition
Combines point bounds, valued function fields, addition laws, tangent frames
and box estimates. With the definability and growth hypotheses these yield
explicit bounds, degree difference bounds and a local logarithmic norm bound.
-/

import P.Vojta.I.IngredientBundleAndMainExplicitBounds
import P.SurfaceInequalities.B.BoxEstimatesAndFrameHeightBounds

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory Inputs

theorem includeDirections : AuxiliaryHypotheses :=
  ⟨point_bound_inputs, (ValuedFunctionFields.Assembly6.done ValuedFunctionFields.block_data).2.2.1, mainInputs_holds.additionLawsExistIff point_bound_inputs, TangentFrame.place_properties, boxEstimates_holds, bounded_fibers_box_estimates⟩

theorem DefinabilityAndHeightStatements.combinedExplicitBounds (h : DefinabilityAndHeightStatements) (t : AuxiliaryInputs) (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2)
    (s : EquivariantFiltrationPair.DualisingSmoothnessCriterion) (f : ReductionIndexSupportAndVanishing) (v : hasBasicBound.logDifferentialDependence) (p : PlaneModelHeightBound) (G : ℕ → ℕ) (c : Computable G) (r : GrowthRelationBound G) :
    CombinedExplicitBoundsForm ∧ EffectiveDegreeDifferenceBounds ∧ EffectiveLocalLogNormBound :=
  have d := h.auxiliary_conclusions includeDirections (h.gadget_inputs_of_ingredients t includeDirections (CurveModuli.ResidueCriterionForApproximation.done point_bound_inputs.degreeSub point_bound_inputs.saturated_of_lift_base point_bound_inputs.tail4))
    (Loc.jump_iterate_property point_bound_inputs (ExistsParameterWitness.done point_bound_inputs) includeDirections.val) (wide_scale_of_dependence v)
  h.hProjBound (second_effective_companion k w) bounded_fibers_box_estimates s f p (h.computable_growth_bound_holds G c r) d.1 d.2

end ArithmeticCore.Vojta
