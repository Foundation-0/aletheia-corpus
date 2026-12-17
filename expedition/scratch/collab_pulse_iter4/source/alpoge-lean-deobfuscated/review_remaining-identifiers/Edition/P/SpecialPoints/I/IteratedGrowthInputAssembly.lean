/- Reading edition
Combines auxiliary results to obtain coefficient descent, torsion value and scheme
estimates at a common growth scale using 784 iterations.
-/

import P.SpecialPoints.C.CoreInputAssemblyOfDerivedStatements
import P.SpecialPoints.I.IteratedBoundExtraction
import P.SpecialPoints.P.PeriodDichotomyFromIteratedBounds
import P.SpecialPoints.M.MainBoundAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.CoreInputAssembly
open PureShimura2 PureShimuraBounds2.WeightedTensor
variable (o : CoreSiegelAndProjectionInputs)
include o
theorem w0 (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : X.RankStatement (hxPolar^[784] F) ∧ X.NumericalBounds (hxPolar^[784] F) ∧ X.uniformAuxiliaryChartBounds (hxPolar^[784] F) :=
  ⟨localCharts_of_scaled_bounds g (@local_chart_existence (degree_scaleCols_le g) o), numerical_bounds_of_domain_bounds g (@distance_comparison_bounds (degree_scaleCols_le g) o), coordinateTail g (@rank_bound2 (degree_scaleCols_le g) o)⟩
theorem coefficient_descent_at_iterated_scale (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : Ackermann2.IrreducibleDatumRowScheduleBound (hxPolar^[784] F) := ProjectiveImageBounds.simple_datum_bound_of_invariant g (@modular_form_generators (degree_scaleCols_le g) o)
theorem vertexSetoid (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : Ackermann2.VanishingCriterionRowScheduleBound (hxPolar^[784] F) := ProjectiveImageBounds.dimension_bound_of_small_point g (@vanishing_combined (degree_scaleCols_le g) o)
theorem torsion_bound_of_integrality_input (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) (e : LatticeExpressionJoinBound.PeriodRepresentationBounds F) : ThetaCoordinateBounds.BoundedPeriodDichotomy (hxPolar^[784] F) :=
  ProjectiveImageBounds.period_dichotomy_of_inputs g (@orbit_finiteness (degree_scaleCols_le g) o) (@vanishing_estimate (degree_scaleCols_le g) o) (@further_property_final (degree_scaleCols_le g) o) e
theorem scheme_bound_of_auxiliary_inputs (down2 : ModelValuationsAndHeights.PrimeZeroLocusOpenDense) (hxBound3 : ModelValuationsAndHeights.derivationExtends) (swapLabel : ModelValuationsAndHeights.ChartBallJacobianDetBound) (map_log_jacobian_det : ModelValuationsAndHeights.existsUnitJacobianMinor) (tb : W.zeroTubeVolumeBound) (intCast_mulVec_eq : ModelValuationsAndHeights.PeriodRepresentationOfChartBounds) (haStep : ModelValuationsAndHeights.DenseTransverseLinearMaps) (S : Scheme2) (xs2 : SubdataAndModularForms.thetaFrameFromSpanningSections S)
    (hZero5 : W.RationalImageAndCanonicalHeightBound S) (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : X.uniformAuxiliaryCoordinateData (hxPolar^[784] F) S := fun D n R c a b => by
  letI := degree_scaleCols_le g
  exact (main_bound_of_inputs o.hDefiningMatrixInput (model_chart_reduction_bridge o) xs2 hZero5 o.hFinitenessInput (stabilizer_index_bound o) down2 hxBound3 swapLabel map_log_jacobian_det tb intCast_mulVec_eq haStep (orbit_finiteness o) (vanishing_estimate o) (further_property_final o)
    (vanishing_second_estimate o) (binary_field_height o) (log_disc_second_bound o) D n R c a b).imp fun _ h => ⟨h.1.trans (iterate_le_ninety_nine_iter g (by decide) R), h.2⟩
end PureShimuraBounds2.CoreInputAssembly
