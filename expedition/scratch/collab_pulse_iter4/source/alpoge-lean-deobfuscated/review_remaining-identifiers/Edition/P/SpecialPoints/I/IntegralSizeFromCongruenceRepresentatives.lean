/- Reading edition
Combines finite congruence representative bounds with arithmetic and geometric hypotheses
to obtain a uniform integral size estimate with an explicit enlarged growth function.
-/

import P.SpecialPoints.I.IntegralSizeInputAssembly
import P.SpecialPoints.F.FrameHeightCriterionAssembly
import P.SpecialPoints.N.NormalizedThetaChartsAndCongruences
import P.SpecialPoints.K.KillingFormAndCongruenceReduction
import P.SpecialPoints.C.ComplexExtensionInputTransfer
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds
import P.SpecialPoints.I.IteratedGrowthBoundConversions

set_option autoImplicit false
namespace PureShimuraBounds2.Z.everyAtom
open PureShimura2 PureShimura2.Z
theorem budget (o : CompatibilityConditions) : ThetaRatioHeightBound := have i := (PureShimuraBounds2.K.SupportingConsequences.defectIdeal K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.kerFixedField K.everyAtom.coordinate_height_transfer K.everyAtom.complex_equivalence_extension K.everyAtom.complex_fiber_witnesses)
  assemble_integral_size_input o i (fun y => IndexBound.transfer_of_complex_extension_inputs y i K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.complex_equivalence_extension) (FrameHeightCriterion.frame_height_criterion_of_decay o.h0 o.f1 o.p1 o.hStep16) ThetaRatiosAndUnitValues.normalized_theta_chart_bounds (ThetaRatiosAndUnitValues.theta_ratio_bound_of_congruence (logT.theta_congruence_up_to_sign o.cn o.height_bound_of_offdiag PureShimura2.Z.A.den PureShimura2.Z.A.hPolar))
theorem fin {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (r : PureShimuraBounds2.AdaptedPolynomialBasis F) (s : ValuationMatrixBounds.ArithmeticActionClosedSetCriterion F) : ThetaTorsionAndClosedSubgroupBounds (hxPolar (hxPolar F)) := GenericValueBounds.subalgebra_eq_top_of_generators _ (N.ground_iterate99 g) (GenericValueBounds.bounded_congruence_reduction F g r s)
theorem integral_size_of_representatives (o : CompatibilityConditions) {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (n : ExplicitInequalities2 F S) (r : PureShimuraBounds2.AdaptedPolynomialBasis F) (c : ValuationMatrixBounds.ProjectiveThetaImageInvariance F) (t : ValuationMatrixBounds.PeriodCoordinateTopology F) (m : ValuationMatrixBounds.SummableGramOverCongruence F)
    (p : ValuationMatrixBounds.ThetaDecayBeatsPolynomial F S) (d : ValuationMatrixBounds.PowerGrowthBound F S) (q : ValuationMatrixBounds.UniformThetaChartAnalyticBounds F S) (f : ThetaTorsionAndClosedSubgroupBounds F) : uniformIntegralSizeFromHeight (hxPolar (integerLogHeight (hxPolar (hxPolar F)))) S :=
  ThetaGraphInputTransfer.integral_size_of_representatives (budget o) _ S (N.ground_iterate99 g) (ThetaGraphInputTransfer.fixesLowVectors_iff_dvd F S g n r c t m p d q f)
end PureShimuraBounds2.Z.everyAtom
