/- Reading edition
Combines many ingredient hypotheses with an Ackermann-style scale to show that the main
statement holds with a constant bounded by a fixed level of the hierarchy, for dimensions
up to the scale.
-/

import P.PureShimura.C.ConstantSchedulesForHeightBounds
import P.PureShimura.T.TowerScheduleConstants
import P.PureShimura.C.ChartScheduleEncodedBounds
import P.PureShimura.A.AckermannLevelEncodedBoundsAssembly
import P.PureShimura.H.HeightDecreaseConstantBound
import P.PureShimura.U.UnitJacobianScheduleTransfer
import P.PureShimura.H.HeightDecreaseAssembly

set_option autoImplicit false
namespace PureShimura2.ModelValuationsAndHeights.H.X
open W PureShimuraBounds2 PureShimuraBounds2.Setup6 PureShimuraBounds2.Schedule
theorem exists_main_constant_bound {R : ℕ} (hContainsSL : ScaleAtLeast65536 R) (bs' : ThetaBaseExistence) (model_chart_reduction_bridge_holds : ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) (down2 : PrimeZeroLocusOpenDense) (hxBound3 : derivationExtends) (sc : ChartBallJacobianDetBound) (map_log_jacobian_det : existsUnitJacobianMinor) (tb : zeroTubeVolumeBound)
    (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (sd : DenseTransverseLinearMaps) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, Schedule.rowSchedule (fun h : crossIntegralityBound => h n) c :=
  have hAuxEstimate := F.exists_chart_constant_bound hContainsSL model_chart_reduction_bridge_holds h
  exists_le_ack_add (j := 2) (k := 112) (SpanProof.row_schedule_bound_of_unit_jacobian (hundred_le_lam hContainsSL) map_log_jacobian_det (exists_le_ack_add (j := 30) (k := 82) (spanProductsTransfer_bound (hundred_le_lam hContainsSL) model_chart_reduction_bridge_holds hxBound3 (standardProductBasis h)
    (fun e l => (Dehomogenization.monic_height_constant_le_A1 hContainsSL Siegel2.F.complex_extensions_and_independence tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (ack_iterate_mono_index (by decide))), p.2⟩)
    (ignoreExtra (AlgebraicTransitivity.alg_transitivity_constant_le_A3 hContainsSL (Setup6.constantLift (j := 0) hContainsSL (by decide)))) (ignoreExtra hAuxEstimate) (fun e l => ignoreExtra (Y.exists_dual_constant_bound hContainsSL tb (l.trans h)))
    (exists_le_ack_add (j := 21) (k := 61) (IntegralityAndLevelBounds.uniform_schedule_of_component_bounds (hundred_le_lam hContainsSL) bs' model_chart_reduction_bridge_holds pr down2 (Reduction25.analyticOnNhd_of_differentiableOn model_chart_reduction_bridge_holds pr sc) (standardProductBasis h)
      (fun e l => ignoreExtra (LT.A.AuxiliaryBounds.exists_bounded_row_schedule hContainsSL log_deriv_constant_1280 (Setup6.constantLift (j := 0) hContainsSL (by norm_num)) (l.trans h))) (ignoreExtra (K.chart_schedule_bound_exists hContainsSL bs' model_chart_reduction_bridge_holds pr down2 cast_val_of_dvd sd h)) (ignoreExtra hAuxEstimate)
      fun e l => exists_le_ack_add (j := 60) (k := 1) (Y.exists_local_global_constant (hundred_le_lam hContainsSL) (standardProductBasis (l.trans h)) (Setup6.ad (j := 0) hContainsSL (l.trans h) (Setup6.constantLift hContainsSL (by decide)))))))))
end PureShimura2.ModelValuationsAndHeights.H.X
