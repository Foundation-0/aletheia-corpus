/- Reading edition
Assembles the individual polynomial, growth, covering and analytic reduction results into
the structure of auxiliary parameter estimates.
-/

import P.GeometricBounds.C.ConnectedCoverAlgebraicIndependence
import P.GeometricBounds.C.CoverGrowthFromClosedBall
import P.GeometricBounds.P.PullbackTransferUnderCoordinateChanges
import P.GeometricBounds.S.ScaledAutomorphismsFromUniformizer
import P.GeometricBounds.D.DisjointCoverMeasureDecomposition
import P.GeometricBounds.F.FiniteCoverPullbackProperties
import P.GeometricBounds.C.CurveDegreeAttainment
import P.GeometricBounds.C.CurveCuspChartFactsAssembly
import P.GeometricBounds.C.CuspChartPropertiesAssembly
import P.GeometricBounds.C.CuspHalfRadiusCoverAssembly
import P.GeometricBounds.S.SeparatedCuspDiscsAndCurveDecomp
import P.GeometricBounds.W.WeightedSpaceInclusionAndGrowth
import P.GeometricBounds.R.RegularTupleDiscriminantLowerBound
import P.GeometricBounds.M.MultivariatePolynomialStabilityBall
import P.GeometricBounds.L.LocalSheetsOrderAssembly
import P.GeometricBounds.G.GenericLineRestrictionPreservesStructure
import P.GeometricBounds.E.ExteriorDiskGrowthBound
import P.GeometricBounds.L.LiouvilleFromRemovableSingularity
import P.GeometricBounds.M.MassFinitenessAndSpanClosure
import P.GeometricBounds.R.RegularFunctionFactsAssembly
import P.GeometricBounds.R.RegularFunctionPolynomialInterpolation
import P.GeometricBounds.D.DualCoordinateChangeForIndependence
import P.GeometricBounds.L.LogNormOscillationAndWeightBound
import P.GeometricBounds.L.LocalSectionFunctionAssembly
import P.GeometricBounds.P.PointwiseWeightedBoundAssembly
import P.GeometricBounds.F.FiniteCoversOfThePuncturedDisc
import P.GeometricBounds.L.L2RemovableSingularityExtension
import P.GeometricBounds.L.LeadingScaledAutomorphismNormalization
import P.GeometricBounds.C.ConnectedComponentsOfFiniteCovers
import P.GeometricBounds.D.DerivativeControlBySlicing
import P.GeometricBounds.N.NonvanishingFromCountingPrerequisites

namespace ArithmeticCore.MilnorWood2.ChartCover2

theorem analytic_chart_steps : AnalyticChartSteps where
  localVariation := mv_polynomial_stability_ball
  initialBound4 := exterior_circle_growth_bound
  initialAux2 := punctured_disc_cover_by_power_maps
  stepInput4 := nonvanishing_from_counting
  stepBound4 := l2_removable_singularity
  chartFacts2 := chart_localization_holds
  measureAndSpan := measure_and_span_facts_holds
  everywhereRegular := pullback_cover_properties
  liouville := liouville_from_removable_singularity
  substBound := regular_function_algebra_assembly
  substAux := regular_tuple_lower_bound
  derivBound2 := regular_function_facts_assembly
  restrictionFacts := slice_properties
  frameRigidity2 := line_restriction_facts
  bernstein := cover_exterior_growth_from_ball
  oscillation := weight_oscillation_assembly
  pointwise := pointwise_weighted_bound_assembly
  chartBound4 := local_sheets_order_assembly
  chartAux := weighted_space_growth_assembly
  cone_reduction_inputs := connected_cover_indep_assembly
  globalInputs := local_section_function_assembly
  baseInput6 := coordinate_change_transfer_reduction
  basePrep := cover_measure_decomp_proof
  base2 := scaled_auto_groupoid_properties
  extensionBound2 := leading_scaled_auto_holds
  regularity5 := dual_coordinate_result
  weightBound5 := curve_cusp_decomp_assembly
  weightAux2 := cusp_half_radius_assembly
  restrictBound := curve_cusp_chart_facts_assembly
  restrictAux := cusp_chart_properties_assembly
  finalBound4 := curve_degree_result

end ArithmeticCore.MilnorWood2.ChartCover2
