/- Reading edition
Combines Lie algebra estimates, domain symmetries, and arithmetic inputs to obtain
eventual chart bounds, uniform counting estimates, and the explicit constants formulation.
-/

import P.SpecialPoints.P.ParametrizationAndLiftCountingAssembly
import P.SpecialPoints.A.AnalyticLiftingWithCongruenceMonodromy
import P.SpecialPoints.M.MonodromyNilpotenceAndLiftGrowth
import P.SpecialPoints.P.PeriodicReductionAndPolynomialGrowth
import P.SpecialPoints.C.ComplexAdjointFlowsAndWeightEstimates
import P.SpecialPoints.C.CompatibleWeightsForCombinedFlows
import P.SpecialPoints.W.WeightedBoundsForNilpotentTranslations
import P.SpecialPoints.A.ArithmeticActionAndCountingBounds
import P.SpecialPoints.F.FramePullbacksAndOrbitRepresentatives
import P.SpecialPoints.K.KillingFormTransportContraction
import P.SpecialPoints.F.FiniteThetaEquationsAndEventualBounds
import P.SpecialPoints.N.NormalizedThetaPairCharts
import P.SpecialPoints.A.AdmissibleThetaSetupAssembly
import P.SpecialPoints.T.TowerBoundsForUniformCoordinates
import P.SpecialPoints.U.UniformityFromSpecialSetGeometry

set_option autoImplicit false
namespace PureShimuraBounds2.HeightSizeComparisons.everyAtom
open FinitenessBranchBridge ThetaChartSetup
variable (o : Hypotheses)
include o
theorem exists_supported_translate_relation : ProjectedTransportBound := KillingFormTransport.exists_supported_translate_relation (lie_comparison o) (lie_domain_fact o)
theorem mid : ExistsCommutingIdempotentInverse := KillingFormTransport.mid (lie_comparison o) (lie_domain_fact o) (bridge_level_input o) (bridge_level_aux_input o)
theorem eventual_domain_and_chart_bounds : EventualDomainAndChartBounds := EventualChartEstimates.eventual_domain_and_chart_bounds (scale_factor_fact o) (exists_supported_translate_relation o) (mid o)
theorem top : HeightSizeComparisons.uniformFromCore :=
  have k := ChartBounds.k1_2 (adapted_valuation_estimates4 o) (local_expansion_chart_bound o)
  HeightSizeComparisons.FrameCountingBounds.top (chart_bound_scale o) leadingCoefficientSpace AnalyticUnitComparison.tagCoordMap
    (TorusAnalyticVanishing.lift (chart_bound_scale o) (algebraic_integer_galois2 o) (bridge_filtration_input o) fun D => ⟨(local_expansion_chart_bound o D).2.2.1, (local_expansion_chart_bound o D).1⟩) UniformResiduesBelowDepth.wittVariables
    (AnalyticDiscComparisons.growth_consequence_of_point_hypotheses ⟨n_side_input o, domain_automorphism_properties o, PureShimura2.N.MatrixExponential.exp_properties, chart_bound_scale o⟩)
    (NilpotentOrbitEstimates.relfinrank_bounds_of_orbit_card k ChartBounds.shiftedCentralBlock (ChartBounds.finiteness_of_uniform_weight_bounds k (eventual_domain_and_chart_bounds o)) (RationalSlTwoWeights.compatible_weights_of_flow_estimates (eventual_domain_and_chart_bounds o) k ChartBounds.shiftedCentralBlock)) frame_graph_parametrization counting_bound_on_lift_image
    (ArithmeticActionCounting.counting_bound_of_action_estimates (canonical_heights_finiteness o) (local_expansion_product o) (holomorphic_transcendence_degree_rules o) RationalSlTwoWeights.sum_single_mul_eq)
theorem explicit_constants_form2 (a : ChartsFromBoundedThetaData) : UniformPointCoordinateBounds := Nonempty.elim (rank_structure o) fun S =>
  F.TowerBounds.assemble_uniform_coordinate_bounds (F.everyAtom.toFamily2 o) (F.everyAtom.survives o) (F.LevelReduction.assemble_level_degree_bounds (theta_paired_row_product o) (F.everyAtom.special_sets_and_minimal_closure o)) (F.everyAtom.hFinMod o) ⟨S, F.everyAtom.hcLe2 o S⟩
    (ThetaChartSetup.counting_consequence_of_index_bound (top o) PolynomialFiberBounds.exists_growth_function a (eventual_domain_and_chart_bounds o) (EventualChartEstimates.chart_estimates (projective_theta_image_invariance2 o) (degree_height_comparison o)
      (entrywise_analytic_degree_bound o) (adapted_polynomial_basis2 o) (bounded_wronskian_power_expansion2 o) (component_bounds_transfer o) (height_growth_prop o)
      (eventual_domain_and_chart_bounds o)) (F.everyAtom.withTensor o) (quadratic_projection_bound o))
end PureShimuraBounds2.HeightSizeComparisons.everyAtom
