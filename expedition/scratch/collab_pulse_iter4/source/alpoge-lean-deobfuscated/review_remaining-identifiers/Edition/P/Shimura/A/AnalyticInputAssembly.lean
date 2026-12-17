/- Reading edition
Combines matrix analytic closure and Siegel complex structure facts to verify the analytic
input bundle, then derives the product chart input and the curve transcendence bound.
-/

import P.Shimura.C.CurveTranscendenceBound
import P.Shimura.P.ProductCharts
import P.PureShimura.P.PointCountConsequences
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelActionCocycle
import P.Siegel.S.SiegelDomainAnalyticity
import P.Siegel.C.ComplexStructureDerivative
import P.MixedShimura.U.UpperHalfPlaneMatrixGrowthEstimates
import P.MixedShimura.S.StandardSymplecticRepresentation

set_option autoImplicit false
namespace MixedShimura3.A
open Siegel2.AnalyticUniformization
theorem indexEmbed (x : LieAndAnalyticInputs) : Gate :=
  have hCombinedSpec := siegel_analyticity_proof place_extension complex_structure_of_siegel_point siegel_action_properties
  ⟨complex_structure_of_siegel_point, action_cocycle_from_calculus place_extension, hCombinedSpec, MixedShimura2.AnalyticUniformization.StandardSymplecticRep.standard_rep_from_inputs place_extension complex_structure_of_siegel_point hCombinedSpec (complex_structure_deriv_from_inputs place_extension complex_structure_of_siegel_point hCombinedSpec),
    MixedShimura2.AnalyticUniformization.matrix_growth_of_half_plane_bounds complex_structure_of_siegel_point siegel_action_properties hCombinedSpec schwarz_pick_upper_half_plane_proof, PureShimura2.EntrywiseAnalyticAt.P.equivariant_matrix_form_of_hyps x.cone x.ch x.aut x.hc x.chartBound_scale x.lv⟩
theorem product_chart_input_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) : LocalChartFamilyExists := product_chart_input a x (indexEmbed x)
theorem curve_transcendence_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (l1 : SpecialSubvarietyAxioms) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (locUnif : ProjectionDimensionBound) : CurveTranscendenceBound :=
  curve_transcendence_bound a x (indexEmbed x) atlas en l1 exists_singleton_norm_lower_bound locUnif (product_chart_input_holds a x)
end MixedShimura3.A
