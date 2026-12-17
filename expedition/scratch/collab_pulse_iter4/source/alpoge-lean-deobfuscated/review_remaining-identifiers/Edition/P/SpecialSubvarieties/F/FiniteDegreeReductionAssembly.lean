/- Reading edition
Combines many analytic, arithmetic and group theoretic hypotheses, including
uniformization, growth functions and invariance conditions, to derive the finite degree
reduction bound statement.
-/

import P.SpecialSubvarieties.R.RelativeTangentMonotonicityAndAssembly
import P.SpecialSubvarieties.A.AnalyticCurvesThroughVarieties
import P.SpecialSubvarieties.I.IntegerPairQuadraticFormBounds
import P.SpecialSubvarieties.T.ThetaDifferenceIdentities
import P.SpecialSubvarieties.T.ThetaDerivativeSystemHeightBounds
import P.SpecialSubvarieties.P.PolynomialExpressibleAnalyticFunctions
import P.SpecialSubvarieties.W.WeightedHomogeneousMonomialInvariance
import P.SpecialSubvarieties.L.LogarithmicDerivativeRelations
import P.SpecialSubvarieties.T.TangencyInputFromAnalyticHypotheses
import P.SpecialSubvarieties.C.CardinalityAndScalingBoundsForTopLevel

set_option autoImplicit false
namespace ZilberPink3.matrixTracedHeight
open Siegel2 MixedShimura2

theorem hOneLe12 (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement)
    (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (h0 : Special2.GlobalSections2) (good : UniformThetaBoundsAndRelations) (go : growthFunctionExists 7) (polynomial_cut_statement_holds : BoundedThetaChartEquations) (extendModuli : H.LinearFormsHeightBound (GrowthBounds.slotDegree 20)) (height_bound_of_global_sections : H.ThetaNullHeightBound2)
    (inv : H.InvariantCoordinateProductMemField) : FiniteDegreeReductionBound :=
  top h0 blockSumEmbedding go H.dyadicPolyClosure_proof H.bounded_polys_statement_holds H.exists_matrix_bounded_by_power H.pair_quadratic_form_bound (H.monomialInvariance_proof hPullCompat) height_bound_of_global_sections inv (tangent_input_proof routing_lower_bound hSum8 hAuxInput12 hStep53 ci rho_inv_mul_rho base_ad_cube_mul_vec b1 blockSumEmbedding good polynomial_cut_statement_holds)
    (height_bound_of_laurent_poly_and_tangent_inputs extendModuli (TangentMultiplicativeRelations.tangent_vector_lifting (local_tangent_of_computability c0 prime_to_p_torsion_generation2)) tangent_extension_proof symmetric_shift_proof (lie_envelope_dimension_of_flow (curve_vanishing_of_generation FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16 prime_to_p_torsion_generation2)) height_bound_of_tangent_estimate degree_closure_realization)

end ZilberPink3.matrixTracedHeight
