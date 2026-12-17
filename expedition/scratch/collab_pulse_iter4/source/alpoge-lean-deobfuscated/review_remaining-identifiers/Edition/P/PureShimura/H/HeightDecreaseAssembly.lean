/- Reading edition
Combines an equidistribution input, chart integrality from the bridge, and the height
decrease reduction to derive the target statement by feeding the stated hypotheses through
each component in turn.
-/

import P.PureShimura.H.HeightDecreaseViaWronskians
import P.PureShimura.B.BoundedAlgebraicRestrictedPolynomialRoots
import P.PureShimura.D.DerivationExtensionsAndConjugateDensity
import P.PureShimura.I.ImplicitDifferentiabilityAndDetScaling
import P.PureShimura.M.MatrixTwistAndBoundPolynomialAssembly

set_option autoImplicit false
namespace PureShimura2.ModelValuationsAndHeights.H.X

theorem assemble_from_equidistribution_and_charts (fr : EmbeddingValuationEquidistribution) (exists_root2 : ChartIntegralityFromBridge) (hJT : HeightDecreaseFromInputs) : DomainComparisonMultiplierStage := fun bs hBaseData pr down hxBound sc hMapLogJacobianDet slotDegree tb hProdReducesToZero ld ch =>
  hJT hBaseData hMapLogJacobianDet (spanProductsTransfer_holds hBaseData hxBound (W.Dehomogenization.transcendence_main2 Siegel2.F.complex_extensions_and_independence hProdReducesToZero tb) (exists_root2 hBaseData) (Y.uniformPeriodBound_holds ld tb)
    (IntegralityAndLevelBounds.main_statement_of_hypotheses bs hBaseData pr down slotDegree ch (exists_root2 hBaseData) (Reduction25.analyticOnNhd_of_differentiableOn hBaseData pr sc) (Y.size2 fr)))

end PureShimura2.ModelValuationsAndHeights.H.X
