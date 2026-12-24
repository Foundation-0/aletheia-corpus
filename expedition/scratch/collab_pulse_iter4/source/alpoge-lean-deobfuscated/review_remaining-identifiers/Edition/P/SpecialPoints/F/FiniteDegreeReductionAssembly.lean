/- Reading edition
Combines hypotheses on automorphisms, analytic coordinates, valuations, and Lie algebra
constructions to establish the quantitative reduction bound for finite degree steps.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatements
import P.PureShimura.G.GaloisThetaQuotientsAndHeightBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
set_option autoImplicit false
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimuraBounds2.Setup6

theorem hOneLe12 (aut : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (fn : GaloisTransportOfHomomorphisms) (cr : TangentSymplecticCorrespondence.RankEmbeddingsFromSampling) (hProd5 : TangentSymplecticCorrespondence.ThetaCoordinateCompatibility) : FiniteDegreeReductionBound := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.reduction_lemma (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (segmentProfile B (constantLift B (by omega)) (segmentProfile B (j := 0) le_rfl le_rfl)) (constantLift B (by omega))) (standardProductBasis l)),
    fun p _ v j q => TangentSymplecticCorrespondence.centralizerSet.heights_bounded_of_inputs aut cn sl hBridge3 fn hProd5 h i.seq2 n p v j (by omega)⟩

end PureShimuraBounds2.QuantitativeReduction
