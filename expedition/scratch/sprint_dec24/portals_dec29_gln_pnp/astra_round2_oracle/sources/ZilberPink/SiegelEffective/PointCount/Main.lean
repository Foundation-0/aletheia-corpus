import ZilberPink.SiegelEffective.PointCount.Count
import ZilberPink.SiegelEffective.RegularZeros.Chains
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.ComplexStructure
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.SymplecticAction
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.Equivariance
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ExponentialSums
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaModerateGrowth
import ZilberPink.ModularEffective.Relations.LowCase
import ZilberPink.ModularEffective.Relations.GenericPoint
import ZilberPink.ModularEffective.Relations.Relation
import ZilberPink.ModularEffective.Counting.Constants
import ZilberPink.ModularEffective.Counting.Descent

set_option autoImplicit false
namespace SiegelEffective.C

theorem pointCount_holds : ModularEffective.EffectivePointCount :=
  have h := KhovanskiiBound.Final.leaves
  ModularEffective.cnt_holds h.alg (ModularEffective.cst_holds h.alg h.reg) (ModularEffective.low_holds h.alg
    (h.hyp h.alg (h.lowDimApproximation₂ h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (ModularEffective.fork_holds ModularEffective.rel_holds ModularEffective.lift_holds))

theorem cnt_holds : PointCountBound :=
  cnt_of AV.complexFunctionCalculus_holds pointCount_holds (SiegelZilberPink.AxSchanuelOnArc.thetaModerateGrowthImplication_holds (SiegelZilberPink.AxSchanuelOnArc.thetaSeriesAnalyticImplication_holds SiegelZilberPink.AxSchanuelOnArc.analyticAt_exponential_sum))
    (SiegelZilberPink.AxSchanuelOnArc.J3_of_holds SiegelZilberPink.AxSchanuelOnArc.U1_holds SiegelZilberPink.AxSchanuelOnArc.J1_holds SiegelZilberPink.AxSchanuelOnArc.J2_holds)

end SiegelEffective.C
