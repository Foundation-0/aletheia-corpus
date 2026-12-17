/- Reading edition
Extracts two auxiliary consequences of the combined analytic number theory hypotheses,
using explicit numerical choices of 24 and 2 in the second.
-/

import P.SpecialSubvarieties.C.CombinedInputWithConstant
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge
import P.Siegel.E.EffectiveExponentAssembly

namespace PureShimuraBounds2.J
theorem to_combined_input (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : FinitenessBranchBridge.Hypotheses := ⟨h.to_combined_input.zeroFreeRegion, h.to_combined_input.ch⟩
theorem abs2 (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : X.AbsoluteConstantsBoundedAtLargeScale := fun _ b =>
  ⟨b, ⟨24, le_trans (by decide) b, h.ch⟩, 2, le_trans (by decide) b, fun k _ _ => Siegel2.ValuationGaloisDescent.DiscriminantPrimeFactorBound.P.hKRate k⟩
end PureShimuraBounds2.J
