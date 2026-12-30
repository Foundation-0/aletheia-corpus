module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Implications
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem jacobianConeImage_of_stages (hA : SymplecticActionSiegel) (hM : MinkowskiReduction)
    (hD : ImagDetMaximum) (hR : SiegelReductionOf) (hMem : LevelThetaMem)
    (hSpan : LevelThetaSpan) (hN : ThetaFunctionNonzero) (hT : ThetaFunctionTransformationOf)
    (hS : ThetaConstantSmooth) (hRed : FrameJacobianNonvanishingReduced)
    (hTr : FrameJacobianTransportOf) (hF : FrameJacobianNonvanishingOf)
    (hChi : ChiDecayReduced) (hJS : FrameJacobianSmooth) (hJM : JacobianModularRoots)
    (hJC : JacobianConeClosedOffOf) (hJP : JacobianConeIdealPrimeOf) (hSD : SiegelDimensionBound)
    (hJTd : JacobianConeTrdegBoundOf) (hG : GraphPresentationExists)
    (hDens : ZeroLocusClosureOffDisc) (hH : HypersurfaceComplementConnected)
    (hL : LinewisePolynomial) (hMc : MonicCoverConnectedOf) (hI : ImmersionOpenIntoGraph)
    (hImg : JacobianConeImageOf) : JacobianConeImage :=
  hImg (hJP hS hJS) (hJTd hSD)
    (frameJacobianNonvanishing_of_stages hA hM hD hR hMem hSpan hN hT hS hRed hTr hF) hS hJS
    (hJC hA (siegelReduction_of_stages hA hM hD hR) hJM hS hJS hChi) hG hDens (hMc hH hL) hI

theorem thetaJacobianImage_of_stages (hJ : JacobianConeImage) (hH : HalfPeriodsNoCommonZero)
    (hC : ThetaChiNonvanishingOf) (hO : ThetaJacobianImageOf) : ThetaJacobianImage :=
  hO hJ (thetaChiNonvanishing_of_stages hH hC)

end AbcNumberFields.ThetaHeights
