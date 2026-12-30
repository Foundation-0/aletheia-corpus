module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem siegelReduction_of_stages (hA : SymplecticActionSiegel) (hM : MinkowskiReduction)
    (hD : ImagDetMaximum) (hR : SiegelReductionOf) : SiegelReduction :=
  hR hA hM hD

theorem thetaFunctionTransformation_of_stages (hA : SymplecticActionSiegel)
    (hMem : LevelThetaMem) (hS : LevelThetaSpan) (hN : ThetaFunctionNonzero)
    (hT : ThetaFunctionTransformationOf) : ThetaFunctionTransformation :=
  hT hA hMem hS hN

theorem thetaProductsSpan_of_stages (hA : SymplecticActionSiegel) (hM : MinkowskiReduction)
    (hD : ImagDetMaximum) (hR : SiegelReductionOf) (h₁ : LevelThetaMem) (h₂ : LevelThetaSpan)
    (h₃ : LevelThetaProduct) (h₄ : ProductCoeffDominance) (h₅ : ProductsSpanReducedOf)
    (hT : LevelThetaTransport) (hP : ThetaProductsSpanOf) : ThetaProductsSpan :=
  hP hA (siegelReduction_of_stages hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem frameJacobianNonvanishing_of_stages (hA : SymplecticActionSiegel)
    (hM : MinkowskiReduction) (hD : ImagDetMaximum) (hR : SiegelReductionOf)
    (hMem : LevelThetaMem) (hSpan : LevelThetaSpan) (hN : ThetaFunctionNonzero) (hT : ThetaFunctionTransformationOf)
    (hS : ThetaConstantSmooth) (hRed : FrameJacobianNonvanishingReduced)
    (hTr : FrameJacobianTransportOf) (hF : FrameJacobianNonvanishingOf) :
    FrameJacobianNonvanishing :=
  hF hA (siegelReduction_of_stages hA hM hD hR) hRed
    (hTr hA (thetaFunctionTransformation_of_stages hA hMem hSpan hN hT) hS)

theorem thetaConeImage_of_stages (hA : SymplecticActionSiegel) (hM : MinkowskiReduction)
    (hD : ImagDetMaximum) (hR : SiegelReductionOf) (hMem : LevelThetaMem) (hSpan : LevelThetaSpan)
    (hN : ThetaFunctionNonzero) (hT : ThetaFunctionTransformationOf)
    (hS : ThetaConstantSmooth) (hRed : FrameJacobianNonvanishingReduced)
    (hTr : FrameJacobianTransportOf) (hF : FrameJacobianNonvanishingOf)
    (hChi : ChiDecayReduced) (hC : ThetaConeClosedOffOf) (hP : ThetaConeIdealPrimeOf)
    (hTd : ThetaConeTrdegBound) (hG : GraphPresentationExists) (hZ : ZeroLocusClosureOffDisc)
    (hH : HypersurfaceComplementConnected) (hL : LinewisePolynomial)
    (hMc : MonicCoverConnectedOf) (hI : ImmersionOpenIntoGraph) (hImg : ThetaConeImageOf) :
    ThetaConeImage :=
  hImg (hP hS) hTd
    (frameJacobianNonvanishing_of_stages hA hM hD hR hMem hSpan hN hT hS hRed hTr hF) hS
    (hC hA (siegelReduction_of_stages hA hM hD hR)
      (thetaFunctionTransformation_of_stages hA hMem hSpan hN hT) hS hChi) hG hZ (hMc hH hL) hI

theorem thetaChiNonvanishing_of_stages (hH : HalfPeriodsNoCommonZero)
    (hO : ThetaChiNonvanishingOf) : ThetaChiNonvanishing :=
  hO hH

theorem thetaBiconeImage_of_stages (hA : SymplecticActionSiegel) (hM : MinkowskiReduction)
    (hD : ImagDetMaximum) (hR : SiegelReductionOf) (hMem : LevelThetaMem) (hSpan : LevelThetaSpan)
    (hN : ThetaFunctionNonzero) (hT : ThetaFunctionTransformationOf)
    (hS : ThetaConstantSmooth) (hRed : FrameJacobianNonvanishingReduced)
    (hTr : FrameJacobianTransportOf) (hF : FrameJacobianNonvanishingOf)
    (hChi : ChiDecayReduced) (hHalf : HalfPeriodsNoCommonZero) (hFS : ThetaFunctionSmooth)
    (hZR : ZJacobianNonvanishingReduced) (hZ : ZJacobianNonvanishingOf)
    (hBC : ThetaBiconeClosedOffOf) (hBP : ThetaBiconeIdealPrimeOf)
    (hBTd : ThetaBiconeTrdegBound) (hG : GraphPresentationExists)
    (hDens : ZeroLocusClosureOffDisc) (hH : HypersurfaceComplementConnected)
    (hL : LinewisePolynomial) (hMc : MonicCoverConnectedOf) (hI : ImmersionOpenIntoGraph)
    (hImg : ThetaBiconeImageOf) : ThetaBiconeImage :=
  hImg (hBP hFS) hBTd
    (frameJacobianNonvanishing_of_stages hA hM hD hR hMem hSpan hN hT hS hRed hTr hF)
    (hZ hA (siegelReduction_of_stages hA hM hD hR)
      (thetaFunctionTransformation_of_stages hA hMem hSpan hN hT) hFS hZR) hS hFS
    (hBC hA (siegelReduction_of_stages hA hM hD hR)
      (thetaFunctionTransformation_of_stages hA hMem hSpan hN hT) hFS hChi hHalf)
    hG hDens (hMc hH hL) hI

end AbcNumberFields.ThetaHeights
