module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ThetaPresentations
public import AbcConjecture.NumberFields.ThetaHeights.Torus.AffineMapSymplectic
public import AbcConjecture.NumberFields.ThetaHeights.Torus.BiconeDimensionBound
public import AbcConjecture.NumberFields.ThetaHeights.Torus.BiconeLocalTransport
public import AbcConjecture.NumberFields.ThetaHeights.Torus.BiconeFourierCoefficients
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ConjugatePoint
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ThetaNullNonzero
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ProportionalNullsCongruent
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ProportionalNullsImage
public import AbcConjecture.NumberFields.ThetaHeights.Torus.BiconeTranscendenceDegree
public import AbcConjecture.NumberFields.ThetaHeights.Torus.CommonFactorLinearPart
public import AbcConjecture.NumberFields.ThetaHeights.Torus.QuadraticFactor
public import AbcConjecture.NumberFields.ThetaHeights.Torus.ThetaFormsBound
public import AbcConjecture.NumberFields.ThetaHeights.Torus.TorsionValuesImage
public import AbcConjecture.NumberFields.ThetaHeights.Torus.WronskianSingleValued

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem thetaPresentationsOut_of_imageCutOut (hCut : ThetaImageCutOutTwo)
    (hBD : BiconeDimensionBound) (hInj2 : ThetaMapInjectiveTwo) (hLift2 : TorusMapAffineLiftTwo)
    (hvE : ThetaVectorNonzeroEven) (hImmE : ThetaMapImmersionEven)
    (hDenseE : ThetaTorsionDenseEven) (hOverL : ThetaRelationsOverLLevels)
    (hFJI : FibreJacobianIntegralLevels) : ThetaPresentationsOut :=
  thetaPresentationsOut_of_torusStages nullClassNonzeroTwoOf_holds thetaFactorQuadraticTwoOf_holds
    affineTorusMapSymplecticTwoOf_holds torsionValuesGiveImageTwoOf_holds
    nullMapCongruentTwoOf_holds proportionalThetaNullsSameImageOfTwo_holds wronskianSingleValuedOfTwo_holds
    biconeLimitEquivalentOfTwo_holds thetaCommonFactorLinearOfEven_holds
    conjugateFibrePointOfEven_holds thetaBiconeTrdegBoundOf_holds hBD thetaFormsBound_holds hCut
    hInj2 hLift2 hvE hImmE hDenseE hOverL hFJI

theorem thetaPresentationsOut_of_imageCutOut_of_coefficients (hCut : ThetaImageCutOutTwo)
    (hSD : SiegelDimensionBound) (hCD : BiconeCoefficientDimension)
    (hInj2 : ThetaMapInjectiveTwo) (hLift2 : TorusMapAffineLiftTwo)
    (hvE : ThetaVectorNonzeroEven) (hImmE : ThetaMapImmersionEven)
    (hDenseE : ThetaTorsionDenseEven) (hOverL : ThetaRelationsOverLLevels)
    (hFJI : FibreJacobianIntegralLevels) : ThetaPresentationsOut :=
  thetaPresentationsOut_of_imageCutOut hCut
    (biconeDimensionBoundOf_holds hSD biconeZCoefficients_holds hCD) hInj2 hLift2 hvE hImmE
    hDenseE hOverL hFJI

end AbcNumberFields.ThetaHeights
