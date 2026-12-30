module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.OverIdeal
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Elements
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.FiniteMapLifting
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FourierExpansion.ThetaJacobianPolynomials
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.Integrality
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.PoissonSummation.GaussianFourierTransform
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.GeneratorsRegularity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SymplecticGroup.ImaginaryPartDeterminant
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.ImageDense
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.ImageContainsPrincipalOpen
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.RiemannExtension
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.IntegralOverIdeal
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.NonintegralInverseNotUnit
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.UpperBound
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.CongruenceTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.ModularTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.ModularRootsOfUnity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.PoissonSummation.LatticeGaussianTail
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.PoissonSummation.LatticePoissonTheta
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.ThetaConstantDimensionBound
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.ThetaConstantVanishing
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FourierExpansion.SemidefiniteExponentCount
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.NearbyNonvanishingPoints
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.ReducedFormQuadraticGap
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FourierExpansion.AlgebraicRelations
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ComplexPoints.RootContinuity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.ZeroComplementPreconnected
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.CuspDecay
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.DimensionBound
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.LeadingTermDominance
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.ThetaFunctionDominance
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.HolomorphicPolynomial
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.IdentityTheorem
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.LineMaximumPrinciple
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelSpace.MaximumAttained
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.VanishingTheorem
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SymplecticGroup.Generators
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.AnalyticProperties
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.Inversion
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.CharacteristicSymmetries
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.Translation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.Unimodular
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelBound.ThetaConeTranscendenceDegree
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.Congruence
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.ThetaConstantModular
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.ModularRootsOfUnity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.ThetaConstantDerivativesMoment
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.WeightedMomentRegularity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.WeightedMomentSummable
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.NoCommonZero
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.TwistContinuity
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaTransformation.TwistModular
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FrameJacobians.WeightSplitting

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open SiegelRelations

theorem siegelDominance_holds : SiegelDominance :=
  siegelDominanceOf_holds reducedQuadraticGap_holds latticeGaussianTail_holds

theorem siegelDominanceZ_holds : SiegelDominanceZ :=
  siegelDominanceZOf_holds siegelDominance_holds

theorem imageNear_holds : ImageNear :=
  imageNearOf_holds imagePrincipalOpen_holds
    (pointsNearNonzeroOf_holds (finiteLiftNearOf_holds rootsNearby_holds))

theorem boundedIntegral_holds : BoundedIntegral :=
  boundedIntegralOf_holds imageNear_holds invNotUnitOfNotIntegral_holds

theorem boundedIntegralIdeal_holds : BoundedIntegralIdeal :=
  boundedIntegralIdealOf_holds imageNear_holds integralOverIdealOfUnit_holds

theorem thetaMomentRegular_holds : ThetaMomentRegular :=
  thetaMomentRegularOf_holds thetaMomentSummable_holds

theorem thetaDerivMoment_holds : ThetaDerivMoment :=
  thetaDerivMomentOf_holds thetaMomentRegular_holds

theorem generatorsRegular_holds : GeneratorsRegular :=
  generatorsRegularOf_holds thetaMomentRegular_holds thetaDerivMoment_holds
    siegelHolomorphicPolynomial_holds

theorem integralFractionExtends_holds : IntegralFractionExtends :=
  integralFractionExtendsOf_holds siegelHolomorphicPolynomial_holds siegelIdentity_holds
    siegelComplementPreconnected_holds

theorem thetaCharInversion_holds : ThetaCharInversion :=
  thetaCharInversionOf_holds gaussianFourierMatrix_holds latticePoissonTheta_holds

theorem thetaConstantModular_holds (hA : SymplecticActionSiegel) : ThetaConstantModular :=
  thetaConstantModularOf_holds thetaCharInversion_holds thetaCharTranslation_holds
    thetaCharUnimodular_holds thetaCharSymmetries_holds symplecticGenerators_holds hA

theorem thetaConstantModularRoots_holds (hA : SymplecticActionSiegel) :
    ThetaConstantModularRoots :=
  thetaConstantModularRootsOf_holds thetaCharInversion_holds thetaCharTranslation_holds
    thetaCharUnimodular_holds thetaCharSymmetries_holds symplecticGenerators_holds hA

theorem jacobianModular_holds (hA : SymplecticActionSiegel) : JacobianModular :=
  jacobianModularOf_holds (thetaConstantModular_holds hA) thetaMomentRegular_holds
    thetaDerivMoment_holds hA thetaNoCommonZero_holds

theorem jacobianModularRoots_holds (hA : SymplecticActionSiegel) : JacobianModularRoots :=
  jacobianModularRootsOf_holds (thetaConstantModularRoots_holds hA) thetaMomentRegular_holds
    thetaDerivMoment_holds hA thetaNoCommonZero_holds

theorem weightSplitting_holds : WeightSplitting :=
  weightSplittingOf_holds (jacobianCongruenceOf_holds
    (thetaCongruenceOf_holds thetaCharInversion_holds thetaCharTranslation_holds
      thetaCharSymmetries_holds)
    thetaMomentRegular_holds thetaDerivMoment_holds thetaNoCommonZero_holds)

theorem jacobianBound_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction) :
    JacobianBound :=
  jacobianBoundOf_holds (jacobianModular_holds hA) hA hR siegelDominance_holds
    thetaDerivMoment_holds

theorem siegelVanishing_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction) :
    SiegelVanishing :=
  siegelVanishingOfSplit_holds (twistModularOf_holds (jacobianModularRoots_holds hA))
    (twistContinuousOf_holds generatorsRegular_holds siegelHolomorphicPolynomial_holds) hA
    imagDetTransform_holds hR siegelMaxAttained_holds siegelLineMaximum_holds
    (siegelCuspDecayStepOf_holds thetaMomentSummable_holds thetaDerivMoment_holds
      siegelDominance_holds)

theorem siegelDimensionBound_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction) :
    SiegelDimensionBound :=
  siegelDimensionBoundOfVanishing_holds fourierExpansion_holds posSemidefExponentCount
    (siegelVanishing_holds hA hR)

theorem thetaConeTrdegBound_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction) :
    ThetaConeTrdegBound :=
  thetaConeTrdegBoundOfNull_holds (nullDimensionBoundOf_holds fourierExpansion_holds
    posSemidefExponentCount (nullSiegelVanishingOfFull_holds (siegelVanishing_holds hA hR)))

theorem frameJacobianIntegral_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction)
    (hI : ThetaJacobianImage) : SiegelRelations.FrameJacobianIntegral :=
  frameJacobianIntegralOf_holds (jacobianBound_holds hA hR) hI boundedIntegral_holds
    weightSplitting_holds (relationsAlgebraicOf_holds fourierExpansion_holds) siegelIdentity_holds
    generatorsRegular_holds siegelHolomorphicPolynomial_holds

theorem thetaAnalyticFrames_holds (hA : SymplecticActionSiegel) (hR : SiegelReduction)
    (hI : ThetaJacobianImage) : ThetaAnalyticFrames :=
  thetaAnalyticFramesOf_holds (frameJacobianIntegral_holds hA hR hI) weightSplitting_holds
    siegelIdentity_holds generatorsRegular_holds siegelHolomorphicPolynomial_holds
    integralFractionExtends_holds

end AbcNumberFields.ThetaHeights
