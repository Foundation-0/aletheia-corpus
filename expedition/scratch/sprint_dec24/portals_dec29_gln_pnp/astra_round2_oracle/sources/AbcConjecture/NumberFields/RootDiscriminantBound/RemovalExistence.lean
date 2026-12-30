import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalAssembly
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CodeFrame
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.RandomMultiplier
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.IntegerBallCount
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DualClassCount
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.IdealPointsInBox
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NearClassCount
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MultiplierLine
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DualHouseLowerBound
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CommonDenominator
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.FiniteDigits
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.InfiniteDigits
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.KernelCovering
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NumberSystem
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.WeightedNorms
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NumberSystemExtension
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ValueLift
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.KernelGenerators
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DifferentRelation
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.TraceDualOfGoodBasis
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DifferentRelationJet
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.WeightedPolynomialSize
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetConductor
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MaximalGenerators
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.LocalGenerators
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.PowerOfRelations
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.SymbolLift
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetApproximation
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetLift
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CyclicDifferential
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExistsNormalForm
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.InverseCoordinates
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CurveParameter
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.SmallRepresentatives
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MonomialCoordinates
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetLeadingCoordinate
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExponentOrder
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.PolynomialFlag
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.FlagPolarisation
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExistsPresentation
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.RemovalData

namespace AbcNumberFields.DegreeFree

theorem removalStages : RemovalStages where
  code := codeFrame
  multiplier := randomMultiplierCut integerBallCount_holds dualClassCount idealBoxCount_holds nearClassCount (multiplierLineOf dualHouseLower_holds)
  denominator := commonDenominator_holds
  finite := finiteDigits_holds
  infinite := infiniteDigits_holds
  kernel := kernelCovering_holds
  system := numberSystemOf
  norms := normFacts_holds
  extend := systemExtend_holds
  value := valueLift_holds
  generators := kernelGeneratorsOf_holds
  different := differentRelationOfCut traceDualOfGoodBasis_holds differentRelationJet_holds polyLeArith_holds
  conductor := jetConductor_holds
  maximal := maximalGenerators_holds
  localGenerators := localGeneratorsOf
  power := powerOfRelationsOf
  symbol := symbolLiftOf_holds
  nearSection := nearSectionOf
  jet := jetLiftOf_holds
  cyclic := cyclicDifferential_holds
  normal := existsNormalForm_holds
  inverse := inverseCoordinates
  parameter := curveParameter_holds
  small := smallRepresentativesOf
  monomial := monomialCoordinates
  shift := shiftJetOf_holds
  order := orderFacts_holds
  flag := existsPolyFlagOf
  polarise := polarise_holds
  presentation := existsPresentationOf_holds
  data := removalDataOf_holds

theorem existsRemovalData : ExistsRemovalData := existsRemovalData_of removalStages

end AbcNumberFields.DegreeFree
