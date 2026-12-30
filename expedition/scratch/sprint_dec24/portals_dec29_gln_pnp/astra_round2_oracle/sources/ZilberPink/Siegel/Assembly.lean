import ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

structure Leaves1 : Prop where
  oL1 : SiegelZilberPink.L1
  oL2 : SiegelZilberPink.L1 → SiegelZilberPink.L2
  oL3 : SiegelZilberPink.L3
  oL4 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L4
  oL5 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5
  oL6 : SiegelZilberPink.L6
  oL7 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.L6 → SiegelZilberPink.L7
  lemmaEightFirstLeaf : SiegelZilberPink.L8a
  oL8 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8a → SiegelZilberPink.L8
  oL9 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.L9
  lemmaTenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L5 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists
  lemmaElevenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L5 → SiegelZilberPink.L7 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible
  lemmaTwelveOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.LieTransportOfStructure
  lemmaThirteenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.FiltrationPreservingCriterion
  lemmaFourteenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L3 → SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.L9 → SiegelZilberPink.NilpotentTranslationStable
  lemmaFifteenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L5 → SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.CMPointsDense
  lemmaSixteenOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L7 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.CMPointsCountable
  oS1 : SiegelZilberPink.S1
  oS2 : SiegelZilberPink.S1 → SiegelZilberPink.S2
  oS3 : SiegelZilberPink.S3
  oS4 : SiegelZilberPink.S1 → SiegelZilberPink.S4
  oS5 : SiegelZilberPink.S1 → SiegelZilberPink.S2 → SiegelZilberPink.S3 → SiegelZilberPink.S5
  oLemS : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.S1 → SiegelZilberPink.S3 → SiegelZilberPink.S4 → SiegelZilberPink.S5 → SiegelZilberPink.ReducedIntegralTensorBound
  oS6 : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.S3 → SiegelZilberPink.S4 → SiegelZilberPink.S5 → SiegelZilberPink.S6
  oS7 : SiegelZilberPink.S7
  finiteBoundedDenominator_of_parts : SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.ReducedIntegralTensorBound → SiegelZilberPink.FiniteBoundedDenominatorAlgebras
  oS8 : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.S8
  finiteTranslatesMeetReduced_of_parts : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L5 → SiegelZilberPink.L9 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.S4 → SiegelZilberPink.S5 → SiegelZilberPink.S8 → SiegelZilberPink.FiniteBoundedDenominatorAlgebras → SiegelZilberPink.FiniteTranslatesMeetReduced
  translatesLocallyFinite_of_parts : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.S7 → SiegelZilberPink.FiniteTranslatesMeetReduced → SiegelZilberPink.TranslatesLocallyFinite
  singleTranslateOpenDense_of_parts : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.S7 → SiegelZilberPink.TranslatesLocallyFinite → SiegelZilberPink.SingleTranslateOpenDense
  holomorphyLeaf : SiegelZilberPink.HolomorphicCauchyEstimates
  fillingLeaf : SiegelZilberPink.HolomorphicCauchyEstimates → SiegelZilberPink.ImmersedSubsetFillsVariety
  oA1 : SiegelZilberPink.S4 → SiegelZilberPink.A1
  levelLeaf : SiegelZilberPink.ThetaBaseExists → SiegelZilberPink.SiegelReductionExists → SiegelZilberPink.A1 → SiegelZilberPink.GoodLevelExists
  oA2 : SiegelZilberPink.L2 → SiegelZilberPink.A2
  oA3 : SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.A3
  oA4 : SiegelZilberPink.A4
  oA5 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.NilpotentTranslationStable → SiegelZilberPink.S7 → SiegelZilberPink.FiniteTranslatesMeetReduced → SiegelZilberPink.A2 → SiegelZilberPink.A5
  firstAuxiliaryFactLeaf : SiegelZilberPink.A6a
  oA6 : SiegelZilberPink.A6a → SiegelZilberPink.A6
  oA8 : SiegelZilberPink.A2 → SiegelZilberPink.A8
  siegelEstimateLeaf : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.A2 → SiegelZilberPink.A3 → SiegelZilberPink.A4 → SiegelZilberPink.A5 → SiegelZilberPink.A6 → SiegelZilberPink.A8 → SiegelZilberPink.SiegelUniquenessEstimate
  oA7 : SiegelZilberPink.A3 → SiegelZilberPink.A4 → SiegelZilberPink.A8 → SiegelZilberPink.SiegelUniquenessEstimate → SiegelZilberPink.A7
  localLeaf : SiegelZilberPink.L2 → SiegelZilberPink.S7 → SiegelZilberPink.A2 → SiegelZilberPink.PropernessOffBoundary
  coneClosureLeaf : SiegelZilberPink.ImmersedSubsetFillsVariety → SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.TranslatesLocallyFinite → SiegelZilberPink.A2 → SiegelZilberPink.A3 → SiegelZilberPink.A7 → SiegelZilberPink.A8 → SiegelZilberPink.PropernessOffBoundary → SiegelZilberPink.ConeFillsClosure
  oA9 : SiegelZilberPink.HolomorphicCauchyEstimates → SiegelZilberPink.A9
  homExtensionLeaf : SiegelZilberPink.F.HomExtensionNonvanishing
  oK1 : SiegelZilberPink.F.HomExtensionNonvanishing → SiegelZilberPink.F.K1
  oP1 : SiegelZilberPink.F.P1
  complexAutLeaf : SiegelZilberPink.F.ComplexAutomorphismExtension₂
  complexAutIndepLeaf : SiegelZilberPink.F.ComplexAutomorphismExtension₂ → SiegelZilberPink.F.ComplexAutOfAlgIndependent
  genericPointLeaf : SiegelZilberPink.F.ComplexAutomorphismExtension₂ → SiegelZilberPink.F.GenericPointExists
  rationalSpecialisationLeaf : SiegelZilberPink.F.HomExtensionNonvanishing → SiegelZilberPink.F.RationalSpecialisation
  oN1 : SiegelZilberPink.F.N1
  oN2 : SiegelZilberPink.F.N1 → SiegelZilberPink.F.N2
  oTR : SiegelZilberPink.F.ZeroSetTransport
  finiteOrbitQuotientLeaf : SiegelZilberPink.F.N1 → SiegelZilberPink.F.FiniteOrbitQuotient
  oK2 : SiegelZilberPink.F.K2
  oKR : SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank
  oK3 : SiegelZilberPink.F.K3
  oP2 : SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.P1 → SiegelZilberPink.F.GenericPointExists → SiegelZilberPink.F.P2
  oP3 : SiegelZilberPink.F.N1 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3
  oP4 : SiegelZilberPink.F.RationalSpecialisation → SiegelZilberPink.F.K2 → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P1 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P4
  oP5 : SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P5
  oP6 : SiegelZilberPink.F.N1 → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P6
  formalFinitenessLeaf : SiegelZilberPink.F.ComplexAutomorphismExtension₂ → SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.F.N1 → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P4 → SiegelZilberPink.F.P5 → SiegelZilberPink.F.P6 → SiegelZilberPink.F.FormalFinitenessTheorem
  thetaCharacteristicShiftOf : SiegelZilberPink.L2 → SiegelZilberPink.ThetaCharacteristicShift
  modularFactOfParts : SiegelZilberPink.A2 → SiegelZilberPink.MOD
  algebraicityLeaf : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.A2 → SiegelZilberPink.A3 → SiegelZilberPink.A4 → SiegelZilberPink.A7 → SiegelZilberPink.A8 → SiegelZilberPink.A9 → SiegelZilberPink.ConeFillsClosure → SiegelZilberPink.MOD → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.WeaklySpecialAlgebraicity
  oC0 : SiegelZilberPink.L2 → SiegelZilberPink.GaloisMarkingSymplecticCompat → SiegelZilberPink.GaloisMarkingInverse → SiegelZilberPink.C0
  oC1 : SiegelZilberPink.ThetaCharacteristicShift → SiegelZilberPink.GaloisMarkingTransfer → SiegelZilberPink.C0 → SiegelZilberPink.C1
  secondAuxiliaryFactLeaf : SiegelZilberPink.C2a
  oC2 : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L3 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.S8 → SiegelZilberPink.C2a → SiegelZilberPink.C2
  auxiliaryHypothesis₅ : SiegelZilberPink.C3a
  oC3 : SiegelZilberPink.L3 → SiegelZilberPink.C3a → SiegelZilberPink.C3
  oC4 : SiegelZilberPink.L2 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.TranslatesLocallyFinite → SiegelZilberPink.A2 → SiegelZilberPink.GaloisMarkingComposition → SiegelZilberPink.ThetaCharacteristicShift → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.C1 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.C4
  oC5 : SiegelZilberPink.L2 → SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.L5 → SiegelZilberPink.TightHullExists → SiegelZilberPink.C0 → SiegelZilberPink.C2 → SiegelZilberPink.C3a → SiegelZilberPink.C3 → SiegelZilberPink.C5
  oC6 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists → SiegelZilberPink.SingleTranslateOpenDense → SiegelZilberPink.A2 → SiegelZilberPink.GaloisMarkingComposition → SiegelZilberPink.MOD → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.C1 → SiegelZilberPink.C4 → SiegelZilberPink.C5 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.C6
  oC7 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.TranslatesLocallyFinite → SiegelZilberPink.A2 → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.C0 → SiegelZilberPink.C1 → SiegelZilberPink.C3 → SiegelZilberPink.C4 → SiegelZilberPink.C6 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.C7
  oC8 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.TranslatesLocallyFinite → SiegelZilberPink.C0 → SiegelZilberPink.C2 → SiegelZilberPink.C3 → SiegelZilberPink.C6 → SiegelZilberPink.C8
  oC9 : SiegelZilberPink.L3 → SiegelZilberPink.L4 → SiegelZilberPink.GaloisMarkingInverse → SiegelZilberPink.C0 → SiegelZilberPink.C3a → SiegelZilberPink.C9
  weaklySpecialImplication : SiegelZilberPink.GoodLevelExists → SiegelZilberPink.FixedPartForBranch → SiegelZilberPink.L4 → SiegelZilberPink.L9 → SiegelZilberPink.TightHullExists → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.CMPointsDense → SiegelZilberPink.CMPointsCountable → SiegelZilberPink.C0 → SiegelZilberPink.C3 → SiegelZilberPink.C7 → SiegelZilberPink.C8 → SiegelZilberPink.C9 → SiegelZilberPink.WeaklySpecialConjugate
  oT0 : SiegelZilberPink.CMPointsCountable → SiegelZilberPink.ThetaCharacteristicShift → SiegelZilberPink.C9 → SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.T0
  fourthAuxiliaryFactOfParts : SiegelZilberPink.L2 → SiegelZilberPink.L4 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.A2 → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.T0s
  oTS : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.CMPointsDense → SiegelZilberPink.FiniteBoundedDenominatorAlgebras → SiegelZilberPink.A2 → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.K3 → SiegelZilberPink.WeaklySpecialConjugate → SiegelZilberPink.T0 → SiegelZilberPink.T0s → SiegelZilberPink.CMPointsDenseAlgebraic
  jacobianCriterionLeaf : SiegelZilberPink.JacobianCriterionAlgebraic
  holomorphicDiscRankLeaf : SiegelZilberPink.HolomorphicDiscRank
  fifthAuxiliaryFactOfParts : SiegelZilberPink.JacobianCriterionAlgebraic → SiegelZilberPink.HolomorphicDiscRank → SiegelZilberPink.T1a
  seventhAuxiliaryFactOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L3 → SiegelZilberPink.L5 → SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.T1c
  oT1 : SiegelZilberPink.L6 → SiegelZilberPink.L7 → SiegelZilberPink.L8 → SiegelZilberPink.T1a → SiegelZilberPink.HolomorphicDiscRank → SiegelZilberPink.T1c → SiegelZilberPink.T1
  oT2 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.A2 → SiegelZilberPink.MOD → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.N1 → SiegelZilberPink.T0s → SiegelZilberPink.T1 → SiegelZilberPink.T2
  oT3 : SiegelZilberPink.L2 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.A2 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.T0s → SiegelZilberPink.T3
  oT4 : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.FiltrationPreservingCriterion → SiegelZilberPink.ReducedIntegralTensorBound → SiegelZilberPink.A2 → SiegelZilberPink.T0s → SiegelZilberPink.T2 → SiegelZilberPink.T3 → SiegelZilberPink.T4
  thetaUpperBoundLeaf : SiegelZilberPink.ThetaUpperBound
  firstAssemblyStepOfParts : SiegelZilberPink.L2 → SiegelZilberPink.S7 → SiegelZilberPink.A2 → SiegelZilberPink.ThetaUpperBound → SiegelZilberPink.FormPowerStabiliserInvariant
  secondAssemblyStepOfParts : SiegelZilberPink.L1 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.A2 → SiegelZilberPink.ConeFillsClosure → SiegelZilberPink.FormZeroSetThetaClosed
  normLeaf : SiegelZilberPink.L2 → SiegelZilberPink.ModularFormNorm
  thirdAssemblyStepOfParts : SiegelZilberPink.L2 → SiegelZilberPink.A2 → SiegelZilberPink.F.K3 → SiegelZilberPink.FormPowerStabiliserInvariant → SiegelZilberPink.FormZeroSetThetaClosed → SiegelZilberPink.ModularFormNorm → SiegelZilberPink.ClosedSetFormsComparison
  fourthAssemblyStepOfParts : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.A2 → SiegelZilberPink.MOD → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.N1 → SiegelZilberPink.F.N2 → SiegelZilberPink.F.FiniteOrbitQuotient → SiegelZilberPink.T0s → SiegelZilberPink.ClosedSetFormsComparison → SiegelZilberPink.ModularFormModelSound

structure Facts0 : Prop where
  fL1 : SiegelZilberPink.L1
  fL2 : SiegelZilberPink.L2
  fL3 : SiegelZilberPink.L3
  fL4 : SiegelZilberPink.L4
  fL5 : SiegelZilberPink.L5
  fL6 : SiegelZilberPink.L6
  fL7 : SiegelZilberPink.L7
  lemmaEightFirstHolds : SiegelZilberPink.L8a
  fL8 : SiegelZilberPink.L8
  fL9 : SiegelZilberPink.L9
  lemmaTenHolds : SiegelZilberPink.TightHullExists
  specialDomainsAdmissible₂ : SiegelZilberPink.SpecialDomainsAdmissible
  lieTransportOfStructure₂ : SiegelZilberPink.LieTransportOfStructure
  filtrationPreservingCriterion₂ : SiegelZilberPink.FiltrationPreservingCriterion
  lemmaFourteenHolds : SiegelZilberPink.NilpotentTranslationStable
  lemmaFifteenHolds : SiegelZilberPink.CMPointsDense
  lemmaSixteenHolds : SiegelZilberPink.CMPointsCountable
  fS1 : SiegelZilberPink.S1
  fS2 : SiegelZilberPink.S2
  fS3 : SiegelZilberPink.S3
  fS4 : SiegelZilberPink.S4
  fS5 : SiegelZilberPink.S5
  fLemS : SiegelZilberPink.ReducedIntegralTensorBound
  fS6 : SiegelZilberPink.S6
  fS7 : SiegelZilberPink.S7
  finiteBoundedDenominatorAlgebras₂ : SiegelZilberPink.FiniteBoundedDenominatorAlgebras
  fS8 : SiegelZilberPink.S8
  finiteTranslatesMeetReduced₂ : SiegelZilberPink.FiniteTranslatesMeetReduced
  translatesLocallyFinite₂ : SiegelZilberPink.TranslatesLocallyFinite
  singleTranslateOpenDense₂ : SiegelZilberPink.SingleTranslateOpenDense
  holomorphyFact : SiegelZilberPink.HolomorphicCauchyEstimates
  fillingFact : SiegelZilberPink.ImmersedSubsetFillsVariety
  fA1 : SiegelZilberPink.A1
  goodLevelExists₃ : SiegelZilberPink.GoodLevelExists
  fA2 : SiegelZilberPink.A2
  fA3 : SiegelZilberPink.A3
  fA4 : SiegelZilberPink.A4
  fA5 : SiegelZilberPink.A5
  firstAuxiliaryFactHolds : SiegelZilberPink.A6a
  fA6 : SiegelZilberPink.A6
  fA8 : SiegelZilberPink.A8
  siegelEstimateFact : SiegelZilberPink.SiegelUniquenessEstimate
  fA7 : SiegelZilberPink.A7
  localFact : SiegelZilberPink.PropernessOffBoundary
  coneClosureFact : SiegelZilberPink.ConeFillsClosure
  fA9 : SiegelZilberPink.A9
  specializationFact : SiegelZilberPink.F.HomExtensionNonvanishing
  fK1 : SiegelZilberPink.F.K1
  fP1 : SiegelZilberPink.F.P1
  automorphismFact : SiegelZilberPink.F.ComplexAutomorphismExtension₂
  complexAutOfAlgIndependent₂ : SiegelZilberPink.F.ComplexAutOfAlgIndependent
  genericPointFact : SiegelZilberPink.F.GenericPointExists
  rationalSpecialisationFact : SiegelZilberPink.F.RationalSpecialisation
  fN1 : SiegelZilberPink.F.N1
  fN2 : SiegelZilberPink.F.N2
  fTR : SiegelZilberPink.F.ZeroSetTransport
  finiteOrbitQuotientFact : SiegelZilberPink.F.FiniteOrbitQuotient
  fK2 : SiegelZilberPink.F.K2
  fKR : SiegelZilberPink.F.KrullDimensionRank
  fK3 : SiegelZilberPink.F.K3
  fP2 : SiegelZilberPink.F.P2
  fP3 : SiegelZilberPink.F.P3
  fP4 : SiegelZilberPink.F.P4
  fP5 : SiegelZilberPink.F.P5
  fP6 : SiegelZilberPink.F.P6
  formalFinitenessFact : SiegelZilberPink.F.FormalFinitenessTheorem
  thetaBasicFactHolds : SiegelZilberPink.ThetaCharacteristicShift
  firstAuxiliaryFact : SiegelZilberPink.MOD
  algebraicityFact : SiegelZilberPink.WeaklySpecialAlgebraicity
  fC0 : SiegelZilberPink.C0
  fC1 : SiegelZilberPink.C1
  secondAuxiliaryFactHolds : SiegelZilberPink.C2a
  fC2 : SiegelZilberPink.C2
  thirdAuxiliaryFactHolds : SiegelZilberPink.C3a
  fC3 : SiegelZilberPink.C3
  fC4 : SiegelZilberPink.C4
  fC5 : SiegelZilberPink.C5
  fC6 : SiegelZilberPink.C6
  fC7 : SiegelZilberPink.C7
  fC8 : SiegelZilberPink.C8
  fC9 : SiegelZilberPink.C9
  fT0 : SiegelZilberPink.T0
  secondAuxiliaryFact : SiegelZilberPink.T0s
  jacobianCriterionHolds : SiegelZilberPink.JacobianCriterionAlgebraic
  sixthAuxiliaryFactHolds : SiegelZilberPink.HolomorphicDiscRank
  fifthAuxiliaryFactHolds : SiegelZilberPink.T1a
  seventhAuxiliaryFactHolds : SiegelZilberPink.T1c
  fT1 : SiegelZilberPink.T1
  fT2 : SiegelZilberPink.T2
  fT3 : SiegelZilberPink.T3
  fT4 : SiegelZilberPink.T4
  thetaSecondFactHolds : SiegelZilberPink.ThetaUpperBound
  firstAssemblyStepHolds : SiegelZilberPink.FormPowerStabiliserInvariant
  secondAssemblyStepHolds : SiegelZilberPink.FormZeroSetThetaClosed
  normFact : SiegelZilberPink.ModularFormNorm
  closedSetFormsComparison₂ : SiegelZilberPink.ClosedSetFormsComparison
  fourthAssemblyStepHolds : SiegelZilberPink.ModularFormModelSound

theorem facts0 (o : Leaves1) (thetaBaseExists₂ : ThetaBaseExists) (siegelReductionExists₂ : SiegelReductionExists) (hGaloisMarkingSymplecticCompat : GaloisMarkingSymplecticCompat) (galoisMarkingInverseHyp : GaloisMarkingInverse) (galoisMarkingCompositionHyp : GaloisMarkingComposition) (hGaloisMarkingTransfer : GaloisMarkingTransfer) :
    Facts0 :=
  have hL1 : SiegelZilberPink.L1 := o.oL1
  have hL2 : SiegelZilberPink.L2 := o.oL2 hL1
  have hL3 : SiegelZilberPink.L3 := o.oL3
  have hL4 : SiegelZilberPink.L4 := o.oL4 hL1 hL3
  have hL5 : SiegelZilberPink.L5 := o.oL5 hL1 hL3
  have hL6 : SiegelZilberPink.L6 := o.oL6
  have hL7 : SiegelZilberPink.L7 := o.oL7 hL1 hL3 hL5 hL6
  have hL8a : SiegelZilberPink.L8a := o.lemmaEightFirstLeaf
  have hL8 : SiegelZilberPink.L8 := o.oL8 hL1 hL3 hL5 hL6 hL7 hL8a
  have hL9 : SiegelZilberPink.L9 := o.oL9 hL1 hL3 hL5 hL6 hL7 hL8
  have tightHullExists₂ : SiegelZilberPink.TightHullExists := o.lemmaTenOfParts hL1 hL3 hL4 hL5 hL9
  have specialDomainsAdmissible₃ : SiegelZilberPink.SpecialDomainsAdmissible := o.lemmaElevenOfParts hL1 hL3 hL4 hL5 hL7 hL9
  have lieTransportOfStructure₃ : SiegelZilberPink.LieTransportOfStructure := o.lemmaTwelveOfParts hL1 hL2 hL3 hL4
  have hL13 : SiegelZilberPink.FiltrationPreservingCriterion := o.lemmaThirteenOfParts hL1 hL3 hL5 specialDomainsAdmissible₃
  have hL14 : SiegelZilberPink.NilpotentTranslationStable := o.lemmaFourteenOfParts hL1 hL2 hL3 hL6 hL7 hL8 hL9
  have hL15 : SiegelZilberPink.CMPointsDense := o.lemmaFifteenOfParts hL1 hL3 hL4 hL5 hL6 hL7 hL8 hL9 specialDomainsAdmissible₃
  have hL16 : SiegelZilberPink.CMPointsCountable := o.lemmaSixteenOfParts hL1 hL3 hL4 hL7 hL9 specialDomainsAdmissible₃
  have hS1 : SiegelZilberPink.S1 := o.oS1
  have hS2 : SiegelZilberPink.S2 := o.oS2 hS1
  have hS3 : SiegelZilberPink.S3 := o.oS3
  have hS4 : SiegelZilberPink.S4 := o.oS4 hS1
  have hS5 : SiegelZilberPink.S5 := o.oS5 hS1 hS2 hS3
  have hLemS : SiegelZilberPink.ReducedIntegralTensorBound := o.oLemS hL1 hL3 hL5 hS1 hS3 hS4 hS5
  have hS6 : SiegelZilberPink.S6 := o.oS6 hL1 hL2 hS3 hS4 hS5
  have hS7 : SiegelZilberPink.S7 := o.oS7
  have hFINd : SiegelZilberPink.FiniteBoundedDenominatorAlgebras := o.finiteBoundedDenominator_of_parts hL3 hL5 hLemS
  have hS8 : SiegelZilberPink.S8 := o.oS8 hL1 hL3
  have hFINw : SiegelZilberPink.FiniteTranslatesMeetReduced := o.finiteTranslatesMeetReduced_of_parts hL1 hL2 hL3 hL4 hL5 hL9 lieTransportOfStructure₃ hS4 hS5 hS8 hFINd
  have hFINk : SiegelZilberPink.TranslatesLocallyFinite := o.translatesLocallyFinite_of_parts hL2 hL9 lieTransportOfStructure₃ hS7 hFINw
  have hFINo : SiegelZilberPink.SingleTranslateOpenDense := o.singleTranslateOpenDense_of_parts hL2 hL9 lieTransportOfStructure₃ hS7 hFINk
  have hHOL : SiegelZilberPink.HolomorphicCauchyEstimates := o.holomorphyLeaf
  have hFILL : SiegelZilberPink.ImmersedSubsetFillsVariety := o.fillingLeaf hHOL
  have hA1 : SiegelZilberPink.A1 := o.oA1 hS4
  have hLVL : SiegelZilberPink.GoodLevelExists := o.levelLeaf thetaBaseExists₂ siegelReductionExists₂ hA1
  have hA2 : SiegelZilberPink.A2 := o.oA2 hL2
  have hA3 : SiegelZilberPink.A3 := o.oA3 hL6 hL7 hL8
  have hA4 : SiegelZilberPink.A4 := o.oA4
  have hA5 : SiegelZilberPink.A5 := o.oA5 hL2 hL9 lieTransportOfStructure₃ hL14 hS7 hFINw hA2
  have hA6a : SiegelZilberPink.A6a := o.firstAuxiliaryFactLeaf
  have hA6 : SiegelZilberPink.A6 := o.oA6 hA6a
  have hA8 : SiegelZilberPink.A8 := o.oA8 hA2
  have hDIM : SiegelZilberPink.SiegelUniquenessEstimate := o.siegelEstimateLeaf hL2 hL9 hA2 hA3 hA4 hA5 hA6 hA8
  have hA7 : SiegelZilberPink.A7 := o.oA7 hA3 hA4 hA8 hDIM
  have hLOC : SiegelZilberPink.PropernessOffBoundary := o.localLeaf hL2 hS7 hA2
  have hCONE : SiegelZilberPink.ConeFillsClosure := o.coneClosureLeaf hFILL hL2 hL9 hFINk hA2 hA3 hA7 hA8 hLOC
  have hA9 : SiegelZilberPink.A9 := o.oA9 hHOL
  have hyp286 : SiegelZilberPink.F.HomExtensionNonvanishing := o.homExtensionLeaf
  have hK1 : SiegelZilberPink.F.K1 := o.oK1 hyp286
  have hP1 : SiegelZilberPink.F.P1 := o.oP1
  have hAUT : SiegelZilberPink.F.ComplexAutomorphismExtension₂ := o.complexAutLeaf
  have hComplexAutOfAlgIndependent : SiegelZilberPink.F.ComplexAutOfAlgIndependent := o.complexAutIndepLeaf hAUT
  have hGenericPointExists : SiegelZilberPink.F.GenericPointExists := o.genericPointLeaf hAUT
  have hRationalSpecialisation : SiegelZilberPink.F.RationalSpecialisation := o.rationalSpecialisationLeaf hyp286
  have hN1 : SiegelZilberPink.F.N1 := o.oN1
  have hN2 : SiegelZilberPink.F.N2 := o.oN2 hN1
  have hTR : SiegelZilberPink.F.ZeroSetTransport := o.oTR
  have hFiniteOrbitQuotient : SiegelZilberPink.F.FiniteOrbitQuotient := o.finiteOrbitQuotientLeaf hN1
  have hK2 : SiegelZilberPink.F.K2 := o.oK2
  have hKR : SiegelZilberPink.F.KrullDimensionRank := o.oKR hK1 hK2
  have hK3 : SiegelZilberPink.F.K3 := o.oK3
  have hP2 : SiegelZilberPink.F.P2 := o.oP2 hK1 hK2 hKR hP1 hGenericPointExists
  have hP3 : SiegelZilberPink.F.P3 := o.oP3 hN1 hTR hKR hK3 hP2
  have hP4 : SiegelZilberPink.F.P4 := o.oP4 hRationalSpecialisation hK2 hK3 hP1 hP2 hP3
  have hP5 : SiegelZilberPink.F.P5 := o.oP5 hComplexAutOfAlgIndependent hP3
  have hP6 : SiegelZilberPink.F.P6 := o.oP6 hN1 hK1 hK2 hKR hP2 hP3
  have hFormalFinitenessTheorem : SiegelZilberPink.F.FormalFinitenessTheorem := o.formalFinitenessLeaf hAUT hComplexAutOfAlgIndependent hN1 hK1 hK2 hKR hK3 hP2 hP3 hP4 hP5 hP6
  have hTH0 : SiegelZilberPink.ThetaCharacteristicShift := o.thetaCharacteristicShiftOf hL2
  have hMOD : SiegelZilberPink.MOD := o.modularFactOfParts hA2
  have hWeaklySpecialAlgebraicity : SiegelZilberPink.WeaklySpecialAlgebraicity := o.algebraicityLeaf hL2 hL9 hA2 hA3 hA4 hA7 hA8 hA9 hCONE hMOD hK1 hK2 hKR
  have hC0 : SiegelZilberPink.C0 := o.oC0 hL2 hGaloisMarkingSymplecticCompat galoisMarkingInverseHyp
  have hC1 : SiegelZilberPink.C1 := o.oC1 hTH0 hGaloisMarkingTransfer hC0
  have firstComplexityImplication : SiegelZilberPink.C2a := o.secondAuxiliaryFactLeaf
  have hC2 : SiegelZilberPink.C2 := o.oC2 hL1 hL2 hL3 hL9 tightHullExists₂ lieTransportOfStructure₃ hS8 firstComplexityImplication
  have hC3a : SiegelZilberPink.C3a := o.auxiliaryHypothesis₅
  have hC3 : SiegelZilberPink.C3 := o.oC3 hL3 hC3a
  have hC4 : SiegelZilberPink.C4 := o.oC4 hL2 lieTransportOfStructure₃ hFINk hA2 galoisMarkingCompositionHyp hTH0 hWeaklySpecialAlgebraicity hC1 hTR
  have hC5 : SiegelZilberPink.C5 := o.oC5 hL2 hL3 hL4 hL5 tightHullExists₂ hC0 hC2 hC3a hC3
  have hC6 : SiegelZilberPink.C6 := o.oC6 hL2 hL9 tightHullExists₂ hFINo hA2 galoisMarkingCompositionHyp hMOD hWeaklySpecialAlgebraicity hC1 hC4 hC5 hTR
  have hC7 : SiegelZilberPink.C7 := o.oC7 hL2 hL9 tightHullExists₂ lieTransportOfStructure₃ hFINk hA2 hWeaklySpecialAlgebraicity hC0 hC1 hC3 hC4 hC6 hTR
  have hC8 : SiegelZilberPink.C8 := o.oC8 hL2 hL9 tightHullExists₂ lieTransportOfStructure₃ hFINk hC0 hC2 hC3 hC6
  have hC9 : SiegelZilberPink.C9 := o.oC9 hL3 hL4 galoisMarkingInverseHyp hC0 hC3a
  have hT0 : SiegelZilberPink.T0 := o.oT0 hL16 hTH0 hC9 hComplexAutOfAlgIndependent
  have hT0s : SiegelZilberPink.T0s := o.fourthAuxiliaryFactOfParts hL2 hL4 hL9 specialDomainsAdmissible₃ lieTransportOfStructure₃ hA2 hWeaklySpecialAlgebraicity
  have hJAC : SiegelZilberPink.JacobianCriterionAlgebraic := o.jacobianCriterionLeaf
  have hT1b : SiegelZilberPink.HolomorphicDiscRank := o.holomorphicDiscRankLeaf
  have hT1a : SiegelZilberPink.T1a := o.fifthAuxiliaryFactOfParts hJAC hT1b
  have hT1c : SiegelZilberPink.T1c := o.seventhAuxiliaryFactOfParts hL1 hL3 hL5 hL6 hL7 specialDomainsAdmissible₃
  have hT1 : SiegelZilberPink.T1 := o.oT1 hL6 hL7 hL8 hT1a hT1b hT1c
  have hT2 : SiegelZilberPink.T2 := o.oT2 hL2 hL9 specialDomainsAdmissible₃ hA2 hMOD hWeaklySpecialAlgebraicity hK1 hK2 hKR hN1 hT0s hT1
  have hT3 : SiegelZilberPink.T3 := o.oT3 hL2 lieTransportOfStructure₃ hA2 hTR hT0s
  have hT4 : SiegelZilberPink.T4 := o.oT4 hL2 hL9 specialDomainsAdmissible₃ lieTransportOfStructure₃ hL13 hLemS hA2 hT0s hT2 hT3
  have hTH1 : SiegelZilberPink.ThetaUpperBound := o.thetaUpperBoundLeaf
  have hST1 : SiegelZilberPink.FormPowerStabiliserInvariant := o.firstAssemblyStepOfParts hL2 hS7 hA2 hTH1
  have hST2 : SiegelZilberPink.FormZeroSetThetaClosed := o.secondAssemblyStepOfParts hL1 specialDomainsAdmissible₃ hA2 hCONE
  have hyp225 : SiegelZilberPink.ModularFormNorm := o.normLeaf hL2
  have hST3 : SiegelZilberPink.ClosedSetFormsComparison := o.thirdAssemblyStepOfParts hL2 hA2 hK3 hST1 hST2 hyp225
  have hST4 : SiegelZilberPink.ModularFormModelSound := o.fourthAssemblyStepOfParts hL1 hL2 specialDomainsAdmissible₃ hA2 hMOD hWeaklySpecialAlgebraicity hKR hN1 hN2 hFiniteOrbitQuotient hT0s hST3
  ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8a, hL8, hL9, tightHullExists₂, specialDomainsAdmissible₃,
   lieTransportOfStructure₃, hL13, hL14, hL15, hL16, hS1, hS2, hS3, hS4, hS5, hLemS, hS6,
   hS7, hFINd, hS8, hFINw, hFINk, hFINo, hHOL, hFILL, hA1, hLVL, hA2, hA3,
   hA4, hA5, hA6a, hA6, hA8, hDIM, hA7, hLOC, hCONE, hA9, hyp286, hK1,
   hP1, hAUT, hComplexAutOfAlgIndependent, hGenericPointExists, hRationalSpecialisation, hN1, hN2, hTR, hFiniteOrbitQuotient, hK2, hKR, hK3,
   hP2, hP3, hP4, hP5, hP6, hFormalFinitenessTheorem, hTH0, hMOD, hWeaklySpecialAlgebraicity, hC0, hC1, firstComplexityImplication,
   hC2, hC3a, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hT0, hT0s, hJAC,
   hT1b, hT1a, hT1c, hT1, hT2, hT3, hT4, hTH1, hST1, hST2, hyp225, hST3,
   hST4⟩

theorem Facts0.alg (f : Facts0) : WeaklySpecialAlgebraic := alg_of_goodLevel_of_weaklySpecialAlgebraicity f.goodLevelExists₃ f.algebraicityFact
theorem Facts0.conj (f : Facts0) (o : Leaves1) (hFP : FixedPartForBranch) : WeaklySpecialConjugate :=
  o.weaklySpecialImplication f.goodLevelExists₃ hFP f.fL4 f.fL9 f.lemmaTenHolds f.specialDomainsAdmissible₂ f.lemmaFifteenHolds f.lemmaSixteenHolds f.fC0 f.fC3 f.fC7 f.fC8 f.fC9

theorem frame (o : Leaves1) (thetaBaseExists₂ : ThetaBaseExists) (siegelReductionExists₂ : SiegelReductionExists) (h1 : GaloisMarkingExists) (h2 : GaloisMarkingSymplecticCompat) (h3 : GaloisMarkingInverse) (h4 : GaloisMarkingComposition)
    (h5 : GaloisMarkingTransfer) (hFP : Facts0 → FixedPartForBranch) (hAS : Facts0 → AxSchanuelOnArc) (hC : Facts0 → PointCountLevelAfterConstant) (hX : Facts0 → WeaklySpecialConjugate → SiegelComplexityBound) :
    ZilberPink :=
  have f := facts0 o thetaBaseExists₂ siegelReductionExists₂ h2 h3 h4 h5
  have hc := f.conj o (hFP f)
  top_of siegelReductionExists₂ f.goodLevelExists₃ h1 (hAS f) (hC f) (hX f hc) f.firstAuxiliaryFact f.secondAuxiliaryFact
    (o.oTS f.fL1 f.fL2 f.fL9 f.specialDomainsAdmissible₂ f.lieTransportOfStructure₂ f.lemmaFifteenHolds f.finiteBoundedDenominatorAlgebras₂ f.fA2 f.algebraicityFact f.fK3 hc f.fT0 f.secondAuxiliaryFact)
    f.fT4 f.fP3 f.formalFinitenessFact f.fourthAssemblyStepHolds

end SiegelZilberPink
