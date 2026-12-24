/- Reading edition
Defines the propositional statements chaining the many intermediate results, each
asserting that certain earlier inputs imply a further step, culminating in height and
point counting bounds for abelian variety families.
-/

module
public import P.AbelianHeights.T.ThetaPeriodFrameworkDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Neron2

def topFormBaseChangeStep : Prop := TopFormCoordinates → TopFormBaseChange
def topFormCoordsStatement : Prop := TopFormCoordinates
def productFormStep : Prop := TopFormCoordinates → TopFormBaseChange → DifferentialTransfer
def realValuationExtensionStatement : Prop := RealValuationExtension
def placeExtensionStep : Prop := RealValuationExtension → ValuationExtension9
def placeLiftStatement : Prop := GaussValuationExtension
def placeAxiomsStatement : Prop := ScaledPointProperties
def gaussPlaceStatement : Prop := GaussValuationPlace
def simpleRootExtensionStatement : Prop := SmoothPointUnitFactorization
def frameCriteriaStep : Prop := TopFormCoordinates → ScaledPointProperties → GaussValuationPlace → SmoothPointUnitFactorization → FrameCriteria
def localNormStep : Prop := TopFormCoordinates → ScaledPointProperties → GaussValuationFrame
def separatingParameterStep : Prop := TopFormCoordinates → ScaledPointProperties → ResidueFieldReduction
def embeddingSeparationStep : Prop := RealValuationExtension → ScaledPointProperties → EmbeddingSeparation
def SharpWitnessImplication : Prop :=
  TopFormCoordinates → ScaledPointProperties → GaussValuationPlace → FrameCriteria → GaussValuationFrame → ResidueFieldReduction → EmbeddingSeparation → sharpWitnessExists
def localLiftAuxStep : Prop :=
  TopFormCoordinates → RealValuationExtension → GaussValuationExtension → ScaledPointProperties → GaussValuationPlace → SmoothPointUnitFactorization → FrameCriteria → IntegralSpecialization
def weightedSupportStep : Prop := ScaledPointProperties → WeightedSupportSystem
def DifferentialFrameExchangeReduction : Prop := TopFormCoordinates → ScaledPointProperties → DifferentialFrameExchange
def auxiliaryBoundStep : Prop := TopFormCoordinates → ScaledPointProperties → FrameLifting
def liftStep5 : Prop :=
  TopFormCoordinates → TopFormBaseChange → RealValuationExtension → ScaledPointProperties → SmoothPointUnitFactorization → FrameCriteria → sharpWitnessExists → IntegralSpecialization →
  WeightedSupportSystem → DifferentialFrameExchange → FrameLifting → Lift
def compositumFractionStep : Prop := ValuationExtension9 → GaussValuationExtension → GaussValuationPlace → SmoothPointUnitFactorization → Compositum2
def primeExtensionNormStep : Prop := Lift → PrimeExtensionNormBound
def compositumNormStep : Prop := ScaledPointProperties → sharpWitnessExists → Lift → Compositum2 → CompositumLocalNorm
def gaussResidueStep : Prop := TopFormCoordinates → GaussResidueTranscendence
def productNormStep : Prop := TopFormCoordinates → DifferentialTransfer → GaussValuationFrame → sharpWitnessExists → GaussResidueTranscendence → ProductNormSubmultiplicative
def normScalingStep : Prop := TopFormBaseChange → NormScalingInvariance
def dualSubgroupStatement : Prop := DualSubgroupProperties
def thetaTowerStatement : Prop := GaloisCorrespondence
def compositumAutStatement : Prop := CompositumAutomorphisms
def towerGaloisStep : Prop := GaloisCorrespondence → CompositumAutomorphisms → FieldDescentFromHeights
def compositumGaloisStep : Prop := CompositumAutomorphisms → TranslationHeightComparison
def galoisAssemblyStep : Prop := CompositumAutomorphisms → FieldDescentFromHeights → TranslationHeightComparison → DualPairCompositum
def dualNormAssemblyStep : Prop := NormScalingInvariance → PrimeExtensionNormBound → CompositumLocalNorm → DualSubgroupProperties → GaloisCorrespondence → DualPairCompositum → RelativeIndexNormInequality
def archModelStatement : Prop := ModelNormCompat
def archProductStep : Prop := TopFormCoordinates → ModelNormCompat → ModelNormBaseChange
def productIndependenceStatement : Prop := ProductIndependence
def productModelStep : Prop := ModelNormCompat → ProductIndependence → ProductModel
def compositumDescentStep : Prop := ModelNormCompat → CompositumDescent
def everywhereRegularStep : Prop := TopFormCoordinates → TopFormBaseChange → DifferentialTransfer → EverywhereRegularClosure
def numberFieldPlacesStep : Prop := RealValuationExtension → AlgebraicValuationBasics
def finiteDescentStatement : Prop := BaseChangeCompositum
def idealDescentStep : Prop := TopFormCoordinates → ValuationExtension9 → ScaledPointProperties → CompositumDescent → BaseChangeCompositum → ExistsAbovePlace
def chartCoverStep : Prop := CompositumDescent → AlgebraicValuationBasics → BaseChangeCompositum → ExistsBelowPlace
def idealOrderBoundStep : Prop := TopFormCoordinates → TopFormBaseChange → AlgebraicValuationBasics → ExistsAbovePlace → FormIdealOrderBound
def topFormIdealStep : Prop := TopFormCoordinates → IntegralModelDescent
def localChartIntegralityStep : Prop := TopFormCoordinates → TopFormBaseChange → sharpWitnessExists → ExistsBelowPlace → LocalChartIntegrality
def idealPowerStatement : Prop := FractionalIdealPowerBound
def idealHeightStep : Prop := AlgebraicValuationBasics → IntegralModelDescent → LocalChartIntegrality → FractionalIdealPowerBound → LocalPowerBound
def FrameHeightBoundCriterion : Prop := AlgebraicValuationBasics → BaseChangeCompositum → ModelNormCompat → CompositumDescent → FormIdealOrderBound → LocalPowerBound → HeightComparison3
def baseChangeRegularStep : Prop := TopFormCoordinates → TopFormBaseChange → ModelNormCompat → AlgebraicValuationBasics → BaseChangeCompositum → RegularBaseChange
def galoisCountableStatement : Prop := ComplexAutExtension
def thetaAxiomsStatement : Prop := ThetaAnalyticFacts
def thetaLinearMapStatement : Prop := ThetaLabelFunctoriality
def thetaScalingStep : Prop := ThetaAnalyticFacts → GenericThetaPointExists
def GenericSequenceCriterion : Prop := ThetaAnalyticFacts → ForGenericSequence
def PlaceResidueCriterion : Prop := ComplexAutExtension → ThetaAnalyticFacts → ForGenericSequence → PlaceResidueProperties
def thetaGaloisStep : Prop := ComplexAutExtension → ThetaAnalyticFacts → ThetaLabelFunctoriality → ForGenericSequence → PlaceResidueProperties → TranslationAutomorphisms
def thetaRationalityStatement : Prop := ThetaShiftCocycle
def thetaTorsionStep : Prop := ThetaAnalyticFacts → ForGenericSequence → PlaceResidueProperties → TranslationAutomorphisms → ThetaShiftCocycle → ThetaLevelStructureExists
def thetaFieldStep : Prop := ComplexAutExtension → ThetaAnalyticFacts → ThetaLabelFunctoriality → ForGenericSequence → PlaceResidueProperties → ThetaStructureHasLaw
def divisibilityTorsionStep : Prop := ComplexAutExtension → ThetaAnalyticFacts → ThetaLabelFunctoriality → ForGenericSequence → PlaceResidueProperties → GeometricDivisibilityAndTorsion
def thetaTranslationStep : Prop := GaloisCorrespondence → ThetaAnalyticFacts → PlaceResidueProperties → GaloisLatticeCorrespondence
def thetaDensityStep : Prop := ThetaAnalyticFacts → DualPairForLattice
def DualStatement : Prop := FieldOfDefinitionStatement
def thetaModelStatement : Prop := LinearlyDisjointOverQbar
def thetaModelAssemblyStep : Prop :=
  ComplexAutExtension → ThetaAnalyticFacts → ThetaLabelFunctoriality → ForGenericSequence → PlaceResidueProperties → GaloisLatticeCorrespondence → FieldOfDefinitionStatement → LinearlyDisjointOverQbar →
  AbelianFunctionFieldInFixedField
def thetaTranslationAssemblyStep : Prop := ComplexAutExtension → ThetaAnalyticFacts → ThetaLabelFunctoriality → ForGenericSequence → PlaceResidueProperties → GaloisLatticeCorrespondence → CompositumStatement
def thetaHeightStep : Prop := ThetaAnalyticFacts → LinearlyDisjointOverQbar → NumberFieldModelExists
def thetaModularFormsStep : Prop :=
  TopFormCoordinates → TopFormBaseChange → ModelNormCompat → CompositumDescent → AlgebraicValuationBasics → NumberFieldModelExists → regularModelExists → regularThetaFormsProportional →
  archSqNormEqOfSameForm → regularFormChartExpansion → valuationChartCover → ExistsFormAtDivisibleLevels
def archRegularStep : Prop := TopFormCoordinates → TopFormBaseChange → ModelNormCompat → ModelNormBaseChange → EverywhereRegularClosure → OptimalFormTransfer
def familyModelStep : Prop := TopFormCoordinates → TopFormBaseChange → ModelNormCompat → CompositumDescent → AlgebraicValuationBasics → BaseChangeCompositum → OptimalFormRegularModel
def monicEstimatesStep : Prop :=
  ProductNormSubmultiplicative → DualSubgroupProperties → GaloisCorrespondence → RelativeIndexNormInequality → ModelNormBaseChange → ProductIndependence → ProductModel → EverywhereRegularClosure →
  GenericThetaPointExists → ThetaLevelStructureExists → ThetaStructureHasLaw → GeometricDivisibilityAndTorsion → DualPairForLattice → AbelianFunctionFieldInFixedField → CompositumStatement →
  ExistsFormAtDivisibleLevels → OptimalFormTransfer → UniformizationEighthPowerNormBounds
def DerivationIntegrality4 : Prop := Small2

def ackBoundStep : Prop := NormScalingInvariance → ModelNormCompat → CompositumDescent → AlgebraicValuationBasics → EverywhereRegularClosure → HeightComparison3 → RegularBaseChange →
  NumberFieldModelExists → UniformizationEighthPowerNormBounds → Small2 → ∀ (R : ℕ → ℕ → ℕ) (C C₀ C₃ : ℕ → ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ),
    ThetaHeightBoundForAbelian R C → (∀ g n, 0 < R g n ∧ Even (R g n) ∧ M₂ (8 * g) ∣ R g n) →
    (thetaModelHeightBound M₂ fun g M => C₂ g M) → conductorHeightBound C₀ →
    (∀ g n d, C g n d + C₂ (8 * g) (R g n) + 1 ≤ C₃ g n d ∧ C₀ g n d ≤ C₃ g n d) → IdealHeightBound2 C₃
def familiesStep : Prop := ModelNormCompat → OptimalFormRegularModel → UniformizationEighthPowerNormBounds → Small2 → ∀ R C, ThetaHeightBoundForAbelian R C → AllVarietiesOccurInFamilies2
def pointsHeightBoundStep : Prop := MultipliersEqSmoothOfNeronOrProper → faltingsHeightLeFormBound → ∀ C, IdealHeightBound2 C →
  NeronIdealHeightBound C ∧ FaltingsHeightBound2 C

end ArithmeticCore.AbelianHeights2.Dual
