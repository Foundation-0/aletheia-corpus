/- Reading edition
Packages extracted constants from many auxiliary statements, bounds each by iterated
Ackermann levels of a size parameter, and chains these finite-form statements into an
algebraic height-or-subspace bound.
-/

import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.SpecialPoints.E.EffectiveResidueSeparationStatements
import P.PureShimura.F.FinitenessEstimateStatements
import P.Siegel.E.ExplicitBoundVersionsOfModelHypotheses
import P.Siegel.M.ModelSpecializationTransferStatements
import P.Siegel.L.LieCoreAndCongruenceStatements
import P.Siegel.S.SeparatedZeroSetsMonodromyStatements
import P.Siegel.S.SiegelComparisonAndSliceStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H
open PureShimura2 PureShimura2.H PureShimura2.FinitenessEstimates Setup6
variable (S : Scheme2) (D : Datum2) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def domainShapeConst := rowSchedule fun h : AnalyticDiscDistortionBound => h D
structure hzPrimeBound : Prop where
  hundred_le_lam : ScaleAtLeast65536 R
  sz : Setup6.SizeAtMost2 D R
  hyPos : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, domainShapeConst D c
def killingPositivityConst := rowSchedule fun h : heightComparison3 => h D
def chartConst2 := rowSchedule fun h : SpanCongruenceBound => h D
def dimensionConst (n : ℕ) := rowSchedule fun h : QuadraticFieldExtensionBound => h n
def reducedFinitenessBound := rowSchedule fun h : periodBound => h D
def transferConst2 := rowSchedule fun h : LieEnvelopeDimensionCondition => h D
def frobeniusPrimeConst := rowSchedule fun h : FinitenessEstimates.BoundedFrobeniusPrime => h D
def scheduledBound (c₀ : ℕ) := rowSchedule fun h : MainReduction3 => h D c₀
def blockDecompositionConst (c₀ : ℕ) (d : Type) [Fintype d] := rowSchedule fun h : FinitenessStatement2 => h D c₀ d
def hOneLe11 : Prop := ∀ D R c₀, hzPrimeBound D R → c₀ ≤ R → Le R 120 (killingPositivityConst D) ∧ Le R 120 (chartConst2 D) ∧ Le R 120 (dimensionConst D.n) ∧ Le R 120 (reducedFinitenessBound D) ∧
  Le R 120 (transferConst2 D) ∧ Le R 120 (frobeniusPrimeConst D) ∧ Le R 120 (scheduledBound D c₀)
def FiniteFormSpecializationsReduction : Prop := N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → F.CanonicalHeights2 → F.SpecialLieStructure → F.SubvarietyBasicProperties → F.MinimalLieDomainProperties → Siegel2.uniformHeightOrSubspace.ThreeCirclesBound → Siegel2.uniformHeightOrSubspace.IntegerLatticeCramerBounds → hOneLe11
def EffectiveDomainAndChartBounds : Prop := ∀ D R c₀ (d : Type) [Fintype d], hzPrimeBound D R → c₀ ≤ R → Le R 200 (blockDecompositionConst D c₀ d)
def GeometryFromTransportAndInverse : Prop := FunctionalTranscendence.recursive_bound_spec → Siegel2.uniformHeightOrSubspace.GoodSliceBasePointExists → Siegel2.uniformHeightOrSubspace.DiagonalJoinBound → Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists → GradedFamilyAuxiliaryData → hOneLe11 → EffectiveDomainAndChartBounds

section
variable {D} (C : D.ThetaFamilyData) (ζ : ℂ)
def growthConst3 := rowSchedule fun h : growthProp => h D C
def thetaLevelConst (m : ℕ) := rowSchedule fun h : HasSmallPrimeLevelStructure C ζ m => h
def thetaEquationFamilies : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, Siegel2.FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R)) ∧ rowSchedule (fun h : ThetaEquations ∧ zFamily C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure BoundedInputData : Prop where
  hDist7 : hzPrimeBound D R
  seq2 : zFamily C ζ
  matrixCentralizer : EffectiveResidueSeparation.BoundedInputData C ζ R
  zero_add_shift_eq_mixed_add_zero : ∃ b ≤ R, growthConst3 C (b : ℕ)
  exists_scheme_bound_of_orthogonality : ∃ c ≤ R, PureShimuraBounds2.kernelLevelBound C c
  eqn : thetaEquationFamilies R C ζ
def pointRepresentationConst (m n : ℕ) := rowSchedule fun h : CanonicalHeights2 ∧ zFamily C ζ ∧ H.kernelLevelBound C => h.1 D C ζ h.2.1 m n h.2.2
def torsionLevelConst (m₀ m c₁ : ℕ) := rowSchedule fun h : SchemeClassFromZeroBound ∧ zFamily C ζ ∧ H.kernelLevelBound C ∧ HasSmallPrimeLevelStructure C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def HasSmallPrimeLevelStructure : Prop := ∃ ζ, flagWeightsSatisfy R ζ ∧ zFamily C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, thetaLevelConst C ζ m c
end
def subringCountConst := rowSchedule fun h : ThetaRatioHeightBound S => h D
def NonsplitPlaceCountStatement := rowSchedule fun h : PrimeSumHeightBound2 S => h D
def BoundedPointsAndRepresentations : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ R m n, BoundedInputData R C ζ → m ≤ R → n ≤ R → Le R 260 (pointRepresentationConst C ζ m n)
def MainReduction10 : Prop := FunctionalTranscendence.PeriodCoordinateTopology → FunctionalTranscendence.UniformBounds2 → Siegel2.AnalyticUniformization.ArithmeticComputability → FunctionalTranscendence.PointMapInjective → FunctionalTranscendence.LevelFourPeriodicVectorsFixed → FunctionalTranscendence.recursive_bound_spec → Siegel2.FrobeniusProjectiveFiltration.hMulBound6 → Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound → Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting → ThetaMatrixArithmetic.BinaryField → Siegel2.uniformHeightOrSubspace.SmallRelationTransfer →
  Siegel2.uniformHeightOrSubspace.BoundedDefiningPolynomialsExist → Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall → GeneratedFieldDegreeBound → HomogeneousHeightComparison → AuxiliaryVanishing → TaggedLimitProperty → TranslationBoundsAndSubmoduleCriterion → Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution → Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder → Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation → Siegel2.uniformHeightOrSubspace.QuotientDensityBound → Siegel2.uniformHeightOrSubspace.UnionDensityBound → EffectiveDomainAndChartBounds → BoundedPointsAndRepresentations
def BoundedTorsionLevels : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ R m₀ m c₁, BoundedInputData R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, thetaLevelConst C ζ m₀ c) →
  Le R 320 (torsionLevelConst C ζ m₀ m c₁)
def AuxReduction : Prop := Siegel2.FrobeniusProjectiveFiltration.ExplicitModelWithGenerator → Siegel2.FrobeniusProjectiveFiltration.ExplicitSmallValuationElement → Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion → Siegel2.uniformHeightOrSubspace.SmallRelationTransfer → Siegel2.uniformHeightOrSubspace.valuationTransfer → Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds → Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound → ExtendAutomorphismMatchingValuation → GaloisConjugationStatement → Siegel2.F.domainAutomorphismProperties →
  BoundedPointsAndRepresentations → BoundedTorsionLevels
def HeightGapAlternative : Prop := ∀ (S : Scheme2) D ζ R m₀, BoundedInputData R (S.C D) ζ → PowerValuesCommuteWithCells (S.C D) → m₀ ≤ R → (∃ c ≤ R, thetaLevelConst (S.C D) ζ m₀ c) → Le R 360 (NonsplitPlaceCountStatement S D)
def MainStepReduction2 : Prop := F.SpecialLieStructure → Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound → BoundedTorsionLevels → EffectiveResidueSeparation.ResidueSubspaceFamily true → EffectiveResidueSeparation.ResidueSubspaceFamily false → HeightGapAlternative
def HeightOrSubspaceStatement : Prop := ∀ (S : Scheme2) D R, ScaleAtLeast65536 R → (∃ c ≤ R, subringCountConst S D c) → (∃ c ≤ R, NonsplitPlaceCountStatement S D c) → heightOrSubspaceAlt (S.C D) (A 9 R)
def ExistsAlgebraicThetaGenerator : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) R, ScaleAtLeast65536 R → C.r 3 + 2 ≤ R → EffectiveResidueSeparation.boundedThetaChartEquations C R → HasSmallPrimeLevelStructure R C →
  ∃ ζ, flagWeightsSatisfy (A 20 R) ζ ∧ zFamily C ζ ∧ thetaEquationFamilies (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, thetaLevelConst C ζ m c

structure Support2 : Prop where
  hDist7 : hzPrimeBound D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : EffectiveResidueSeparation.boundedThetaChartEquations (S.C D) R
  zero_add_shift_eq_mixed_add_zero : ∃ b ≤ R, growthConst3 (S.C D) (b : ℕ)
  exists_scheme_bound_of_orthogonality : ∃ c ≤ R, PureShimuraBounds2.kernelLevelBound (S.C D) c
  sz : ∃ c ≤ R, subringCountConst S D c
  scaleChain : HasSmallPrimeLevelStructure R (S.C D)
def algebraicRelationHeightBound : Prop := ∀ S D R, Support2 S D R → heightOrSubspaceAlt (S.C D) (A 400 R)
def FinalTheoremReduction : Prop := (∀ (S : Scheme2) D, PowerValuesCommuteWithCells (S.C D)) → ExistsAlgebraicThetaGenerator → HeightGapAlternative → HeightOrSubspaceStatement → algebraicRelationHeightBound
end PureShimuraBounds2.H
