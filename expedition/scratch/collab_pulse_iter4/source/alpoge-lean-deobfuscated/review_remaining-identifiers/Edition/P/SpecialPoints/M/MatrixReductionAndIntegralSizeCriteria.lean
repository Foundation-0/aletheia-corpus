/- Reading edition
Defines bounded congruence representatives, logarithmic height estimates and integral size
requirements, together with implications connecting these conditions through explicit
growth functions.
-/

import P.SpecialPoints.Z.ZilberPinkIntermediateStatements
import P.SpecialPoints.F.FieldResultBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix
open Module (finrank)
open Height (logHeight₁)
def iteratedFrameSelection : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), ScaleAtLeast65536 s → (∀ n, GrowthBounds.slotDegree 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, ZilberPink3.H.termModel x ∅ ∅ (GrowthBounds.slotDegree 1 (f^[i] s)) (f^[i + 1] s) I p
def algebraicRelationHeightBound : Prop := ∀ (k : ComplexSubfield) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), ScaleAtLeast65536 R → s ≤ R → HasBoundedSimpleRootRelation R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def frameHeightBoundCriterion : Prop := ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) → algebraicRelationHeightBound → PolynomialBezoutPreparation → FrameProjectionLifting → rationalGrowth → UniformIntegralityDenominator → uniformTraceDescentCondition → DerivationClosureBounds → AuxiliaryHeightSublinear
section
variable (D : Datum2) (R b : ℕ)
def boundedCongruenceReduction : Prop := ∀ q ≤ R, 0 < q → ∀ α, HasBoundedDenominator D q α → ∃ γ ∈ D.level2 3, ReducedFourVertexData b (castMap2 γ * α)
def boundedCongruenceRepresentatives2 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ GradingRep M 𝒜 ∧ (∀ i, ReducedFourVertexData b (𝒜 i)) ∧
  ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i
variable {D}
def integralSizeFromHeight (C : D.ThetaFamilyData) (c : ℕ) : Prop := ∀ y (k : ComplexSubfield) [NumberField k] (r : ℝ), C.Support2 k y → BadPrimesBound C k y r →
  C.HasIntegralHeightBound k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : Scheme2)
def boundedCongruenceReductionAtPeriodPoints := ValuationMatrixBounds.forAllPeriodPoints F boundedCongruenceReduction
def ThetaTorsionAndClosedSubgroupBounds := ValuationMatrixBounds.forAllPeriodPoints F boundedCongruenceRepresentatives2
def uniformImportedInputs : Prop := ∀ D R, isBoundedDatum D R → ∃ c, BoundedData (S.C D) c F (F R)
def uniformIntegralSizeFromHeight : Prop := ∀ D R, isBoundedDatum D R → integralSizeFromHeight (S.C D) (F R)
def congruenceReductionCriterion : Prop := ∀ F, MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → ValuationMatrixBounds.ArithmeticActionClosedSetCriterion F → boundedCongruenceReductionAtPeriodPoints (hxPolar F)
def finiteRepresentativesOfReduction : Prop := ∀ F, MonotoneWithAckermannLowerBound F → boundedCongruenceReductionAtPeriodPoints F → ThetaTorsionAndClosedSubgroupBounds (hxPolar F)
def importedInputsOfRepresentatives : Prop := ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → PureShimuraBounds2.AdaptedPolynomialBasis F → ValuationMatrixBounds.ProjectiveThetaImageInvariance F → ValuationMatrixBounds.PeriodCoordinateTopology F → ValuationMatrixBounds.SummableGramOverCongruence F → ValuationMatrixBounds.ThetaDecayBeatsPolynomial F S → ValuationMatrixBounds.PowerGrowthBound F S → ValuationMatrixBounds.UniformThetaChartAnalyticBounds F S →
  ThetaTorsionAndClosedSubgroupBounds F → uniformImportedInputs (hxPolar F) S
def integralSizeOfImportedInputs : Prop := ThetaRatioHeightBound → ∀ F S, MonotoneWithAckermannLowerBound F → uniformImportedInputs F S → uniformIntegralSizeFromHeight (hxPolar (integerLogHeight (hxPolar F))) S
end PureShimuraBounds2.Z
