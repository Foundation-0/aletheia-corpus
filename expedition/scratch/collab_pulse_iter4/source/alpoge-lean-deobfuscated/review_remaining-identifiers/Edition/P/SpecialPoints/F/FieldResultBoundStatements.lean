/- Reading edition
Lists quantitative statements about period domains, including reduction bounds, chart
estimates, cusp data, theta function norm bounds and growth controls, each packaged
uniformly over bounded data.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.U.UniformCollisionAndRepresentatives

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open H (thetaMonomialSum modularAction HasBoundedDenominator)
open FunctionalTranscendence (ThetaCoordinateChange)
open Siegel2 (intMatrixToReal2 LaurentPoly)
def HasAckermannReduction : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → ∀ Q : SquareMatrix n ℝ, Q.PosDef → ∃ (P : IntGL n) (χ : Fin n → ℝ), LaurentPoly (1 / A 1 R) ((intMatrixToReal2 P.1)ᵀ * Q * intMatrixToReal2 P.1) χ
def ConjugatedMatrixEntryBound : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, ScaleAtLeast65536 R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → intMatrixToReal2 Z = P' * B * P → LaurentPoly (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def HolomorphicDerivativeLowerBound : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), ScaleAtLeast65536 R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : Datum2) (R b : ℕ)
def boundedLocus : Set (Vec2 D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def bracket2 {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def HasBoundedDenominator2 (α : SquareMatrix D.n ℚ) : Prop := D.EquivariantBasisChanges D α ∧ ReducedFourVertexData b α
def DefinableBasicSets : Prop := PointedDifferentialAlgebra b (· ∈ periodPoints2 D.L) ∧ PointedDifferentialAlgebra b (· ∈ D.X) ∧ PointedDifferentialAlgebra b (hasFamilySizeWithAdvice D) ∧ (PointedDifferentialAlgebra b fun p : Vec2 D.n ℂ × Vec2 D.n ℝ × Vec2 D.n ℝ => D.IsAdjointDomainShift p.1 p.2.1 p.2.2) ∧
  (PointedDifferentialAlgebra b fun p : Vec2 D.n ℝ × Vec2 D.n ℝ × Vec2 D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (PointedDifferentialAlgebra b fun p : SquareMatrix D.n ℂ × Vec2 D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.idx5 p.1 p.2.1) ∧ PointedDifferentialAlgebra b fun p : Vec2 D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = blockMinGram D p.1
def FiniteSameValueFiber : Prop := {z ∈ periodPoints2 D.L | N.exceptionRateNNReal D z = N.exceptionRateNNReal D D.y₀}.ncard ≤ b
def SiegelSetCoverBounds : Prop := (∀ y ∈ D.X, ∃ P, D.IntegralChangeOfBasis P (1 / b) y) ∧ D.IntegralChangeOfBasis 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.IntegralChangeOfBasis P (1 / R) y → D.IntegralChangeOfBasis P' (1 / R) y → CellAssignment b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : IntGL D.n → Fin b,
    ∀ P P' y y', D.IntegralChangeOfBasis P (1 / R) y → D.IntegralChangeOfBasis P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.level2 M
def CoordinateGrowthBounds : Prop := (∀ y ∈ D.X, ‖y‖ * blockMinGram D y ≤ b ∧ 1 ≤ bracket2 b y * blockMinGram D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, hasFamilySizeWithAdvice D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def QuadraticFormGrowthBounds : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x)) ∧ (∀ i j, |D.twistedKillingForm y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.isAutomorphismMatrix D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : Vec2 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ permutationTags x‖
def LocalAlgebraicChart (c : ThetaCoordinateChange D) : Prop := hasBoundedCoords ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (bracket2 b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ bracket2 b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ bracket2 b y * ‖x - y‖
def ChartsExistAndBounded : Prop := (∃ c, LocalAlgebraicChart D b c) ∧ ∀ c : ThetaCoordinateChange D, hasBoundedCoords ℂ R c.B → LocalAlgebraicChart D b c
def SummableWeightSeries : Prop := ∃ e ≤ b, ∃ u : D.level2 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.level2 3, blockMinGram D (act2 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def AnalyticDiscComparison : Prop := ∀ (β : ℂ → Vec2 D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def FiniteAdelicRepresentatives : Prop := ∃ 𝒮 : Finset (SquareMatrix D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : SquareMatrix D.n (LatticeModel.HasBoundedProjectiveCoords p)), p.Prime →
  Lie.isAutomorphismMatrix D.L a → LatticeModel.hasDenominatorBound N a → ∃ P ∈ 𝒮, ∃ d α, normProduct.IsBoundedIsogeny D D d α ∧ LatticeModel.hasDenominatorBound 1 (a⁻¹ * LatticeModel.auxWidth p (α * P))
def GenericBoundedPoint : Prop := ∃ z ∈ boundedLocus D b, hasBoundedCoords ℝ b z ∧ D.shiftDerivation (D.partner z) = ⊥
def RationalAutomorphismApproximation : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ boundedLocus D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, HasBoundedDenominator2 D ((b * Q) ^ b) α ∧ ‖y - modularAction D α x‖ ≤ 1 / Q
variable {D}
structure smallCols (a : D.NilpotentConeData) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = boundedLocus D ρ
  inducedMap : ∃ π : Fin 5 → SquareMatrix D.n ℚ, (∀ i, ReducedFourVertexData b (π i)) ∧ (∀ j, π 4 *ᵥ matrixCentralizer (a.N j) = matrixCentralizer (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.EquivariantBasisChanges D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure natSmulCancels (a : D.NilpotentConeData) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.IsAdjointDomainShift (a.coordVal z) x y ∧ ‖y‖ ≤ bracket2 b z ∧
    ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ≤ bracket2 b z ∧ 1 ≤ bracket2 b z * ‖D.idx5 (D.e2 (a.coordVal z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → act2 γ y ∈ a.set → ‖act2 γ y‖ ≤ b * (1 + ‖y‖)
  center2 : ∃ α, HasBoundedDenominator2 D b α ∧ ∀ y ∈ a.set, ‖modularAction D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, flagWeightsSatisfy R (ν j)) → ∃ α, HasBoundedDenominator2 D b α ∧ ∀ z x y, D.IsAdjointDomainShift (a.coordVal z) x y → D.IsAdjointDomainShift (a.coordVal fun j => z j + ν j) x (modularAction D α y)
variable (D)
def LevelPointsInCusps : Prop := ∀ y, LevelFunction D R y → ∃ a : D.NilpotentConeData, smallCols b a ∧ y ∈ a.set
def LevelPointsNormBound : Prop := ∀ y, LevelFunction D R y → ∀ γ, IsAut2 D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖act2 γ y‖)
def CuspCovering : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ a : D.NilpotentConeData, smallCols b a ∧ act2 γ y ∈ a.set
def CuspDataEstimates : Prop := ∀ a : D.NilpotentConeData, smallCols R a → natSmulCancels R b a
def HomogeneousGrowthBound : Prop := ∀ k f (s : ℝ), D.IsAutomorphicForm 3 k f → (∀ y ∈ boundedLocus D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * bracket2 b y ^ (k + 1)
def AutomorphicTranslateBound : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.IsAutomorphicForm 3 k f → ∀ x ∈ boundedLocus D R,
  (∀ α, HasBoundedDenominator2 D b α → ‖modularAction D α x - x‖ ≤ 1 / R → ‖f (modularAction D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * bracket2 b y
def CuspLowerBound : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.NilpotentConeData), smallCols R a → D.IsAutomorphicForm 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * bracket2 R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y →
    ∃ α, HasBoundedDenominator2 D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (modularAction D α y)‖
variable {D} (C : D.ThetaFamilyData)
abbrev productNorm : Vec2 D.n ℝ → ℝ := thetaMonomialSum D (C.θ 3) (C.𝒯 3)
def ThetaPolynomialComparison : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ boundedLocus D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ boundedLocus D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def ThetaWeightedInvariance : Prop := ∀ α, HasBoundedDenominator2 D R α → ∀ k ≤ R, scaleFactor5.ExpansionTermIndex 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (modularAction D α y)‖ ^ 2 * blockMinGram D (modularAction D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k)
def ThetaNormTransformBound : Prop := ∀ α, HasBoundedDenominator2 D R α → ∀ y ∈ D.X, (productNorm C (modularAction D α y) / b) ^ b ≤ productNorm C y
def ThetaNormTwoSided : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ bracket2 b y ∧ 1 ≤ bracket2 b y * ‖C.θ 3 y‖
def ThetaNormCuspDecay : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ a : D.NilpotentConeData, smallCols b a ∧ act2 γ y ∈ a.set ∧ productNorm C y ≤ b * Real.exp (-(‖act2 γ y‖ / b))
def ThetaNormLowerBound : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ productNorm C y
def ThetaJacobianLowerBound : Prop := ∀ c : ThetaCoordinateChange D, hasBoundedCoords ℂ R c.B → ∀ x ∈ boundedLocus D R, ∀ t i₀, hasFamilySizeWithAdvice D t → (∀ i, ‖Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (productNorm C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def ReductionFromThetaNorm : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ productNorm C y → ∃ γ ∈ D.level2 3, ‖act2 γ y‖ ≤ b * (1 + Y)
def ThetaWeightedProductBound : Prop := ∀ k, (∀ i, D.IsAutomorphicForm 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.level2 3,
  productNorm C y * ((1 + ‖act2 γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k)) ^ R ≤ b
def ThetaNormPowerComparison : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, HasBoundedDenominator D q α ∧ productNorm C y ≤ b * productNorm C (modularAction D α y) ^ m
def ThetaChartAnalyticBound : Prop := ∀ c : ThetaCoordinateChange D, hasBoundedCoords ℂ R c.B → ∀ x ∈ boundedLocus D R, ∀ t r, hasFamilySizeWithAdvice D t → r = (productNorm C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => Siegel2.F.embed2 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : Scheme2)
def forAllPeriodPoints (P : Datum2 → ℕ → ℕ → Prop) : Prop := ∀ D R b, isBoundedDatum D R → F R ≤ b → P D R b
def forAllGenerators (P : ∀ {D : Datum2}, ℕ → ℕ → D.ThetaFamilyData → Prop) : Prop := forAllPeriodPoints F fun D R b => P R b (S.C D)
def DefinableBasicSetsAtPeriodPoints := forAllPeriodPoints F fun D _ => DefinableBasicSets D
def UniformDedekindZetaZeroFreeRegion := forAllPeriodPoints F fun D _ => FiniteSameValueFiber D
def ArithmeticActionClosedSetCriterion := forAllPeriodPoints F SiegelSetCoverBounds
def QuadraticFormGrowthAtPeriodPoints := forAllPeriodPoints F fun D _ => QuadraticFormGrowthBounds D
def ProjectionEntryBoundsAtPeriodPoints := forAllPeriodPoints F fun D R b => projectionEntryBound D R b
def uniformLevelPointsInCusps := forAllPeriodPoints F LevelPointsInCusps
def uniformLevelPointsNormBound := forAllPeriodPoints F LevelPointsNormBound
def ProjectiveThetaImageInvariance := forAllPeriodPoints F fun D _ => CoordinateGrowthBounds D
def PeriodCoordinateTopology := forAllPeriodPoints F ChartsExistAndBounded
def SummableGramOverCongruence := forAllPeriodPoints F fun D _ => SummableWeightSeries D
def AnalyticDiscDistortionBound := forAllPeriodPoints F fun D _ => AnalyticDiscComparison D
def uniformFiniteAdelicReps := forAllPeriodPoints F fun D _ => FiniteAdelicRepresentatives D
def IsSpecialPoint := forAllPeriodPoints F fun D _ => GenericBoundedPoint D
def LocalModels := forAllPeriodPoints F RationalAutomorphismApproximation
def ThetaModularProducts := forAllPeriodPoints F fun D _ => CuspCovering D
def scaleFactor5 := forAllPeriodPoints F CuspDataEstimates
def growthEstimate2 := forAllPeriodPoints F fun D _ => HomogeneousGrowthBound D
def boundedPointVanishingCriterion := forAllPeriodPoints F AutomorphicTranslateBound
def LinearDescentOfTrivialTorsionFiber := forAllPeriodPoints F CuspLowerBound
def HolomorphicCoordinateHeightComparison := forAllGenerators F S ThetaPolynomialComparison
def ProjectiveHeightLaws := forAllGenerators F S ThetaWeightedInvariance
def HeightNormalization := forAllGenerators F S ThetaNormTransformBound
def FrameDeterminantBounds := forAllGenerators F S fun _ => ThetaNormTwoSided
def DimensionUltraproduct := forAllGenerators F S fun _ => ThetaNormCuspDecay
def unitCombination := forAllGenerators F S fun _ => ThetaNormLowerBound
def existsUnitJacobianMinor := forAllGenerators F S ThetaJacobianLowerBound
def growthProp := forAllGenerators F S fun _ => ReductionFromThetaNorm
def ThetaDecayBeatsPolynomial := forAllGenerators F S ThetaWeightedProductBound
def PowerGrowthBound := forAllGenerators F S ThetaNormPowerComparison
def UniformThetaChartAnalyticBounds := forAllGenerators F S ThetaChartAnalyticBound
theorem forAllPeriodPoints.up {F F' P} (h : forAllPeriodPoints F P) (l : ∀ R, F R ≤ F' R) : forAllPeriodPoints F' P := fun D R b s k => h D R b s ((l R).trans k)

end PureShimuraBounds2.ValuationMatrixBounds
