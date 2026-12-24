/- Reading edition
States the period domain hypotheses used downstream, including group translation, analytic
charts, unipotent local coordinates, Siegel set bounds, theta continuation, filtration
limits and commuting sl2 families, plus implications combining them.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs
import P.Siegel.E.ExponentialChartGermCounting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N
open Matrix Complex Filter Topology PureShimura2.Datum2
variable (D : Datum2)

def monoElt (R : Type) [CommRing R] (x x' : Vec2 D.n R) : Vec2 D.n R := ad D.L R x *ᵥ x'
def isAutomorphismMatrix {R : Type} [CommRing R] (g : SquareMatrix D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def movesTo (g : SquareMatrix D.n ℂ) (x y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ D.bracket2 y *ᵥ (permutationTags y - g *ᵥ permutationTags x) = permutationTags y - g *ᵥ permutationTags x
def exceptionRateNNReal (y : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev hasGraphSizeBound (n : ℕ) := Fin n → Fin n → ℂ

def BoundedFrobeniusPrime : Prop := ∀ D : Datum2, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.IsAdjointDomainShift (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : Vec2 D.n ℝ, isAutomorphismMatrix D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def domainAutomorphismProperties : Prop := ∀ D : Datum2, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → isAutomorphismMatrix D (D.e2 Z)) ∧
  (∀ (a : D.NilpotentConeData) z z', D.e2 (a.coordVal (z + z')) = D.e2 (a.coordVal z) * D.e2 (a.coordVal z')) ∧ ∀ x ∈ D.X, isAutomorphismMatrix D (exceptionRateNNReal D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : SquareMatrix D.n ℝ, D.PreservesPeriodFlag (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, isAutomorphismMatrix D g → movesTo D g x y →
      (∀ y', movesTo D g x y' → y' = y) ∧ (∀ g' y', isAutomorphismMatrix D g' → (movesTo D g' y y' ↔ movesTo D (g' * g) x y')) ∧
      ∀ v, D.PreservesPeriodFlag v y ↔ D.PreservesPeriodFlag (g⁻¹ * v * g) x
def AdaptedValuationEstimates : Prop := ∀ D : Datum2, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : hasGraphSizeBound D.n → Vec2 D.n ℂ, AnalyticAt ℂ Φ (1 : SquareMatrix D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : SquareMatrix D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : SquareMatrix D.n ℂ), isAutomorphismMatrix D g → ∃ y ∈ O, movesTo D g y₁ y ∧ D.co y₀ y = Φ g
def ChartAnalyticityImplication : Prop := BoundedFrobeniusPrime → domainAutomorphismProperties → AdaptedValuationEstimates
def LocalUnipotentChart : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → Vec2 D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    movesTo D (D.e2 (a.coordVal p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    movesTo D (D.e2 (a.coordVal p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → movesTo D (D.e2 (a.coordVal p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def LocalChartFromStructure : Prop := BoundedFrobeniusPrime → domainAutomorphismProperties → AdaptedValuationEstimates → LocalUnipotentChart
def boundedOrbitSet {D : Datum2} (a : D.NilpotentConeData) (B : ℝ) : Set (Vec2 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def spanCondition : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData), ∃ B, a.set ⊆ boundedOrbitSet a B
def ThetaAnalyticContinuation : Prop := ForAllThetaBases fun D M κ _ θ => ∀ a : D.NilpotentConeData, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × Vec2 D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y →
      Siegel2.NonzeroScalarProportional (Θ (fun j => Siegel2.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def DefinabilityImpliesCounting : Prop := Siegel2.Count2.GermCountingHypothesis → Siegel2.F.ModelDimensionFormula → domainAutomorphismProperties → AdaptedValuationEstimates → LocalUnipotentChart → spanCondition → ThetaAnalyticContinuation → CountingImpliesAnalyticArc

def UltrafilterLinearApprox : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure Filtration2 (W : ℤ → RationalSubspace D.n) : Prop where
  anti : Antitone W
  extremes : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  monoElt : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, monoElt D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x' = 0
structure IteratedContraction (W : ℤ → RationalSubspace D.n) (y H : Vec2 D.n ℝ) (f : ℤ →₀ Vec2 D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  inducedMap : ∀ b, ∀ x ∈ project2 (W b), monoElt D ℝ H x - (b : ℝ) • x ∈ project2 (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, monoElt D ℝ H (f b) = (b : ℝ) • f b
def LimitStructureStatement : Prop := ∀ (D : Datum2) P (c : ℝ) (𝒰 : Ultrafilter (Vec2 D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.IntegralChangeOfBasis P c y) →
  ∃ W y₁ H f, Filtration2 D W ∧ IteratedContraction D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ project2 (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def NilpotentOrbitLimitSpec : Prop := Siegel2.WeightedSlTwoNormEstimate → BoundedFrobeniusPrime → domainAutomorphismProperties → AdaptedValuationEstimates → UltrafilterLinearApprox → LimitStructureStatement
structure CommutingSlTwoFamily (y : Vec2 D.n ℝ) {ι : Type} [Fintype ι] (e : ι → Vec2 D.n ℝ) : Prop where
  stabilizer_proj_eq_of_cond_indep : ∀ i j, monoElt D ℝ (e i) (e j) = 0 ∧ (i ≠ j → monoElt D ℝ (e i) (exceptionRateNNReal D y *ᵥ e j) = 0)
  combined_hypotheses : ∀ i, monoElt D ℝ (y - ∑ j, (e j + exceptionRateNNReal D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, monoElt D ℝ (monoElt D ℝ (e i) (exceptionRateNNReal D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, exceptionRateNNReal D y *ᵥ e i) ^ 3 = 0
def LevelThreeSpecialSetSpec : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → Vec2 D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ CommutingSlTwoFamily D y e ∧ H = ∑ i, (-2 * l i) • monoElt D ℝ (e i) (exceptionRateNNReal D y *ᵥ e i)
def CompatibleSlTwoTriples : Prop := ∀ (D : Datum2) (ι : Type) [Fintype ι] (e : ι → Vec2 D.n ℝ), ∀ y ∈ D.X, CommutingSlTwoFamily D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, monoElt D ℝ ((-4 : ℝ) • monoElt D ℝ (e i) (exceptionRateNNReal D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → monoElt D ℝ (e i) x ≠ 0)
def scaledIntegralityTransitivity : Prop := ∀ (D : Datum2) (ι : Type) [Fintype ι] (e : ι → Vec2 D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, CommutingSlTwoFamily D y e →
  (∀ i, 0 < t i) → D.IsAdjointDomainShift (I • permutationTags (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • exceptionRateNNReal D y *ᵥ e i))
def top {D : Datum2} (f : ℤ →₀ Vec2 D.n ℝ) (b : ℤ) : Vec2 D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def GlobalPositivityFromOnePoint : Prop := ∀ (D : Datum2) W y H f, Filtration2 D W → IteratedContraction D W y H f → ∃ (U : ℤ → RationalSubspace D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, monoElt D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ project2 (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, monoElt D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ project2 (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ project2 (U 1), ‖Y'‖ < η → ∃ y', D.IsAdjointDomainShift (I • permutationTags (Y + Y')) y y'
def PositivityFromSlTwoFamily : Prop := domainAutomorphismProperties → LevelThreeSpecialSetSpec → CompatibleSlTwoTriples → scaledIntegralityTransitivity → GlobalPositivityFromOnePoint
def FiniteSiegelCover : Prop := BoundedFrobeniusPrime → domainAutomorphismProperties → AdaptedValuationEstimates → LimitStructureStatement → LevelThreeSpecialSetSpec → scaledIntegralityTransitivity → GlobalPositivityFromOnePoint → ∀ (D : Datum2) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.NilpotentConeData) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.IntegralChangeOfBasis P c y → ∃ a ∈ 𝒞, y ∈ boundedOrbitSet a B

def ResiduePowerLifting : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end PureShimura2.N
