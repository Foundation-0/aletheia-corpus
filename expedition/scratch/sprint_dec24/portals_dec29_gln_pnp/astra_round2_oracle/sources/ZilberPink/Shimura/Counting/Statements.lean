import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.N
open Matrix Complex Filter Topology ShimuraZilberPink.LieLatticeDatum
variable (D : LieLatticeDatum)

def br (R : Type) [CommRing R] (x x' : CoordVector D.n R) : CoordVector D.n R := ad D.L R x *ᵥ x'
def Aut {R : Type} [CommRing R] (g : SquareMatrix₁₁ D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def TrG (g : SquareMatrix₁₁ D.n ℂ) (x y : CoordVector D.n ℝ) : Prop := y ∈ D.X ∧ D.pl y *ᵥ (cc y - g *ᵥ cc x) = cc y - g *ᵥ cc x
def th (y : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev Fn (n : ℕ) := Fin n → Fin n → ℂ

def ChartAndRealFlows : Prop := ∀ D : LieLatticeDatum, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.Tr (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : CoordVector D.n ℝ, Aut D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def ExponentialAutomorphisms : Prop := ∀ D : LieLatticeDatum, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → Aut D (D.e2 Z)) ∧
  (∀ (a : D.Cusp) z z', D.e2 (a.zN (z + z')) = D.e2 (a.zN z) * D.e2 (a.zN z')) ∧ ∀ x ∈ D.X, Aut D (th D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : SquareMatrix₁₁ D.n ℝ, D.Keeps (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, Aut D g → TrG D g x y →
      (∀ y', TrG D g x y' → y' = y) ∧ (∀ g' y', Aut D g' → (TrG D g' y y' ↔ TrG D (g' * g) x y')) ∧
      ∀ v, D.Keeps v y ↔ D.Keeps (g⁻¹ * v * g) x
def AnalyticOrbitMap : Prop := ∀ D : LieLatticeDatum, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : Fn D.n → CoordVector D.n ℂ, AnalyticAt ℂ Φ (1 : SquareMatrix₁₁ D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : SquareMatrix₁₁ D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : SquareMatrix₁₁ D.n ℂ), Aut D g → ∃ y ∈ O, TrG D g y₁ y ∧ D.co y₀ y = Φ g
def OrbitImplication : Prop := ChartAndRealFlows → ExponentialAutomorphisms → AnalyticOrbitMap
def CuspSlice : Prop := ∀ (D : LieLatticeDatum) (a : D.Cusp), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → CoordVector D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    TrG D (D.e2 (a.zN p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    TrG D (D.e2 (a.zN p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → TrG D (D.e2 (a.zN p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def CuspSliceImplication : Prop := ChartAndRealFlows → ExponentialAutomorphisms → AnalyticOrbitMap → CuspSlice
def boundedCuspSet {D : LieLatticeDatum} (a : D.Cusp) (B : ℝ) : Set (CoordVector D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.Tr (a.zN fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def CuspSetBounded : Prop := ∀ (D : LieLatticeDatum) (a : D.Cusp), ∃ B, a.set ⊆ boundedCuspSet a B
def CuspExtensionWithMargin : Prop := ForAllBases₂ fun D M κ _ θ => ∀ a : D.Cusp, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × CoordVector D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.Tr (a.zN z) x y →
      SiegelZilberPink.Par (Θ (fun j => SiegelZilberPink.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def CountImplication : Prop := SiegelZilberPink.Count.ChartCountUniform → SiegelZilberPink.F.KrullDimensionRank → ExponentialAutomorphisms → AnalyticOrbitMap → CuspSlice → CuspSetBounded → CuspExtensionWithMargin → CuspPointCounting

def UltrafilterIntegerWeights : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure Fil (W : ℤ → RationalSubspace₃ D.n) : Prop where
  anti : Antitone W
  ends : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  br : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, br D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x' = 0
structure Spl (W : ℤ → RationalSubspace₃ D.n) (y H : CoordVector D.n ℝ) (f : ℤ →₀ CoordVector D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  gr : ∀ b, ∀ x ∈ rs (W b), br D ℝ H x - (b : ℝ) • x ∈ rs (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, br D ℝ H (f b) = (b : ℝ) • f b
def SiegelFormAlongUltrafilter : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ) (𝒰 : Ultrafilter (CoordVector D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.Red P c y) →
  ∃ W y₁ H f, Fil D W ∧ Spl D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ rs (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def CompactnessImplication : Prop := SiegelZilberPink.S1 → ChartAndRealFlows → ExponentialAutomorphisms → AnalyticOrbitMap → UltrafilterIntegerWeights → SiegelFormAlongUltrafilter
structure Orth (y : CoordVector D.n ℝ) {ι : Type} [Fintype ι] (e : ι → CoordVector D.n ℝ) : Prop where
  bracketCommuteTheta : ∀ i j, br D ℝ (e i) (e j) = 0 ∧ (i ≠ j → br D ℝ (e i) (th D y *ᵥ e j) = 0)
  rest : ∀ i, br D ℝ (y - ∑ j, (e j + th D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, br D ℝ (br D ℝ (e i) (th D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, th D y *ᵥ e i) ^ 3 = 0
def SpectralDecomposition₂ : Prop := ∀ D : LieLatticeDatum, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → CoordVector D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ Orth D y e ∧ H = ∑ i, (-2 * l i) • br D ℝ (e i) (th D y *ᵥ e i)
def SL2 : Prop := ∀ (D : LieLatticeDatum) (ι : Type) [Fintype ι] (e : ι → CoordVector D.n ℝ), ∀ y ∈ D.X, Orth D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, br D ℝ ((-4 : ℝ) • br D ℝ (e i) (th D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → br D ℝ (e i) x ≠ 0)
def TraceOfOrthogonalFamily : Prop := ∀ (D : LieLatticeDatum) (ι : Type) [Fintype ι] (e : ι → CoordVector D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, Orth D y e →
  (∀ i, 0 < t i) → D.Tr (I • cc (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • th D y *ᵥ e i))
def top {D : LieLatticeDatum} (f : ℤ →₀ CoordVector D.n ℝ) (b : ℤ) : CoordVector D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def PositiveAbelianIdealMembers : Prop := ∀ (D : LieLatticeDatum) W y H f, Fil D W → Spl D W y H f → ∃ (U : ℤ → RationalSubspace₃ D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, br D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ rs (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, br D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ rs (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ rs (U 1), ‖Y'‖ < η → ∃ y', D.Tr (I • cc (Y + Y')) y y'
def OrbitGeneralPositionOfParts : Prop := ExponentialAutomorphisms → SpectralDecomposition₂ → SL2 → TraceOfOrthogonalFamily → PositiveAbelianIdealMembers
def SiegelCuspCoverImplication : Prop := ChartAndRealFlows → ExponentialAutomorphisms → AnalyticOrbitMap → SiegelFormAlongUltrafilter → SpectralDecomposition₂ → TraceOfOrthogonalFamily → PositiveAbelianIdealMembers → ∀ (D : LieLatticeDatum) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.Cusp) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.Red P c y → ∃ a ∈ 𝒞, y ∈ boundedCuspSet a B

def RemovableSingularities : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end ShimuraZilberPink.N
