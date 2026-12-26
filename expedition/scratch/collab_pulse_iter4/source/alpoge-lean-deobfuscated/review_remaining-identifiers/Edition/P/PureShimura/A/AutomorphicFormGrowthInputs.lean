/- Reading edition
States analytic inputs on automorphic forms over a period domain. They cover growth
factors, cusp approach by ultrafilters, local slices, Poincaré series convergence, Fourier
expansions near cusps and vanishing of bounded forms.
-/

import P.PureShimura.P.PeriodDomainChartSpecifications
import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.Siegel.S.SiegelUniformizationSetup
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt
open Matrix Complex Filter Topology Metric
open Siegel2 (NonzeroScalarProportional ex)
open Siegel2.AnalyticUniformization (upperHalf ackermannBound2 matrixAnalyticOn hNoPrimeFactor isAlgebraicOver)

section
variable (D : Datum2)
def domainActionMatrix (γ : IntGL D.n) : SquareMatrix D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def hasFamilySizeWithAdvice (g : SquareMatrix D.n ℝ) : Prop := N.isAutomorphismMatrix D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def tensor2 (x : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def blockMinGram (y : Vec2 D.n ℝ) : ℝ := ‖D.idx5 (tensor2 D y) y‖
def Control (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * blockMinGram D y ^ k ≤ C
def certificateBoxes (γ : IntGL D.n) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℂ := f (act2 γ y) / D.idx5 (domainActionMatrix D γ) y ^ k
def BoundedEquationFamily (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := ∀ (a : D.NilpotentConeData), ∀ x ∈ D.X, ∀ j (y : ℝ → Vec2 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.IsAdjointDomainShift (a.coordVal (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.idx5 (D.e2 (a.coordVal (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def ActiveKeysBounded (a : D.NilpotentConeData) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y → ε * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ k ≤ ‖f y‖
structure CuspDirectionData (a : D.NilpotentConeData) (x h : Vec2 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  degree_blockSum_ge : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  binaryValuation : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => countable_algebraicClosure_rat (matrixCentralizer (a.N j)))
end

def ProjectiveThetaImageInvariance : Prop := ∀ D : Datum2,
  (∀ g, N.isAutomorphismMatrix D g → ∀ x ∈ D.X, ∀ y, N.movesTo D g x y → D.idx5 g x ≠ 0 ∧ (∀ g', D.idx5 (g' * g) x = D.idx5 g' y * D.idx5 g x) ∧
    blockMinGram D y * ‖D.idx5 g x‖ ^ 2 = ‖D.idx5 (tensor2 D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, hasFamilySizeWithAdvice D g → hasFamilySizeWithAdvice D g⁻¹ ∧ ∀ y ∈ D.X, N.movesTo D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, IsAut2 D.L D.y₀ γ → hasFamilySizeWithAdvice D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → blockMinGram D x * blockMinGram D y < ‖D.idx5 (tensor2 D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < blockMinGram D y ∧ blockMinGram D y ≤ 1 ∧ ‖y‖ * blockMinGram D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * blockMinGram D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, hasFamilySizeWithAdvice D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def polynomialGrowthOfAnalyticDiscs : Prop := ∀ (D : Datum2) (β : ℂ → Vec2 D.n ℝ), Set.MapsTo β upperHalf D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) upperHalf → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ upperHalf, ‖β u‖ ≤ C * ackermannBound2 u ^ c
def ultrafilterCuspApproach : Prop := ∀ (D : Datum2) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (Vec2 D.n ℝ)), 0 < c → D.TorsionMatrixCompatibility U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.subspaceSlice U y₁ ∧ D.IntegralChangeOfBasis P c y) → ∃ (a b : D.NilpotentConeData) (x₀ h : Vec2 D.n ℝ), CuspDirectionData b x₀ h ∧
    (∀ j, matrixCentralizer (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ countable_algebraicClosure_rat (matrixCentralizer (a.N j)) = countable_algebraicClosure_rat (matrixCentralizer (a.N j))) ∧ a.K ⊆ D.subspaceSlice U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.subspaceSlice U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y
def localSliceParametrization : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData) U x₀, D.TorsionMatrixCompatibility U x₀ → (∀ j, matrixCentralizer (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → Vec2 D.n ℂ),
  a.m + k = D.hFinMod U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.subspaceSlice U x₀ → D.IsAdjointDomainShift (a.coordVal z) x y → y ∈ D.subspaceSlice U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.subspaceSlice U x₀] x₀, ∃ p ∈ O,
    N.movesTo D (D.e2 (a.coordVal p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def HasPermutationExpansion : Prop := ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : SquareMatrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.idx5 g y ≠ 0) ∧ ∀ f ∈ D.polynomialGrowthFunctions, ∃ E : ℕ → Vec2 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.IsAutomorphicForm M k (E k) ∧ Control D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.level2 M => f (act2 γ.1 y) / D.idx5 (g * domainActionMatrix D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.idx5 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.level2 M, act2 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (blockMinGram D y * blockMinGram D y₁) ^ k) atTop (𝓝 0)
def existsEquivariantMatrixForm : Prop := ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : Vec2 D.n ℝ → SquareMatrix D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.polynomialGrowthFunctions) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.bracket2 y) * G y * D.bracket2 D.y₀ = 0 ∧
    ∀ γ ∈ D.level2 M, G (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • (domainActionMatrix D γ * G y)
def poincareSeriesConvergence : Prop := ∀ (D : Datum2) (ι : Type) (g : ι → SquareMatrix D.n ℂ) (f : ι → Vec2 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.IsHolomorphicAtIdentity (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.idx5 (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.idx5 (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.idx5 (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.idx5 (g i) y ^ k) ∈ D.polynomialGrowthFunctions ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.idx5 (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.idx5 (g i) y ^ k‖ ≤ ε
def cuspFactorCountingBound : Prop := ∀ (D : Datum2) (b : D.NilpotentConeData) x₀ h, CuspDirectionData b x₀ h → ∃ (g : SquareMatrix D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.bracket2 D.y₀ * g * D.e2 (b.coordVal z) = D.bracket2 D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, IsAut2 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.idx5 (g * domainActionMatrix D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, IsAut2 D.L D.y₀ γ ∧ (φ = fun x => D.idx5 (g * domainActionMatrix D γ) x.1) ∧ ‖D.idx5 (g * domainActionMatrix D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def finiteCover : Prop := ∀ (D : Datum2) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.TorsionMatrixCompatibility U y₁ → ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧
  (∀ y ∈ D.subspaceSlice U y₁, D.IntegralChangeOfBasis P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.subspaceSlice U y₁ ∧ (∀ j, matrixCentralizer (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.IsAutomorphicForm M k f ∧ ActiveKeysBounded a k f
def automorphicFormsClosure : Prop := ∀ D : Datum2, (∃ 𝓜 : Subalgebra ℂ (Vec2 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.polynomialGrowthFunctions) ∧ (∀ g, D.idx5 g ∈ D.polynomialGrowthFunctions) ∧
  ∀ γ k f, IsAut2 D.L D.y₀ γ → (f ∈ D.polynomialGrowthFunctions → certificateBoxes D γ k f ∈ D.polynomialGrowthFunctions) ∧ (∀ M, D.IsAutomorphicForm M k f → D.IsAutomorphicForm M k (certificateBoxes D γ k f)) ∧
    (Control D k f → Control D k (certificateBoxes D γ k f))
def SideFactorFamily : Prop := ∀ (D : Datum2) (M : ℕ) (a : D.NilpotentConeData) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.IsAdjointDomainShift (a.coordVal z) x y) ∧
  ∀ k f, D.IsAutomorphicForm M k f → ∃ Θ : (Fin a.m → ℂ) × Vec2 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.idx5 (D.e2 (a.coordVal z)) x ^ k = f y) ∧
    (BoundedEquationFamily D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def boundedFormsVanishAtCusps : Prop := ∀ (D : Datum2) k f, 0 < k → Control D k f → BoundedEquationFamily D k f

end PureShimura2.EntrywiseAnalyticAt
