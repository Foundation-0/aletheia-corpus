import ZilberPink.Shimura.Counting.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.Shimura.SpecialSubdomains.Statements
import ZilberPink.Siegel.AxSchanuel.Defs
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Analysis₂
open Matrix Complex Filter Topology Metric
open SiegelZilberPink (Par ex)
open SiegelZilberPink.AxSchanuelOnArc (UpperHalfPlaneSet₃ kap MatrixAnalyticOnNhd entrywiseDirectionalDeriv AlgOn)

section
variable (D : LieLatticeDatum)
def zc (γ : IntegralGL₃ D.n) : SquareMatrix₁₁ D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def IsRealDomainAutomorphism (g : SquareMatrix₁₁ D.n ℝ) : Prop := N.Aut D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def kr (x : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def gram (y : CoordVector D.n ℝ) : ℝ := ‖D.canonicalAutomorphyFactor (kr D y) y‖
def Bd (k : ℕ) (f : CoordVector D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * gram D y ^ k ≤ C
def sl (γ : IntegralGL₃ D.n) (k : ℕ) (f : CoordVector D.n ℝ → ℂ) (y : CoordVector D.n ℝ) : ℂ := f (act γ y) / D.canonicalAutomorphyFactor (zc D γ) y ^ k
def VanishesAtCusps₂ (k : ℕ) (f : CoordVector D.n ℝ → ℂ) : Prop := ∀ (a : D.Cusp), ∀ x ∈ D.X, ∀ j (y : ℝ → CoordVector D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.Tr (a.zN (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.canonicalAutomorphyFactor (D.e2 (a.zN (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def Low (a : D.Cusp) (k : ℕ) (f : CoordVector D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.Tr (a.zN z) x y → ε * ‖D.canonicalAutomorphyFactor (D.e2 (a.zN z)) x‖ ^ k ≤ ‖f y‖
structure IsCuspTripotent (a : D.Cusp) (x h : CoordVector D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  tri : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  adWeightPolynomialEqZero : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => cq (cz (a.N j)))
end

def AutomorphyFactorProperties : Prop := ∀ D : LieLatticeDatum,
  (∀ g, N.Aut D g → ∀ x ∈ D.X, ∀ y, N.TrG D g x y → D.canonicalAutomorphyFactor g x ≠ 0 ∧ (∀ g', D.canonicalAutomorphyFactor (g' * g) x = D.canonicalAutomorphyFactor g' y * D.canonicalAutomorphyFactor g x) ∧
    gram D y * ‖D.canonicalAutomorphyFactor g x‖ ^ 2 = ‖D.canonicalAutomorphyFactor (kr D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, IsRealDomainAutomorphism D g → IsRealDomainAutomorphism D g⁻¹ ∧ ∀ y ∈ D.X, N.TrG D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, IsAut D.L D.y₀ γ → IsRealDomainAutomorphism D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → gram D x * gram D y < ‖D.canonicalAutomorphyFactor (kr D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < gram D y ∧ gram D y ≤ 1 ∧ ‖y‖ * gram D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * gram D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, IsRealDomainAutomorphism D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def SchwarzChartBound : Prop := ∀ (D : LieLatticeDatum) (β : ℂ → CoordVector D.n ℝ), Set.MapsTo β UpperHalfPlaneSet₃ D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) UpperHalfPlaneSet₃ → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ UpperHalfPlaneSet₃, ‖β u‖ ≤ C * kap u ^ c
def ReducedUltrafilterCuspLimit : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (CoordVector D.n ℝ)), 0 < c → D.Nor U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.ws U y₁ ∧ D.Red P c y) → ∃ (a b : D.Cusp) (x₀ h : CoordVector D.n ℝ), IsCuspTripotent b x₀ h ∧
    (∀ j, cz (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ cq (cz (a.N j)) = cq (cz (a.N j))) ∧ a.K ⊆ D.ws U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.ws U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.Tr (a.zN fun j => I * t j) x y
def WeaklySpecialSlice : Prop := ∀ (D : LieLatticeDatum) (a : D.Cusp) U x₀, D.Nor U x₀ → (∀ j, cz (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → CoordVector D.n ℂ),
  a.m + k = D.md U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.ws U x₀ → D.Tr (a.zN z) x y → y ∈ D.ws U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.ws U x₀] x₀, ∃ p ∈ O,
    N.TrG D (D.e2 (a.zN p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def PS : Prop := ∀ (D : LieLatticeDatum) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : SquareMatrix₁₁ D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.canonicalAutomorphyFactor g y ≠ 0) ∧ ∀ f ∈ D.mods, ∃ E : ℕ → CoordVector D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.IsAutomorphicFormOfLevel M k (E k) ∧ Bd D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.lev M => f (act γ.1 y) / D.canonicalAutomorphyFactor (g * zc D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.canonicalAutomorphyFactor g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.lev M, act γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (gram D y * gram D y₁) ^ k) atTop (𝓝 0)
def PoincareSeriesFrame : Prop := ∀ (D : LieLatticeDatum) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : CoordVector D.n ℝ → SquareMatrix₁₁ D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.mods) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.pl y) * G y * D.pl D.y₀ = 0 ∧
    ∀ γ ∈ D.lev M, G (act γ y) = D.canonicalAutomorphyFactor (zc D γ) y ^ k • (zc D γ * G y)
def SeriesHolomorphicModerateGrowth : Prop := ∀ (D : LieLatticeDatum) (ι : Type) (g : ι → SquareMatrix₁₁ D.n ℂ) (f : ι → CoordVector D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.Hol (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.canonicalAutomorphyFactor (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.canonicalAutomorphyFactor (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.canonicalAutomorphyFactor (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.canonicalAutomorphyFactor (g i) y ^ k) ∈ D.mods ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.canonicalAutomorphyFactor (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.canonicalAutomorphyFactor (g i) y ^ k‖ ≤ ε
def EisensteinSeriesAtCusp : Prop := ∀ (D : LieLatticeDatum) (b : D.Cusp) x₀ h, IsCuspTripotent b x₀ h → ∃ (g : SquareMatrix₁₁ D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.pl D.y₀ * g * D.e2 (b.zN z) = D.pl D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, IsAut D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.canonicalAutomorphyFactor (g * zc D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, IsAut D.L D.y₀ γ ∧ (φ = fun x => D.canonicalAutomorphyFactor (g * zc D γ) x.1) ∧ ‖D.canonicalAutomorphyFactor (g * zc D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def BasePointFree : Prop := ∀ (D : LieLatticeDatum) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.Nor U y₁ → ∃ 𝒞 : Set D.Cusp, 𝒞.Finite ∧
  (∀ y ∈ D.ws U y₁, D.Red P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.ws U y₁ ∧ (∀ j, cz (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.IsAutomorphicFormOfLevel M k f ∧ Low a k f
def FormAlgebraAndTranslates : Prop := ∀ D : LieLatticeDatum, (∃ 𝓜 : Subalgebra ℂ (CoordVector D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.mods) ∧ (∀ g, D.canonicalAutomorphyFactor g ∈ D.mods) ∧
  ∀ γ k f, IsAut D.L D.y₀ γ → (f ∈ D.mods → sl D γ k f ∈ D.mods) ∧ (∀ M, D.IsAutomorphicFormOfLevel M k f → D.IsAutomorphicFormOfLevel M k (sl D γ k f)) ∧
    (Bd D k f → Bd D k (sl D γ k f))
def FormsOnCuspChart : Prop := ∀ (D : LieLatticeDatum) (M : ℕ) (a : D.Cusp) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.Tr (a.zN z) x y) ∧
  ∀ k f, D.IsAutomorphicFormOfLevel M k f → ∃ Θ : (Fin a.m → ℂ) × CoordVector D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.Tr (a.zN z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.canonicalAutomorphyFactor (D.e2 (a.zN z)) x ^ k = f y) ∧
    (VanishesAtCusps₂ D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def BoundedFormIsCuspidal : Prop := ∀ (D : LieLatticeDatum) k f, 0 < k → Bd D k f → VanishesAtCusps₂ D k f

end ShimuraZilberPink.Analysis₂
