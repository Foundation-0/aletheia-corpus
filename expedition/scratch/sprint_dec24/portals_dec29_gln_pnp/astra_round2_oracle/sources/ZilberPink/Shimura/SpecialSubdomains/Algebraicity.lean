import ZilberPink.Shimura.SpecialSubdomains.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace F

def WeaklySpecialSiegelCount : Prop := ∀ (D : LieLatticeDatum) (M : ℕ) U y, 0 < M → 3 ∣ M → D.Nor U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → CoordVector D.n ℝ → ℂ), (∀ i, D.IsAutomorphicFormOfLevel M w (f i)) → (LinearIndependent ℂ fun i (x : D.ws U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.md U y
def SubdomainChartExists : Prop := ∀ (D : LieLatticeDatum) U y, D.Nor U y → ∃ (Φ : (Fin (D.md U y) → ℂ) → CoordVector D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.ws U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def DomainClosedChartContinuous : Prop := ∀ D : LieLatticeDatum, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def ProperOffBoundary : Prop := ∀ (D : LieLatticeDatum) (M : ℕ) (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ orb (D.lev M) K
def WeaklySpecialAlgebraicDependence : Prop := ForAllBases₂ fun D _ κ _ θ => ∀ U y c₀, D.Nor U y → ∀ q : Fin (D.md U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.md U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.ws U y, θ x c₀ ≠ 0 → eval (SiegelZilberPink.F.rat θ c₀ x) (aeval q R) = 0
end F

end ShimuraZilberPink
