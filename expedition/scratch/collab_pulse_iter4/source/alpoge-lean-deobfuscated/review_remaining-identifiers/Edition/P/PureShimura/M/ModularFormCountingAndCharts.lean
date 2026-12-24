/- Reading edition
States polynomial bounds on numbers of independent automorphic forms on strata, closedness
and continuity of the domain chart, and algebraic dependence of theta quotients on strata.
-/

import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace F

def IndependentFormCountBound : Prop := ∀ (D : Datum2) (M : ℕ) U y, 0 < M → 3 ∣ M → D.TorsionMatrixCompatibility U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm M w (f i)) → (LinearIndependent ℂ fun i (x : D.subspaceSlice U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.hFinMod U y
def PeriodCoordinateTopology : Prop := ∀ (D : Datum2) U y, D.TorsionMatrixCompatibility U y → ∃ (Φ : (Fin (D.hFinMod U y) → ℂ) → Vec2 D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.subspaceSlice U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def DomainClosedChartContinuous : Prop := ∀ D : Datum2, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def ChainPropagationBound : Prop := ∀ (D : Datum2) (M : ℕ) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ orbitSet (D.level2 M) K
def ThetaQuotientDependence : Prop := ForAllThetaBases fun D _ κ _ θ => ∀ U y c₀, D.TorsionMatrixCompatibility U y → ∀ q : Fin (D.hFinMod U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.hFinMod U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.subspaceSlice U y, θ x c₀ ≠ 0 → eval (Siegel2.F.embed2 θ c₀ x) (aeval q R) = 0
end F

end PureShimura2
