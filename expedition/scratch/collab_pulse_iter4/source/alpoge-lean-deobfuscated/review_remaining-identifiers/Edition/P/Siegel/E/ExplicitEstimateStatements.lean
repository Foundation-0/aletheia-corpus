/- Reading edition
States explicit versions of the weighted inverse estimate, coordinate bound, reduced
metric bounds and integer trace bound, each with constants controlled by a tower function
of the rank.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ExplicitWeightedInverseBound : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ GrowthBounds.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), LaurentPoly c Q χ → Q.PosDef ∧ LaurentPoly c' Q⁻¹ fun i => (χ i)⁻¹
def ExplicitWeightedCoordinateBound : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ GrowthBounds.E 2 R₀ ∧

  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), LaurentPoly c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def ExplicitReducedMetricBounds : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ GrowthBounds.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : CoordinateFamily g, IsReduced3 c τ →
  LaurentPoly c' (extendModuli τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(hcLe2 τ + empty2 (τ.map im)) i j| ≤ 1
def ExplicitIntegerTraceBound : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ GrowthBounds.E 5 R₀ ∧

  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), LaurentPoly c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((intMatrixToReal2 A)ᵀ * Q * intMatrixToReal2 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (intMatrixToReal2 A)ᵀ * Q ∈ Submodule.span ℝ (intMatrixToReal2 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end Siegel2
