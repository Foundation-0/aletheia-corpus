/- Reading edition
Defines propositions asserting reduction of theta-large points into a bounded fundamental
region, Hodge metric comparisons on half discs, and polynomial lattice index bounds for
perfect normal subalgebras.
-/

import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def growthProp : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ siegelProof g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g ≤ ‖ratIndicator M T τ‖ → ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ) ∧
    imaginaryTrace (act2 γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |hcLe2 (act2 γ.1 τ) i j| ≤ C * (1 + Y)
def HodgeMetricDiscComparison : Prop := ∀ g (τ : ℂ → CoordinateFamily g), IsHolomorphicAtIdentity (partitionEntropy τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegelProof g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • extendModuli (τ 0) - extendModuli (τ t)).PosSemidef ∧ ((3 : ℝ) • extendModuli (τ t) - extendModuli (τ 0)).PosSemidef
def LatticeIndexBound : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, TorsionMatrixCompatibility 𝔥 τ → TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, PrimePowerOrbitLocalSpec (𝔫 : Set (MatrixFamily g ℚ)) N'

end Siegel2
