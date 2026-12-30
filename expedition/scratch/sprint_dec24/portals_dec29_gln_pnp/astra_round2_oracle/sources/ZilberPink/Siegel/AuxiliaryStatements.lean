import ZilberPink.Siegel.SiegelMethodStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ThetaNullSizeBound : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ siegel g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖thetaNull₂ M τ‖ ^ 4 ^ g ≤ ‖chi M T τ‖ → ∃ γ : Sp g, Reduced c (act γ.1 τ) ∧
    trIm (act γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |cx (act γ.1 τ) i j| ≤ C * (1 + Y)
def SiegelHarnackInequality : Prop := ∀ g (τ : ℂ → Pt g), Hol (ent τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegel g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • qf (τ 0) - qf (τ t)).PosSemidef ∧ ((3 : ℝ) • qf (τ t) - qf (τ 0)).PosSemidef
def IdealDenominatorBound : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, Nor 𝔥 τ → Nor 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  Den (𝔥 : Set (Mat g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, Den (𝔫 : Set (Mat g ℚ)) N'

end SiegelZilberPink
