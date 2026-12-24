/- Reading edition
States that for a perfect compatible subalgebra normalized by a larger one, a lattice
index bound for the larger algebra yields a polynomially controlled bound for the smaller.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def DerivedSubalgebraIndexBound : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, TorsionMatrixCompatibility 𝔥 τ → TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, PrimePowerOrbitLocalSpec (𝔫 : Set (MatrixFamily g ℚ)) N'

end Siegel2
