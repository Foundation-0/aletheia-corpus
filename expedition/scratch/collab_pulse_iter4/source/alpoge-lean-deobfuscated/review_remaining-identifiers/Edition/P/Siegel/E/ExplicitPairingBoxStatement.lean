/- Reading edition
Defines the statement that for every genus and c>0 with R0 admissible, constants c′ and η
exist with c′⁻¹ bounded by a fourth tower level and a pairing box lower bound holding.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ExplicitPairingBoxBound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ GrowthBounds.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ PairingBoxLowerBound g c c' η

end Siegel2
