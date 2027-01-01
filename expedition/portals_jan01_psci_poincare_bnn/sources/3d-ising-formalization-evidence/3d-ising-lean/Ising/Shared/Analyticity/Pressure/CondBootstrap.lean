import Ising.Shared.Analyticity.Pressure.CondBlockEnergy
import Ising.Shared.Analyticity.Pressure.CondPhys

/-!
# Statement C58 of `Challenge_full.lean`, conditional on Ott's theorem

The first two conclusions of C58 are unconditional
(`energyDivergence_and_second_derivative_of_blockEnergyScaling`); the third, `H-sing_L`, follows
from energy divergence once the reduced physical pressure is known to be real-analytic on
`(0, t_c)` (`hSingL_of_energyDivergence_of_ott`).
-/

open Filter Topology

namespace Ising3D

/-- **C58, conditional on Ott's theorem.** If the reduced physical pressure is real-analytic on
`(0, t_c)`, then under B1 (block-energy scaling), B2 (`a ≠ 0`) and B3 (`Δ_ε < 3/2`), `(EE∞)`
holds, hence `ψ'' → ∞` as `β ↑ β_c` and `H-sing_L` holds. The statement C58 of
`Challenge_full.lean` is this theorem with the hypothesis `hOtt` discharged. -/
theorem bootstrap_energyDivergence_of_ott
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (Δ a : ℝ) (hΔ : Δ < 3 / 2) (ha : a ≠ 0) (hB : BlockEnergyScaling Δ a) :
    EnergyDivergence ∧ Tendsto (deriv (deriv isoPressure)) (𝓝[<] criticalCoupling) atTop ∧
      HSingL :=
  have h := energyDivergence_of_blockEnergyScaling Δ a hΔ ha hB
  ⟨h, second_derivative_diverges_of_energyDivergence h, hSingL_of_energyDivergence_of_ott hOtt h⟩

end Ising3D
