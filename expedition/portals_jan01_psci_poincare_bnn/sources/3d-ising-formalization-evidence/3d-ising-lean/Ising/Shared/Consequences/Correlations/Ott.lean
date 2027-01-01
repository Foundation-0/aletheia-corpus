import Ising.Shared.Analyticity.Pressure.Main
import Ising.Shared.Analyticity.Pressure.CondBootstrap
import Ising.Shared.Analyticity.Pressure.CondRadius

/-!
# Consequences of the analyticity of the pressure: statements C7, C55, C57, C58

`ott_analyticOnNhd_reducedPressure` (`OttMain.lean`) is the analyticity of the pressure on the
whole high-temperature interval `(0, t_c)`. The four statements below were proved with that
theorem as their only hypothesis in `OttCondPhys.lean`, `OttCondRadius.lean` and
`OttCondBootstrap.lean`; here the hypothesis is discharged.
-/

open Filter Topology

namespace Ising3D

/-- **C7** (§0): `H-sing_L` implies `H-sing_phys`. -/
theorem hSingPhys_of_hSingL : HSingL → HSingPhys :=
  hSingPhys_of_hSingL_of_ott ott_analyticOnNhd_reducedPressure

/-- **C55** (Theorem E_en, "so `H-sing_L` holds"). -/
theorem hSingL_of_energyDivergence (h : EnergyDivergence) : HSingL :=
  hSingL_of_energyDivergence_of_ott ott_analyticOnNhd_reducedPressure h

/-- **C57** (§3.1, Pringsheim): if the high-temperature `t`-coefficients are eventually `≥ 0`,
then `H-sing_L` holds if and only if the radius of convergence of `p` is `t_c`. -/
theorem hSingL_iff_radius_eq_criticalT
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries) :
    HSingL ↔
      (∀ r : ℝ, 0 ≤ r → r < criticalT →
          Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n) ∧
        ∀ r : ℝ, criticalT < r →
          ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n :=
  hSingL_iff_radius_eq_criticalT_of_ott ott_analyticOnNhd_reducedPressure hpos

/-- **C58** (Theorem HB (i)): under B1 (block-energy scaling), B2 (`a ≠ 0`) and B3
(`Δ_ε < 3/2`), `(EE∞)` holds, hence `ψ'' → ∞` as `β ↑ β_c` and `H-sing_L` holds. -/
theorem bootstrap_energyDivergence (Δ a : ℝ) (hΔ : Δ < 3 / 2) (ha : a ≠ 0)
    (hB : BlockEnergyScaling Δ a) :
    EnergyDivergence ∧ Tendsto (deriv (deriv isoPressure)) (𝓝[<] criticalCoupling) atTop ∧
      HSingL :=
  bootstrap_energyDivergence_of_ott ott_analyticOnNhd_reducedPressure Δ a hΔ ha hB

end Ising3D
