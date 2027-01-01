import Ising.Shared.Foundations.PressureSeries

/-!
# The equal-transverse germ and its rays: definitions

Verbatim from `Challenge_full.lean`.
-/

open scoped PowerSeries Polynomial

namespace Ising3D

noncomputable section

/-- The equal-transverse germ `F(q, u) = f(q, u, u)`; variable `0` is `q`, variable `1` is `u`. -/
def equalTransverse : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.rename ![0, 1, 1] htFreeEnergy

/-- The ray series `G(q, c) = F(q, c q) ∈ ℂ[[q]]`. -/
def raySeries (c : ℂ) : ℂ⟦X⟧ :=
  MvPowerSeries.subst (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧)
    equalTransverse

end

end Ising3D
