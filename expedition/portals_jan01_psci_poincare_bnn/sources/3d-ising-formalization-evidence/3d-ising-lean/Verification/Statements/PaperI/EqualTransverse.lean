import Verification.Statements.PaperI.PressureSeries

noncomputable section

namespace Ising3D

/-! ## Equal transverse couplings

Identifying `u` with `v` leaves two variables. The coefficient of `uⁿ` then
collects all original terms with transverse exponents adding up to `n`.
-/

section
open scoped PowerSeries Polynomial
noncomputable section

/-- The equal-transverse germ `F(q, u) = f(q, u, u)`; variable `0` is `q`, variable `1` is `u`. -/
def equalTransverse : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.rename ![0, 1, 1] htFreeEnergy

end

end

end Ising3D
