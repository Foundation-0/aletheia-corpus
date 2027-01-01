import Verification.Statements.PaperI.LowTemperatureAnalysis

noncomputable section

namespace Ising3D

/-! ## Pressure and partition function on a slit domain

The reduced function is analytic at the origin. The full pressure adds
two logarithms. Corollary 3.2 chooses their principal branches by removing
the nonpositive real axis from each coordinate.
-/

section
open scoped Polynomial

/-- The finite-volume logarithm obtained by summing the formal logarithm at the origin. -/
noncomputable def lowTX_ell (L : ℕ) (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The slit polydisc: points of the open polydisc of radius `r` with `q, u ∉ (-∞, 0]`. -/
def lowTX_slit (r : ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ lowTA_polydisc r ∧ x.1 ∈ Complex.slitPlane ∧ x.2 ∈ Complex.slitPlane}

/-- The full pressure `𝒫 = -¼ log q - ½ log u + F(q, u)` (principal branches). -/
noncomputable def lowTX_pressure (x : ℂ × ℂ) : ℂ :=
  -(1 / 4) * Complex.log x.1 - (1 / 2) * Complex.log x.2 + lowTA_F x

/-- The full partition function per site `𝒵 = exp 𝒫`. -/
noncomputable def lowTX_partitionZ (x : ℂ × ℂ) : ℂ := Complex.exp (lowTX_pressure x)

end

end Ising3D
