import Ising.Shared.Foundations.PressureSeries

/-!
# The pressure as a power series in `x = tanh K`: formal objects for the `K`-variable theorem

`κ = artanh x`, the derivation `θ = (1 - x²) d/dx = d/dK`, the pressure series
`Y₀ = ψ - ln 2 = -(3/2) log(1 - x²) + p(x²)` and the energy series `E₀ = θ Y₀`.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

/-- `κ = artanh x = Σ_{k odd} x^k / k`: the coupling `K` as a power series in `x = tanh K`. -/
def artanhSeries : PowerSeries ℚ := PowerSeries.mk fun k ↦ if Odd k then (1 : ℚ) / k else 0

/-- `θ = (1 - x²) d/dx`: the derivation `d/dK` in the variable `x = tanh K`. -/
def thetaOp {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  (1 - PowerSeries.X ^ 2) * PowerSeries.derivative f

/-- `Y₀(x) = -(3/2) log(1 - x²) + p(x²)`, i.e. `ψ - ln 2` as a power series in `x = tanh K`: the
coefficient of `x^{2n}` is `3/(2n) + aₙ`. -/
def pressureSeriesX : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦
    if Even N then 3 / (N : ℚ) + PowerSeries.coeff (N / 2) isotropicSeries else 0

/-- `E₀ = θ Y₀`: the energy `dψ/dK` as a power series in `x = tanh K`. -/
def energySeriesX : PowerSeries ℚ := thetaOp pressureSeriesX

/-- A rational power series has bounded denominators: a positive integer multiple of it has
integer coefficients. -/
def HasBoundedDenoms (f : PowerSeries ℚ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, ∃ z : ℤ, (D : ℚ) * PowerSeries.coeff k f = z

/-- `κ` with complex coefficients. -/
def artanhSeriesC : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) artanhSeries

/-- `Ψ = ln 2 + Y₀` with complex coefficients: the pressure `ψ` as a power series in
`x = tanh K`. -/
def pressureSeriesC : PowerSeries ℂ :=
  PowerSeries.C (Real.log 2 : ℂ) + PowerSeries.map (algebraMap ℚ ℂ) pressureSeriesX

end Ising3D
