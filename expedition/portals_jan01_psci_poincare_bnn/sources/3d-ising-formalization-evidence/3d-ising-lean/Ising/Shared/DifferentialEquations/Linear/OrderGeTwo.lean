import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.DifferentialEquations.Linear.AnnihilatorKillsConstants
import Ising.Shared.Lattice.Series.LowOrder

/-!
# No differential operator of order at most one annihilates the 3D Ising series `p(t)`
-/

open scoped Polynomial

namespace Ising3D

/-- No nonzero operator `a_0(t) + a_1(t) d/dt` with polynomial coefficients annihilates the
isotropic 3D Ising series `p`: every annihilating operator of `p` has order at least `2`. In
particular `p` is not rational and not hyperexponential. -/
theorem isotropicSeries_no_annihilator_of_order_le_one (a : ℕ →₀ ℂ[X]) (ha : a ≠ 0)
    (hord : ∀ i, 2 ≤ i → a i = 0) :
    (a.sum fun i c ↦
      c • iterDeriv i (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) ≠ 0 := by
  intro hsum
  have h0 : a 0 = 0 := isotropicSeries_annihilator_coeff_zero a hsum
  have hsingle : a = Finsupp.single 1 (a 1) := by
    ext i
    rcases i with _ | _ | i
    · simp [h0]
    · simp
    · rw [hord (i + 2) (by omega), Finsupp.single_eq_of_ne (by omega)]
  have h1 : a 1 ≠ 0 := by
    intro h
    apply ha
    rw [hsingle, h, Finsupp.single_zero]
  rw [hsingle, Finsupp.sum_single_index (by simp), Algebra.smul_def] at hsum
  have hd : PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = 0 := by
    have hne : algebraMap ℂ[X] (PowerSeries ℂ) (a 1) ≠ 0 := by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
      simpa using h1
    simpa [iterDeriv, hne] using hsum
  have hc := congrArg (PowerSeries.coeff 1) hd
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, coeff_two_isotropicSeries] at hc
  norm_num at hc

end Ising3D
