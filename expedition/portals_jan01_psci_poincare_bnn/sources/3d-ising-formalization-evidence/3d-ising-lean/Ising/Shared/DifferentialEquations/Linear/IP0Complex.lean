import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.DifferentialEquations.Linear.IP0Rat
import Ising.Shared.Arithmetic.Integrality.FunctionalDescent

/-!
# IP-0 with complex coefficients
-/

open scoped Polynomial

namespace Ising3D

/-- **IP-0 over `ℂ`.** Let `0 ≠ P ∈ t ℚ⟦t⟧` with `exp P ∈ 1 + t ℤ⟦t⟧`. If a linear differential
operator `Σ_i a_i(t) (d/dt)^i` with coefficients in `ℂ[t]` annihilates `P`, then `a_0 = 0`. -/
theorem annihilator_coeff_zero_complex (P : PowerSeries ℚ)
    (hP0 : PowerSeries.constantCoeff P = 0) (hP : P ≠ 0) (E : PowerSeries ℤ)
    (hE : PowerSeries.constantCoeff E = 1)
    (h : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) E)
    (a : ℕ →₀ ℂ[X])
    (ha : (a.sum fun i c ↦ c • iterDeriv i (PowerSeries.map (algebraMap ℚ ℂ) P)) = 0) :
    a 0 = 0 := by
  refine eq_zero_of_forall_polyFunctional (a 0) fun lam ↦ ?_
  obtain ⟨q, hq, hqP⟩ := functional_descent lam P a ha
  rw [← hq]
  exact annihilator_coeff_zero_rat P hP0 hP E hE h q hqP

end Ising3D
