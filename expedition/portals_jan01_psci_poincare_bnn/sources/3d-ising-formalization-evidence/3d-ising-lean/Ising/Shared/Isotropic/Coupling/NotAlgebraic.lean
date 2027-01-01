import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.AlgebraicDescent
import Ising.Shared.Arithmetic.Integrality.AlgebraicBoundedPrimes
import Ising.Shared.DifferentialEquations.Linear.IP0Rat
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Lattice.Series.LowOrder

/-!
# The 3D Ising series `p(t)` is not algebraic (Theorem D1′ of the handoff)
-/

open scoped Polynomial

namespace Ising3D

/-- **D1′, Lemma.** If `P ∈ t ℚ⟦t⟧` has `exp P ∈ 1 + t ℤ⟦t⟧` and `P` is algebraic over `ℂ[t]`
(equivalently over `ℂ(t)`), then `P = 0`. -/
theorem eq_zero_of_isAlgebraic_of_exp_integral (P : PowerSeries ℚ)
    (hP0 : PowerSeries.constantCoeff P = 0) (E : PowerSeries ℤ)
    (hE : PowerSeries.constantCoeff E = 1)
    (h : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) E)
    (halg : IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) P)) : P = 0 := by
  obtain ⟨c, hc, hint⟩ := exists_pow_mul_coeff_int_of_isAlgebraic P
    (isAlgebraic_rat_of_isAlgebraic_complex P halg)
  exact eq_zero_of_pow_mul_coeff_mem P hP0 E hE h c hc hint

/-- **D1′.** The isotropic reduced pressure series `p(t)` of the 3D Ising model is not algebraic
over `ℂ(t)` (stated over `ℂ[t]`, which is the same thing). -/
theorem isotropicSeries_not_isAlgebraic :
    ¬ IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  intro halg
  obtain ⟨E, hE, h⟩ := exp_isotropicSeries_integral
  exact isotropicSeries_ne_zero (eq_zero_of_isAlgebraic_of_exp_integral isotropicSeries
    constantCoeff_isotropicSeries E hE h halg)

end Ising3D
