import Ising.Shared.Foundations.Prelude

/-!
# The logarithmic derivative of an integral exponential is integral
-/

namespace Ising3D

/-- If `exp P = E` with `E ∈ 1 + t ℤ⟦t⟧`, then `t P' = t E' / E` has integer coefficients. -/
theorem exists_logDerivative (P : PowerSeries ℚ) (hP : PowerSeries.constantCoeff P = 0)
    (E : PowerSeries ℤ) (hE : PowerSeries.constantCoeff E = 1)
    (h : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) E) :
    ∃ a : PowerSeries ℤ, a * E = PowerSeries.X * PowerSeries.derivative E ∧
      PowerSeries.X * PowerSeries.derivative P = PowerSeries.map (Int.castRingHom ℚ) a := by
  set f : ℤ →+* ℚ := Int.castRingHom ℚ
  set W : PowerSeries ℤ := PowerSeries.invOfUnit E 1
  have hWE : E * W = 1 := PowerSeries.mul_invOfUnit E 1 (by simp [hE])
  have hmapD : PowerSeries.derivative (PowerSeries.map f E) =
      PowerSeries.map f (PowerSeries.derivative E) := by
    ext n
    simp [PowerSeries.coeff_derivative, f]
  have hchain : PowerSeries.derivative (PowerSeries.map f E) =
      PowerSeries.map f E * PowerSeries.derivative P := by
    rw [← h, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hP),
      PowerSeries.derivative_exp]
  have hmapWE : PowerSeries.map f W * PowerSeries.map f E = 1 := by
    rw [← map_mul, mul_comm, hWE, map_one]
  refine ⟨PowerSeries.X * PowerSeries.derivative E * W, ?_, ?_⟩
  · rw [mul_assoc, mul_comm W E, hWE, mul_one]
  · rw [map_mul, map_mul, PowerSeries.map_X, ← hmapD, hchain]
    linear_combination (-(PowerSeries.X * PowerSeries.derivative P)) * hmapWE

end Ising3D
