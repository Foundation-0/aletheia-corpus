import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

open Complex

namespace JeffriesDiceTournaments.Ties

/-- Algebra of the change of variables `W = -i v`, `Γt(η) = iΓ(iη)`. -/
theorem integrand_algebra {K F v D w' : ℂ} {Γ : ℂ → ℂ} (n : ℕ) (hv : v ≠ 0)
    (hK : K * D = 2 / v + Γ v) (hD : D * w' = 1) (hF : F = 1 + v ^ 2) :
    I * K * F ^ n = (2 / (-I * v) + I * Γ (I * (-I * v))) * w' * (1 - (-I * v) ^ 2) ^ n := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  have h1 : I * (-I * v) = v := by linear_combination (-v) * hI
  have h2 : 1 - (-I * v) ^ 2 = 1 + v ^ 2 := by linear_combination (-(v ^ 2)) * hI
  have h3 : 2 / (-I * v) = I * (2 / v) := by
    have hIv : (-I * v) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hv
    field_simp
    linear_combination (-1) * hI
  have hD0 : D ≠ 0 := by intro h; rw [h, zero_mul] at hD; exact zero_ne_one hD
  have hKw : K = (2 / v + Γ v) * w' := by
    have : K = K * (D * w') := by rw [hD, mul_one]
    rw [this, ← mul_assoc, hK]
  rw [h1, h2, h3, hF, hKw]
  ring

end JeffriesDiceTournaments.Ties
