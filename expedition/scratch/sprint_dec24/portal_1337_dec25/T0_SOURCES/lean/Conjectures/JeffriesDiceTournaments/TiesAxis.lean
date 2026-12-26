import Conjectures.JeffriesDiceTournaments.TiesPole
import Conjectures.JeffriesDiceTournaments.TiesTail
import Conjectures.JeffriesDiceTournaments.TiesCoord
import Mathlib.Tactic

open Complex

namespace JeffriesDiceTournaments.Ties

/-- On the imaginary axis the kernel is the cotangent: `i * coth (iθ/2) = cot (θ/2)`. -/
theorem I_mul_Kc (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    I * Kc ((θ : ℂ) * I) = ((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast h
  have e : Complex.exp ((θ:ℂ) * I) = Complex.exp ((θ/2 : ℝ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set h1 := Complex.exp (((θ/2 : ℝ):ℂ) * I) with hh1
  have hc : h1 = (Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * I := by
    rw [hh1, Complex.exp_mul_I]; norm_cast
  have hh1ne : h1 ≠ 0 := Complex.exp_ne_zero _
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hpy : (Real.sin (θ/2) : ℂ) ^ 2 + (Real.cos (θ/2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ/2)
  have hsq : h1 ^ 2 + 1 = 2 * h1 * (Real.cos (θ/2) : ℂ) := by
    rw [hc]; linear_combination (Real.sin (θ/2) : ℂ) ^ 2 * hI - hpy
  have hsq2 : h1 ^ 2 - 1 = 2 * h1 * ((Real.sin (θ/2) : ℂ) * I) := by
    rw [hc]; linear_combination (-(Real.sin (θ/2) : ℂ) ^ 2) * hI + hpy
  unfold Kc
  rw [e, hsq, hsq2]
  have hI0 : I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp

/-- `phi` is the centered moment generating function on the imaginary axis. -/
theorem phi_eq_Fcx (S : Finset ℤ) (p : ℤ → ℝ) (θ : ℝ) :
    phi S p θ = Fcx S p 0 ((θ : ℂ) * I) := by
  unfold phi Fcx
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1; congr 1; push_cast; ring

end JeffriesDiceTournaments.Ties
