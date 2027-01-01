import Verification.Statements.Prelude

noncomputable section

namespace Ising3D

/-! ## Rational functions regular at a point

At a potential pole, check membership in `regAt ζ` before interpreting
`ratEval ζ`. In A.1 the factor `1 − qʳ` cancels the simple pole.
-/

section
open scoped Polynomial

/-- The value at `z` of a rational function in `q` (a junk value if `z` is a pole). -/
noncomputable def ratEval (z : ℂ) (f : RatFunc ℚ) : ℂ := RatFunc.eval (algebraMap ℚ ℂ) z f

/-- The rational functions in `q` that are regular at `z`: the reduced denominator does not
vanish at `z`. -/
noncomputable def regAt (z : ℂ) : Subring (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ ℂ) z f.denom ≠ 0}
  mul_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_add_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  zero_mem' := by simp
  neg_mem' := by
    intro f hf h
    have hneg : -f = RatFunc.C (-1) * f := by simp
    rw [hneg] at h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd (RatFunc.C (-1)) f) h
    rw [RatFunc.denom_C, one_mul] at this
    exact hf this

end

end Ising3D
