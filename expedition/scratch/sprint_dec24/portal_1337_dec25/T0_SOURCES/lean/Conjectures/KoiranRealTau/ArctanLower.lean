import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A lower bound for the arctangent
-/

namespace KoiranRealTau

open Set

/-- `arctan x ≥ x - x³/3` for `x ≥ 0`. -/
lemma arctan_ge (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun x => Real.arctan x - x + x ^ 3 / 3
  have hd : ∀ y : ℝ, HasDerivAt f (1 / (1 + y ^ 2) - 1 + y ^ 2) y := by
    intro y
    have h := (((Real.hasDerivAt_arctan y).fun_sub (hasDerivAt_id' y)).fun_add
      ((hasDerivAt_pow 3 y).div_const 3))
    refine h.congr_deriv ?_
    norm_num
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      have : 0 < 1 + y ^ 2 := by positivity
      rw [show 1 / (1 + y ^ 2) - 1 + y ^ 2 = y ^ 4 / (1 + y ^ 2) by field_simp; ring]
      positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [f, Real.arctan_zero] at this
  linarith

end KoiranRealTau
