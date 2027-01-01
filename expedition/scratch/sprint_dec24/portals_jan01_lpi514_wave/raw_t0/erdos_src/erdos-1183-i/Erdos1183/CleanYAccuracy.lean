import Erdos1183.CleanYActive

/-!
A single first-conditioned slab letter has summably small relative
error across the dyadic groups in this epoch.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth Growth.Time
open scoped Classical
noncomputable section

variable {A J n m : ℕ}

def tolerance (J : ℕ) : ℝ := 1/(2*((lg J:ℝ)+1))

theorem tolerance_nn (J : ℕ) : 0 ≤ tolerance J := by unfold tolerance; positivity

theorem error_sum (hm : m ≤ lg J+1) : (m:ℝ)*tolerance J ≤ 1/2 := by
  unfold tolerance
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (m:ℝ) ≤ lg J+1 := by exact_mod_cast hm
  linarith only [he]

theorem Active.small_error (a : Active A J n) :
    2*charge A J ≤ tolerance J*nominal (remoteRate J) := by
  rw [charge,tolerance,nominal,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  have he : 4*((lg J:ℝ)+1) ≤ Real.exp (4*remoteRate J) :=
    (by linarith only [a.margin] : 4*((lg J:ℝ)+1) ≤ 4*remoteRate J+1).trans
      (Real.add_one_le_exp _)
  refine le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right he (Real.exp_pos (-exponent A J)).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a.ample]

variable {K : Type*} [Fintype K] [DecidableEq K] {μ : Law (K → Bool)}

theorem Active.relative (a : Active A J n) (h : Controls μ (rate_nn J) (charge A J)) (k : K) :
    Relative μ (ask k true) (nominal (remoteRate J)) (tolerance J) :=
  h.relative (tolerance_nn J) (Real.exp_pos _).le a.small a.small_error k

end
end Erdos1183.Near.Remote
