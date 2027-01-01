import Erdos1183.PriceBounds
import Erdos1183.PriceExp

/-! Convert the three actual bit caps to probability costs. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule


theorem priced : ∀ᶠ i in atTop, Priced i := priced_of root_price

theorem cast_div_le (h : 0 < k) : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/k := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr h)]
  exact_mod_cast Nat.div_mul_le_self n k

namespace Priced
variable (v : Priced i)
include v

theorem tail : 2*saving i ≤ 3*bits i := by
  have he : (256:ℝ) ≤ (i:ℝ)^8 := by
    exact_mod_cast (show 256 ≤ i^8 from (le_trans (by decide) v.big).trans
      (Nat.le_self_pow (by decide) _))
  have hR : (budget i:ℝ) ≤ 128*bits i := by exact_mod_cast v.room_nat
  unfold saving
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (budget i)) (by norm_num) he
  linarith only [h,hR,Nat.cast_nonneg (α := ℝ) (bits i)]

theorem coarse (h : Bits n (8*budget i*i)) :
    (n:ℝ) ≤ Real.exp (coarseLoss (budget i) i - saving i) := by
  apply bit_exp h
  push_cast
  exact charge_coarse _ _ (by exact_mod_cast v.big) (by positivity)

theorem fine (h : Bits n (3*tiny i)) :
    (n:ℝ) ≤ Real.exp (fineLoss (budget i) i - saving i) := by
  apply bit_exp h
  have hi := v.pos
  have he := cast_div_le (n := budget i) (by positivity : 0 < i^8)
  rw [Nat.cast_pow] at he
  push_cast
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans
    (charge_fine _ _ (by exact_mod_cast (show 2 ≤ i from le_trans (by decide) v.big)) (by positivity))

theorem extra_exp (h : Bits n (7*trim i)) :
    (n:ℝ) ≤ Real.exp (extraLoss (budget i) i - saving i) := by
  apply bit_exp h
  have he := cast_div_le (n := budget i) (live_pos i)
  push_cast
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 7)).trans ?_
  apply charge_extra _ _ _ _ (Nat.cast_nonneg _) (root4_pos _) (Nat.cast_pos.mpr v.pos)
  · exact_mod_cast v.root
  · exact_mod_cast (live_self v.pos).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
end Priced
end
end Erdos1183.Growth
