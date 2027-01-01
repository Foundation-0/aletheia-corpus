import Erdos1183.GrowthInputs

/-! The product of all the hidden radices through band i. This is
an upper estimate for the loss in the other direction. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

theorem negligible (k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, cost i*(i+1) ≤ 2^(i/k) := by
  filter_upwards [cost_log_small (2*k) 0,lg_large.eventually (pow_small (2*k) 1),
    eventually_gt_atTop 0] with i h hh hi
  rw [pow_one] at hh
  have hu := hh.trans (lg_lo hi)
  refine (Nat.mul_le_mul_left _ (show i+1 ≤ 2^(lg i+1) from lg_hi i)).trans ?_
  rw [cost,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  linarith only [h,hu]

theorem sublinear (c k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, c*(i+1) ≤ 2^(i/k) := by
  filter_upwards [lg_large.eventually (pow_small ((c+1)*k) 1),
    eventually_gt_atTop 0] with i h hi
  rw [pow_one] at h
  have he := h.trans (lg_lo hi)
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le (show i+1 ≤ 2^(lg i+1) from lg_hi i)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  linarith only [he,Nat.zero_le (c*k*lg i)]

namespace Kit
variable {H : ℕ} (v : Kit H)

theorem product_bits (i : ℕ) : Bits (∏ j ∈ range (i+1), v.book.P j) (cost i*(i+1)) := by
  have hh : ∀ j ∈ range (i+1), Bits (v.book.P j) (cost i) :=
    fun j hj => (v.radix_cost j).mono (cost_mono (Nat.le_of_lt_succ (mem_range.mp hj)))
  simpa only [card_range] using Bits.uniform hh

theorem hidden_small (k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, Bits (∏ j ∈ range (i+1), v.book.P j) (2^(i/k)) := by
  filter_upwards [negligible k hk] with i h
  exact (v.product_bits i).mono h
end Kit
end Design
end
end Erdos1183.Growth
