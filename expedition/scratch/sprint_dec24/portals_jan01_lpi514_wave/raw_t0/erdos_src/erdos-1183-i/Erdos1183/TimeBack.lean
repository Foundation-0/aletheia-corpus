import Erdos1183.TimePrefix

/-! Two compositions used for the first sign and the distant-band
cutoff. Both reduce to growth of a single dyadic power against a
fixed polynomial. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time

theorem order_div (k : ℕ) (hk : 0 < k) :
    Tendsto (fun i => order i/k) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [order_large.eventually (eventually_ge_atTop (n*k))] with i h
  exact (Nat.le_div_iff_mul_le hk).mpr h

theorem log_cover (i : ℕ) : lg i+1 ≤ (order i+1)^4 := quart_hi _

theorem log_small (c d k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, c*(lg i+1)^d ≤ (c*k^(4*d))*(order i/k+1)^(4*d) := by
  filter_upwards with i
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_cover i) _)).trans ?_
  rw [← pow_mul,mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [mul_add,mul_one]
  have := Nat.mod_add_div (order i) k
  have := Nat.mod_lt (order i) hk
  omega

theorem power_order (c d k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, c*(lg i+1)^d ≤ 2^(order i/k) := by
  filter_upwards [log_small c d k hk,(order_div k hk).eventually
    (pow_small (c*k^(4*d)) (4*d))] with i h he
  exact h.trans he

theorem nested_rank (c d k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, c*(lg i+1)^d ≤ rank (2^(order i/k)) := by
  filter_upwards [log_small c d k hk,(order_div k hk).eventually
    (strong_base (c*k^(4*d)) (4*d))] with i h he
  refine (h.trans he).trans (le_trans ?_ (rank_lower _))
  simp only [order,lg,Nat.log_pow (by decide : 1 < 2),le_refl]

theorem back_small (k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, back i ≤ 2^(order i/k) := by
  filter_upwards [nested_rank 16 1 k hk] with i h
  rw [pow_one] at h
  exact point_le h

theorem back_strong (c d : ℕ) :
    ∀ᶠ i in atTop, c*(lg i+1)^d ≤ back i := by
  filter_upwards [back_large.eventually (rank_weak c d)] with i h
  have he : 16*(lg i+1) ≤ rank (back i) := point_ge _
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)).trans h
end Time
end
end Erdos1183.Growth
