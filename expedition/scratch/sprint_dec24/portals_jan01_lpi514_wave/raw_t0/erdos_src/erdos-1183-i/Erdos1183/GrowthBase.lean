import Erdos1183.GrowthDelta

/-! Uniform separation of logarithmic, fourth-root and exponent scales. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem strong_base (c d : ℕ) : ∀ᶠ n in atTop, c*(n+1)^d ≤ 2^quart n := by
  filter_upwards [quart_large.eventually (pow_small c (4*d))] with n h
  rw [pow_mul] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (quart_hi n) _)).trans h

theorem weak_base (c d : ℕ) : ∀ᶠ n in atTop, c*(quart n+1) + d ≤ n := by
  filter_upwards [quart_large.eventually (eventually_ge_atTop (2*c+d+1))] with n h
  have hh := Nat.mul_le_mul_right (quart n) h
  have h1 : quart n^2 ≤ n :=
    (Nat.pow_le_pow_right (by omega : 0 < quart n) (by decide : 2 ≤ 4)).trans (quart_lo n)
  have ht : c ≤ c*quart n := Nat.le_mul_of_pos_right _ (by omega)
  have hu : d ≤ d*quart n := Nat.le_mul_of_pos_right _ (by omega)
  linarith only [hh,h1,ht,hu,Nat.zero_le (quart n)]

theorem base_powers (c d : ℕ) :
    ∀ᶠ n in atTop, c*(2^(quart n+4))^d ≤ 2^n := by
  filter_upwards [weak_base d (c+3*d)] with n h
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [h])

theorem knot_step (n : ℕ) : knot n ≤ knot (n+1) := knot_mono (Nat.le_succ _)

theorem step_upper : ∀ᶠ n in atTop, delta n ≤ 2^(quart n+1) := by
  filter_upwards [delta_upper] with n h
  rw [pow_succ']
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (quart n+1)^3)).trans h

theorem small_step (c : ℕ) : ∀ᶠ n in atTop, c*delta n ≤ 2^quart n := by
  filter_upwards [delta_upper,quart_large.eventually (eventually_ge_atTop (2*c))] with n h hn
  have ht : 2*c ≤ (quart n+1)^3 := (hn.trans (Nat.le_succ _)).trans
    (Nat.le_self_pow (by decide) _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc,mul_comm (2*c)]
  exact (Nat.mul_le_mul_left _ ht).trans h

end
end Erdos1183.Growth
