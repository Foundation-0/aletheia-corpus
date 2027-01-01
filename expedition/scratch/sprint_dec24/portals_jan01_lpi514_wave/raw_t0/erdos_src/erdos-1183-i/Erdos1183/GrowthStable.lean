import Erdos1183.GrowthSpan
import Erdos1183.GrowthDilate

/-! Uniform changes on fixed polynomial factors in rank, compared
with the change on any fixed positive fractional part of an index. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem rank_stable (c h : ℕ) : ∀ᶠ x in atTop, ∀ y, x ≤ y → y ≤ x*(rank x+1)^c →
    h*rank y ≤ (h+1)*rank x := by
  filter_upwards [rank_span (4*c+1) h,rank_upper] with x hh hr
  intro y hxy hy
  apply hh y hxy
  have he : rank x+1 ≤ 2^(order x+4) := by
    have : 0 < 2^(order x+3) := by positivity
    rw [show order x+4 = order x+3+1 by omega,pow_succ]; omega
  have h1 := hy.trans_lt (Nat.mul_lt_mul_of_pos_right (lg_hi x)
    (show 0 < (rank x+1)^c by positivity))
  have h2 := h1.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he c))
  rw [← pow_mul,← pow_add,add_right_comm (lg x) 1] at h2
  have := lg_le h2
  linarith only [this,Nat.zero_le (order x*c), Nat.zero_le (order x)]

theorem mass_stable (c h : ℕ) : ∀ᶠ x in atTop, ∀ y, x ≤ y → y ≤ x*(rank x+1)^c →
    mass y ^ h ≤ mass x ^ (h+1) := by
  filter_upwards [rank_stable c (2*h),rank_large.eventually (eventually_ge_atTop (2*h))]
    with x hs hx
  intro y h₁ h₂
  refine (Nat.pow_le_pow_left (mass_size y).2.le h).trans
    (le_trans ?_ (Nat.pow_le_pow_left (mass_size x).1 _))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [hs y h₁ h₂,hx])

theorem mass_dilate (c u v : ℕ) :
    ∀ᶠ x in atTop, ∀ y, x ≤ (y-x)*c → mass x * (u*(x+1)^v) ≤ mass y := by
  filter_upwards [rank_dilate c (u+v+1) 1] with x h
  intro y hy
  have h1 := Nat.mul_le_mul (mass_size x).2.le
    (Nat.mul_le_mul (Nat.lt_two_pow_self (n := u)).le (Nat.pow_le_pow_left (lg_hi x) v))
  refine h1.trans (le_trans ?_ (mass_size y).1)
  rw [← pow_mul,← pow_add,← pow_add]
  have h2 := h y hy
  rw [pow_one] at h2
  exact Nat.pow_le_pow_right (by decide)
    (by linarith only [h2,Nat.zero_le (u*lg x),Nat.zero_le (lg x)])

end
end Erdos1183.Growth
