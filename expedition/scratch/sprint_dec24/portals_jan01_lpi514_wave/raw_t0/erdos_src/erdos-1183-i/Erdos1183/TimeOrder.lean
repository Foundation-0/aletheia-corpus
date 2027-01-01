import Erdos1183.GrowthSlack
import Erdos1183.GrowthKit

/-! Polynomially earlier disclosures are small enough even for the
actual radix bit length, which exceeds the nominal prime budget. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
open Design

theorem order_shrink (k : ℕ) : ∀ᶠ i in atTop, ∀ j, 10*lg j ≤ 9*lg i →
    order j + k ≤ order i := by
  filter_upwards [order_large.eventually (eventually_ge_atTop (42*(k+1)))] with i h
  intro j hj
  by_contra! he
  have hs : 40*(order i+1) ≤ 41*order j := by omega
  have ht := Nat.pow_le_pow_left hs 4
  rw [mul_pow,mul_pow] at ht
  have h₁ : lg i < (order i+1)^4 := quart_hi _
  have h₂ : order j^4 ≤ lg j := quart_lo _
  linarith only [ht,h₁,h₂,hj,Nat.zero_le (lg i)]

theorem cost_order : ∀ᶠ i in atTop, costLog i ≤ 2^(order i+4) := by
  filter_upwards [rank_upper,order_large.eventually (pow_small 260 1)] with i h he
  rw [pow_one] at he
  unfold costLog
  rw [pow_add _ _ 3] at h
  rw [pow_add]
  omega

theorem cost_early : ∀ᶠ i in atTop, ∀ j, 10*lg j ≤ 9*lg i → costLog j ≤ rank i/4 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 cost_order
  filter_upwards [order_shrink 6,rank_large.eventually (eventually_ge_atTop (4*costLog k))]
    with i h hi
  intro j hj
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  by_cases hh : k ≤ j
  · refine (Nat.mul_le_mul_right _ (hk j hh)).trans (le_trans ?_ (rank_lower i))
    rw [show (4:ℕ)=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (h j hj)
  have he : costLog j ≤ costLog k :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (cost_mono (le_of_not_ge hh))
  omega
end Time
end
end Erdos1183.Growth
