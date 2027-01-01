import Erdos1183.TimePrefix
import Erdos1183.GrowthLate

/-! Forward assignment and the later common physical cut. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time

theorem next_growth (hi : 0 < i) : i < nextEpoch i := by unfold nextEpoch; omega
theorem next_small (hi : 100 ≤ i) : 100*nextEpoch i ≤ 106*i := by unfold nextEpoch; omega

theorem assign_mono : Monotone assign := fun _ _ h =>
  front_mono (Nat.add_le_add h (Nat.div_le_div_right h))

theorem front_gap (c k : ℕ) : ∀ᶠ i in atTop, ∀ j, i ≤ (j-i)*c →
    front i * 2^k ≤ front j := by
  filter_upwards [rank_dilate c (16*k) 0] with i h
  intro j hj
  have hs := h j hj
  rw [pow_zero,mul_one] at hs
  rw [front,front,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem marked (k : ℕ) : ∀ᶠ i in atTop, assign i * 2^k ≤ slab i := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (front_gap 2 k)
  filter_upwards [eventually_ge_atTop a] with i hi
  exact (ha (i+i/10) (by omega) (2*i) (by omega)).trans (Nat.le_add_right _ _)

theorem epoch_before : ∀ᶠ i in atTop, 2*i+2 ≤ assign i := by
  filter_upwards [front_big 2 1] with i h
  rw [pow_one,mul_add,mul_one] at h
  exact h.trans (front_mono (Nat.le_add_right i _))


theorem broad : ∀ᶠ J in atTop, ∀ i < assign J, i^12 ≤ budget J := by
  filter_upwards [rank_stable 1 8,rank_large.eventually (eventually_ge_atTop 256),doubling]
    with J hs hr hd
  intro i hi
  have hh : J+J/10 ≤ J*(rank J+1)^1 := by
    have h₂ := Nat.mul_le_mul_left J (show 2 ≤ rank J+1 by omega)
    rw [pow_one];omega
  have ht := hs _ (Nat.le_add_right ..) hh
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans ?_ ((mass_size J).1.trans hd)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi.le _)).trans ?_
  rw [assign,front,← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Time
end
end Erdos1183.Growth
