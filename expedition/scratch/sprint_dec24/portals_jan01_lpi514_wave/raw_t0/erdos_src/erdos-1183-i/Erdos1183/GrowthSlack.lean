import Erdos1183.GrowthChannels

/-! Integer bit slack for the one additional prefix in a live window. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


theorem rank_tiny (c d k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, c*(rank i+3)^d ≤ 2^(lg i / k) := by
  filter_upwards [rank_upper,lg_large.eventually (weak_base (d*k) ((c+3*d)*k)),
    order_large.eventually (eventually_ge_atTop 1)] with i h hs hi
  have he : rank i+3 ≤ 2^(order i+4) := by
    have hz := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ order i+3)
    rw [show order i+4 = order i+3+1 by omega,pow_succ]; omega
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le
    (Nat.pow_le_pow_left he d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  unfold order
  linarith only [hs]

def liveSave (i : ℕ) := 2^(97*lg i/100)

theorem live_small (c d : ℕ) :
    ∀ᶠ i in atTop, c*(rank i+3)^d * liveSave i ≤ unit (base i) := by
  filter_upwards [rank_tiny c d 100 (by decide),base_near,
    lg_large.eventually (eventually_ge_atTop 256)] with i h hn hl
  have ht : lg i ≤ lg (base i)+1 := by
    have he := next_digits (base_pos i) hn
    exact Nat.le_of_succ_le_succ he
  refine (Nat.mul_le_mul_right _ h).trans ?_
  unfold liveSave unit
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem next_batch (i : ℕ) : batch (group i+1) = mass (start (group i))-budget i := rfl

private theorem short_ratio (a b : ℕ) (h : a ≤ b) : 2*(1024*(a+1))+1 ≤ 2049*(b+3) := by omega

theorem short_batch : ∀ᶠ i in atTop,
    (batch (group i+1)+1)*unit (base i) ≤ (2049*(rank i+3))*budget i := by
  filter_upwards [base_large.eventually group_short,base_large.eventually smooth,
    budget_strong 1 1,eventually_gt_atTop 0] with i h hs hh hi
  have he : base i ≤ start (group i) := start_mono.monotone (Nat.le_succ (index i))
  have hg : start (group i)-base i = 1024*(lg (base i)+1) := by
    rw [base_next,Nat.add_sub_cancel_left]
  have hc := hs.charge he (by rw [hg]; exact h)
  rw [hg] at hc
  have hu : unit (base i) ≤ budget i := by
    have hv : unit (base i) ≤ 2^lg (base i) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hv.trans (lg_lo (base_pos i))).trans ((base_le_self hi).trans
      ((show i ≤ 1*(i+1)^1 by simp).trans hh))
  have hl : lg (base i) ≤ rank i :=
    (lg_mono (base_le_self hi)).trans ((Nat.le_add_right _ _).trans (rank_pair i).1)
  rw [next_batch,add_mul,one_mul]
  refine (Nat.add_le_add hc hu).trans ?_
  rw [budget,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (short_ratio _ _ hl)
end
end Erdos1183.Growth
