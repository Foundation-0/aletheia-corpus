import Erdos1183.GrowthSlack

/-! The suffix factor at a promoted row has logarithm at most
R_i / 2^(.97 log i), with integer rounding in favor of a larger budget. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


def burst (i : ℕ) := (rank i+3)*(4096*(batch (group i+1)+1))

theorem burst_small : ∀ᶠ i in atTop, burst i * liveSave i ≤ budget i := by
  filter_upwards [short_batch,live_small (4096*2049) 2] with i hs hl
  apply Nat.le_of_mul_le_mul_right _ (unit_pos (base i))
  calc
    _ = (rank i+3)*4096*liveSave i * ((batch (group i+1)+1)*unit (base i)) := by
      unfold burst; ring
    _ ≤ (rank i+3)*4096*liveSave i * (2049*(rank i+3)*budget i) :=
      Nat.mul_le_mul_left _ hs
    _ = budget i*((4096*2049)*(rank i+3)^2*liveSave i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem next_level : ∀ᶠ i in atTop,
    Fast.chain.level (channels (group i+1)) ≤ 2^(rank i+3) := by
  filter_upwards [base_large.eventually group_short,base_large.eventually smooth,
    budget_strong 67 1,eventually_gt_atTop 0] with i h hs hh hi
  have hc : target (group i+1) ≤ 2*budget i := rise h hs
  have := group_le hi
  have := budget_upper hi
  unfold Fast.chain.level
  rw [primes,batches,pow_succ _ (rank i+2),pow_succ _ (rank i+1)]
  rw [pow_one] at hh
  omega

theorem period_increment : ∀ᶠ i in atTop, (channels (group i+1)).period ≤
    (channels (group i)).period * 2^burst i := by
  filter_upwards [next_level] with i h
  refine (Fast.chain.increment batch (group i)).trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left h _).trans_eq ?_))
  rw [← pow_mul]; rfl

theorem suffix_price : ∀ᶠ i in atTop, ∀ t ≤ i+live i,
    (channels (group t)).period ≤ (channels (group i)).period * 2^burst i := by
  filter_upwards [period_increment] with i h
  intro t ht
  exact (Nat.le_of_dvd (valid _).positive (divides (live_width ht))).trans h
end
end Erdos1183.Growth
