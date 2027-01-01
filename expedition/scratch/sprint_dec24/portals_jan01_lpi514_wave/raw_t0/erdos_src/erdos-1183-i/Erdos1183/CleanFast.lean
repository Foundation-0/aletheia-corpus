import Erdos1183.CleanBatch
import Erdos1183.CleanProduct
import Erdos1183.CleanSummed

/-!
Public entry point for the finite arithmetic construction.
At row length s ≥ 2 all losses are bounded by explicit powers of s.
-/
namespace Erdos1183.Fast
open Finset

variable {s k : ℕ}

theorem w2 (hs : 2 ≤ s) : wordBudget s 2 ≤ s^14 := by
  have h : coordBudget s 2 ≤ s^7 := by
    calc
      _ = 2*s^5+1 := by unfold coordBudget; ring
      _ ≤ 3*s^5 := by
        have : 0 < s^5 := by positivity
        omega
      _ ≤ s^2 * s^5 := Nat.mul_le_mul_right _
        ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hs _))
      _ = _ := by ring
  exact (Nat.pow_le_pow_left h 2).trans_eq (by ring)

theorem w4 (hs : 2 ≤ s) : wordBudget s 4 ≤ s^48 := by
  have h : coordBudget s 4 ≤ s^12 := by
    calc
      _ = 4*s^9+1 := by unfold coordBudget; ring
      _ ≤ 5*s^9 := by
        have : 0 < s^9 := by positivity
        omega
      _ ≤ s^3 * s^9 := Nat.mul_le_mul_right _
        ((by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hs _))
      _ = _ := by ring
  exact (Nat.pow_le_pow_left h 4).trans_eq (by ring)

theorem anchorBudget_le (hs : 2 ≤ s) : anchorBudget s ≤ s^62 :=
  (Nat.mul_le_mul (w4 hs) (w2 hs)).trans_eq (by ring)

theorem frequencyBudget_le (hs : 2 ≤ s) : frequencyBudget s ≤ s^112 := by
  unfold frequencyBudget interpBudget
  exact (Nat.mul_le_mul_right _ (w4 hs)).trans_eq (by ring)

theorem fiveBudget_le (hs : 2 ≤ s) : fiveBudget s ≤ s^314 := by
  unfold fiveBudget interpBudget
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (anchorBudget_le hs))
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hs _))).trans_eq (by ring)

namespace Channel

theorem anchorLoss_le (C : Channel) (hs : 2 ≤ s) :
    C.anchorLoss s ≤ s^(62*C.batches) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (anchorBudget_le hs) _

theorem massLoss_le (C : Channel) (hs : 2 ≤ s) :
    C.massLoss s ≤ s^(119*C.batches) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul ((by decide : 106 ≤ 2^7).trans (Nat.pow_le_pow_left hs _))
    (frequencyBudget_le hs)).trans_eq (by ring)

theorem fiveLoss_le (C : Channel) (hs : 2 ≤ s) :
    C.fiveLoss s ≤ s^(314*C.batches) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (fiveBudget_le hs) _

theorem gain_eighth (C : Channel) (hr : 16*C.batches ≤ C.primes) :
    C.gain^8 * (2 : ℝ)^C.primes ≤ 1 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  have h₁ : ((6:ℝ)^8 * ((4/5)^8 * 2)^16)^C.batches ≤ 1 :=
    pow_le_one₀ (by positivity) (by norm_num)
  have h₂ : (((4:ℝ)/5)^8 * 2)^t ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  refine le_trans (le_of_eq ?_) ((mul_le_mul h₁ h₂ (by positivity) zero_le_one).trans_eq (one_mul _))
  unfold gain
  rw [ht, mul_pow, pow_right_comm (6:ℝ) C.batches 8,
      pow_right_comm ((4:ℝ)/5) (16*C.batches+t) 8]
  rw [mul_assoc, ← mul_pow, pow_add, pow_mul _ 16 C.batches, ← mul_assoc, ← mul_pow]

theorem Valid.combined_polynomial {C : Channel} (h : C.Valid) (hs : 2 ≤ s)
    (L : C.Class → ℕ) (T : C.Class → Finset (ℕ × ℕ)) (N : C.Class → Finset ℕ)
    (hL : ∀ k, C.period ≤ L k) (ht : ∀ k, C.Anchors s k (T k))
    (hn : ∀ k, C.Samples s (L k) k (N k)) :
    ∑ k, (((T k).image (C.literal s)).card : ℝ) * (N k).card / L k ≤
      2 * (s : ℝ)^(184*C.batches) * ((4:ℝ)/5)^C.primes := by
  have h₁ := C.anchorLoss_le hs
  have h₂ := C.massLoss_le hs
  have h₃ : 6^C.batches ≤ s^(3*C.batches) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hs _)) _
  have h₄ : 2*C.anchorLoss s*C.massLoss s*6^C.batches ≤ 2*s^(184*C.batches) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₁) h₂) h₃).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    ring
  refine (h.combined L T N hL ht hn).trans ?_
  rw [gain, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast h₄

end Channel
end Erdos1183.Fast
