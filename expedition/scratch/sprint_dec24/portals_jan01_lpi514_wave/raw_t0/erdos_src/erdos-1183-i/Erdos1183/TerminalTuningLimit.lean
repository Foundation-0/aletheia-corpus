import Erdos1183.TerminalTuning
import Erdos1183.TimeBack

/-! The slow numerical budget can dominate the inverse angular
cutoff and every logarithmic power without using a fixed fraction
of the ordinary row length. Here i is the double logarithm. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning
open Filter Growth
open scoped Classical
noncomputable section

def powerIndex (i : ℕ) := 2^(order i/2)
def parameter (i : ℕ) := 2^(powerIndex i)
def spend (i : ℕ) := (parameter i)^64

theorem parameter_hi (c d : ℕ) :
    ∀ᶠ i in atTop, 2^(c*(lg i+1)^d) ≤ parameter i := by
  filter_upwards [Time.power_order c d 2 (by decide)] with i h
  exact Nat.pow_le_pow_right (by decide) h

theorem powerIndex_low (i : ℕ) : powerIndex i ≤ rank i :=
  (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)).trans (rank_lower i)

theorem parameter_low (c d : ℕ) :
    ∀ᶠ i in atTop, c*(parameter i)^d ≤ 2^i := by
  filter_upwards [rank_weak (c+d) 1] with i hi
  rw [pow_one] at hi
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=c)).le).trans ?_
  rw [parameter,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [hi,Nat.mul_le_mul_right d (powerIndex_low i),Nat.zero_le (c*rank i),Nat.zero_le d]

theorem order_parameter (c d : ℕ) :
    ∀ᶠ i in atTop, c*(lg i+1)^d ≤ order (parameter i) := by
  filter_upwards [Time.power_order (c^4) (d*4) 2 (by decide)] with i h
  unfold order parameter lg
  rw [Nat.log_pow (by decide),root,mul_pow,← pow_mul]
  exact h

theorem rank_parameter (c d : ℕ) :
    ∀ᶠ i in atTop, c*(i+1)^d ≤ rank (parameter i) := by
  filter_upwards [order_parameter (c+d) 1] with i hi
  rw [pow_one] at hi
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=c)).le
    (Nat.pow_le_pow_left (lg_hi i) d)).trans ?_
  rw [← pow_mul,← pow_add]
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (rank_lower _)
  linarith only [hi,Nat.zero_le (c*lg i)]

theorem parameter_large (c d : ℕ) :
    ∀ᶠ i in atTop, c*(i+1)^d ≤ parameter i := by
  filter_upwards [Time.power_order (c+d) 1 2 (by decide)] with i hi
  rw [pow_one] at hi
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=c)).le
    (Nat.pow_le_pow_left (lg_hi i) d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change _ ≤ 2^(order i/2)
  linarith only [hi,Nat.zero_le (c*lg i)]

theorem spend_low (c d : ℕ) : ∀ᶠ i in atTop, c*(spend i)^d ≤ 2^i := by
  simpa only [spend,pow_mul] using parameter_low c (64*d)

theorem eventually_large (R : Tuning) (D : ℕ) (hD : 2 ≤ D) :
    ∀ᶠ n in atTop, R.Large n (parameter (lg (lg n))) (spend (lg (lg n))) (lg n/D) := by
  have ht := lg_large.comp lg_large
  filter_upwards [lg_large.eventually (eventually_gt_atTop 0),
    ht.eventually (parameter_large R.scale 0),ht.eventually (parameter_large 1 1),
    ht.eventually (spend_low 1 4),ht.eventually (spend_low (D*20) 1)] with n hn ha hb hc hd
  simp only [Function.comp_apply,pow_zero,mul_one,pow_one,one_mul] at ha hb hc hd
  refine ⟨ha,hb,le_rfl,hc.trans (lg_lo hn),?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr
    rw [mul_comm _ D,← mul_assoc]
    exact hd.trans (lg_lo hn)
  exact (Nat.mul_le_mul_right _ hD).trans (Nat.mul_div_le _ _)

end
end Erdos1183.Terminal.Run.Recipe.Tuning
