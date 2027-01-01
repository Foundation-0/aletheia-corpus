import Erdos1183.Bits
import Erdos1183.GrowthBurst
import Erdos1183.CleanThresholds

/-! Costs of indexing retained lists and recording both residues in one suffix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


def tiny (i : ℕ) := budget i/i^8
def trim (i : ℕ) := budget i/liveSave i

theorem live_pos (i : ℕ) : 0 < liveSave i := Nat.pow_pos (by decide)

theorem live_self (hi : 0 < i) : liveSave i ≤ i :=
  (Nat.pow_le_pow_right (by decide) (by omega : 97*lg i/100 ≤ lg i)).trans (lg_lo hi)

theorem tiny_trim (hi : 0 < i) : tiny i ≤ trim i :=
  Nat.div_le_div_left ((live_self hi).trans (Nat.le_self_pow (by decide) _)) (live_pos i)

theorem trim_small : ∀ᶠ i in atTop, trim i ≤ budget i/1024 := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop 16)] with i h
  have hs : 2^10 ≤ liveSave i :=
    Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ 97*lg i/100)
  exact Nat.div_le_div_left hs (by decide)

theorem tiny_large (c d : ℕ) : ∀ᶠ i in atTop, c*(i+1)^d ≤ tiny i := by
  filter_upwards [budget_strong c (d+8),eventually_gt_atTop 0] with i hh hi
  rw [pow_add,← mul_assoc] at hh
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < i^8)).mpr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) 8)).trans hh)

def ListRoom (i Q : ℕ) : Prop := (Q+1)^32 ≤ 2^(budget i/i^16)

theorem tag_bits : ∀ᶠ i in atTop, ∀ Q, ListRoom i Q →
    Bits (tagPrice i Q) (tiny i) := by
  filter_upwards [tiny_large 2 8,eventually_ge_atTop 2] with i h hi
  intro Q hQ
  have hh : 2*(budget i/i^16) ≤ tiny i := by
    have hh : 2 ≤ i^8 := hi.trans (Nat.le_self_pow (by decide) _)
    rw [show (16:ℕ) = 8+8 by rfl,pow_add,← Nat.div_div_eq_div_mul,mul_comm]
    exact (Nat.mul_le_mul_left _ hh).trans (Nat.div_mul_le_self _ _)
  change Bits ((Q+1)^32) (budget i/i^16) at hQ
  exact (hQ.mul (Bits.refl _)).mono (by omega)

theorem extra_bits : ∀ᶠ i in atTop, ∀ Q, ListRoom i Q →
    Bits (extraTag i Q (burst i)) (3*trim i) := by
  filter_upwards [tag_bits,burst_small,eventually_gt_atTop 0] with i h hh hi
  intro Q hQ
  have ht : burst i ≤ trim i := (Nat.le_div_iff_mul_le (live_pos _)).mpr hh
  have := tiny_trim hi
  exact ((h Q hQ).mul (Bits.refl _)).mono (by omega)
end
end Erdos1183.Growth
