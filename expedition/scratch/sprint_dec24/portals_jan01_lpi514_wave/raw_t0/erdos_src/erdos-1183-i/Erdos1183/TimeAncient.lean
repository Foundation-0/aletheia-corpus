import Erdos1183.TimeBorder
import Erdos1183.WitnessPass

/-! All edits preceding a sign assignment can be named by two
small residues. Earlier disclosure of slow exact digits is free
once the original-band word has been fixed. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
open Design

def ancient (i : ℕ) := (channels (group (back i))).period

theorem ancient_pos (i : ℕ) : 0 < ancient i := (valid _).positive

theorem ancient_bound : ∀ᶠ i in atTop, Bits (ancient i) (envelope i) := by
  filter_upwards [back_rank,back_large.eventually period,
    back_large.eventually (eventually_gt_atTop 0),rank_strong 256 1] with i hb hp hi hr
  rw [pow_one] at hr
  apply Bits.mono (show Bits (ancient i) (width (back i)) from hp)
  have h₀ : Bits 8192 13 := Bits.refl 13
  have hm := (h₀.mul (Bits.nat (rank (back i)+2))).mul
    (show Bits (budget (back i)) (rank (back i)+1) from budget_upper hi)
  exact hm.mono (show 13+(rank (back i)+2)+(rank (back i)+1) ≤ rank i/4 by omega)

theorem menus : ∀ᶠ i in atTop, Bits (2^((i+1)^8)*(ancient i*ancient i)) (stretch i) := by
  filter_upwards [ancient_bound,payment_low,tiny_stretch 2,tiny_large 1 8] with i h he ht hl
  rw [one_mul] at hl
  have := he.2
  exact ((Bits.refl _).mul (h.mul h)).mono (by omega)

theorem exact_safe : ∀ᶠ i in atTop, ∀ J ≤ horizon i, exacted J ≤ i := by
  filter_upwards [future_small,eventually_gt_atTop 0] with i h hi
  intro J hJ
  have := lg_mono hJ
  exact (Nat.pow_le_pow_right (by decide)
    (show 4*lg J/5 ≤ lg i by omega)).trans (lg_lo hi)

theorem back_before : ∀ᶠ i in atTop, back i ≤ i := by
  filter_upwards [earlier_exact,exact_safe] with i h he
  exact (h i (by omega)).trans (he i (horizon_ge _))

theorem pad_reach : ∀ᶠ i in atTop, Reach (back i) (pad i) := by
  filter_upwards [back_reach,eventually_gt_atTop 0] with i h hi
  exact Bits.sub h ((length_bits (show pad i ≤ 4*2^i from le_rfl)).mono
    (by have := Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ (12:ℕ))
        nlinarith only [this,hi,Nat.zero_le (i^2)]))

theorem border_paid : ∀ᶠ i in atTop, border i ≤ slab i := by
  filter_upwards [within_slab,epoch_before] with i h ht
  exact h _ (by omega)
end Time
end
end Erdos1183.Growth
