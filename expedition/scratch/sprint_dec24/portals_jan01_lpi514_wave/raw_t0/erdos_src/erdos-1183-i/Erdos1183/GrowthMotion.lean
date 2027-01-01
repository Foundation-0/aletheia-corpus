import Erdos1183.WordDrift
import Erdos1183.GrowthInputs
import Erdos1183.GrowthGaps
import Erdos1183.GrowthReach

/-! Verify the single-step displacement geometry in the selected
layout for all lengths in the tested range. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} (v : Kit H)
variable {M N Z : ℕ}

theorem tall (hi : H ≤ i) : size i ≤ v.book.R i ∧ size i ≤ v.book.R (i-1) := by
  have hs := (stretch_cost i).trans (v.small _ hi)
  have hp := (v.sound _ hi).1
  constructor
  · exact (Nat.pow_le_pow_right (by decide) (by omega : stretch i ≤ 2^i/2)).trans (v.raw i).1
  · have he : 2^i = 2^(i-1)*2 := by nth_rw 1 [← Nat.sub_add_cancel hp];rw [pow_succ]
    apply le_trans _ (v.raw (i-1)).1
    exact Nat.pow_le_pow_right (by decide) (by omega : stretch i ≤ 2^(i-1)/2)

theorem valid (hi : v.book.P i ≠ 1) (hp : 0 < M) (hm : Bits M (leash i)) :
    (v.book.slot i).Valid M := by
  have h := (v.hidden_iff i).mp hi
  change (v.pane i).Valid M
  rw [v.opened h]
  exact Pane.Fits.valid _ ((v.large _ h.1).quartic hm) hp

theorem separate (hi : v.book.P i ≠ 1) (hm : Bits M (leash i)) :
    (v.book.slot i).Separate (M+1) := by
  have h := (v.hidden_iff i).mp hi
  change (v.pane i).Separate (M+1)
  rw [v.opened h]
  exact (v.large _ h.1).separated _ ((v.large _ h.1).short hm).le

theorem moving (hi : H ≤ i) (hk : i+1 < k) (hp : 0 < M) (hm : Reach i M) :
    v.book.Moving k i M := by
  have h := hm.later (Nat.le_succ _)
  have he := hi.trans (Nat.le_succ _)
  exact ⟨hk,((v.large _ he).short h).trans_le (v.tall he).1,fun ht => v.separate ht h,
    fun ht => v.valid ht hp (hm.later le_rfl)⟩

theorem rare (hi : v.book.P i ≠ 1) (hp : 0 < M) (hm : Bits M (leash i))
    (hz : Z ≤ scaleY i) : (v.book.slot i).Rare Z := by
  have h := (v.hidden_iff i).mp hi
  let w := v.large _ h.1
  change (v.pane i).Rare _
  rw [v.opened h]
  apply (w.fits w.datum).rare ((w.fits w.datum).valid (w.quartic hm) hp)
  have hs : size i ≤ scaleY i := Space.seed_ge.trans (Nat.le_self_pow (by decide) _)
  refine (Nat.mul_le_mul hs hz).trans ?_
  rw [← sq,scaleY,← pow_mul]
  exact w.datum.qlow
end Kit
end Design
end
end Erdos1183.Growth
