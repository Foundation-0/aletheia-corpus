import Erdos1183.GrowthMotion

/-! Uniform angle and trajectory hypotheses at all later hidden
slots of the actual digit book. No bound on the upper height. -/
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

theorem angular (hi : v.book.P i ≠ 1) (hp : 0 < M) (hm : Bits M (leash i))
    (hz : Bits Z (leash i)) : (v.book.slot i).Angular M Z := by
  have h := (v.hidden_iff i).mp hi
  let w := v.large _ h.1
  change (v.pane i).Angular M Z
  rw [v.opened h]
  exact (w.fits w.datum).angular (w.quartic hm) hp (w.wide hm) (w.sharp hm hz)

theorem capable (hi : v.book.P i ≠ 1) (hp : 0 < M) (hm : Bits M (leash i))
    (hn : Bits N (leash i)) : (v.book.slot i).Capable M N := by
  have h := (v.hidden_iff i).mp hi
  let w := v.large _ h.1
  change (v.pane i).Capable M N
  rw [v.opened h]
  exact (w.fits w.datum).capable (w.quartic hm) hp (w.high hm hn)

theorem ready (k : ℕ) (hp : 0 < M) (hl : 2 ≤ Z) (hm : Reach e M)
    (hz : Reach e Z) : v.book.Ready k e M Z := by
  refine ⟨hl,?_,?_⟩
  · intro i hi
    obtain ⟨_,he,hn⟩ := Layout.mem_hidden.mp hi
    have ht := ((v.hidden_iff _).mp hn).1
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))
      (((v.large _ ht).four (hm.later he)).trans_le (v.tall ht).1)
  · intro i hi
    obtain ⟨_,he,hn⟩ := Layout.mem_hidden.mp hi
    exact v.angular hn hp (hm.later he) (hz.later he)

theorem spaced (k e : ℕ) (hc : 0 < c) (hp : 0 < M) (hm : Reach c M)
    (hn : Reach c N) : v.book.Spaced k e c M N := by
  have aux (i) (hi : i ∈ v.book.higher k e c) :
      4*N < v.book.R i ∧ 4*N < v.book.R (i-1) ∧ (v.book.slot i).Capable M N := by
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    have hy := (Layout.mem_hidden.mp hh).2.2
    have ht := ((v.hidden_iff _).mp hy).1
    have hw := (v.large _ ht).four (hn.later he)
    exact ⟨hw.trans_le (v.tall ht).1,hw.trans_le (v.tall ht).2,
      v.capable hy hp (hm.later he) (hn.later he)⟩
  exact ⟨hc,fun i hi => (aux i hi).1,fun i hi => (aux i hi).2.1,fun i hi => (aux i hi).2.2⟩
end Kit
end Design
end
end Erdos1183.Growth
