import Erdos1183.TimeTests
import Erdos1183.WordAssign

/-! The last moving digit pays for a slope, not a free scalar.
The other large costs come from strictly earlier active slots. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
open Word.Layout.Rows
variable {H g M z : ℕ} {U : Layout}

def side (H i j : ℕ) := if j = i then 2*stretch i else invoice H j

theorem side_sum (H i : ℕ) :
    ∑ j ∈ range (i+1), side H i j = (∑ j ∈ range i, invoice H j)+2*stretch i := by
  rw [sum_range_succ,show side H i i = 2*stretch i by simp [side]]
  congr 1
  exact sum_congr rfl fun j hj => if_neg (mem_range.mp hj).ne

theorem side_fee (v : Kit H) (w : Window n M z)
    (u : Item v.book a e j z) :
    Bits (pairCost v.book e j n M) (allowance z+3*side H i j) := by
  have hh (h : v.book.P j ≠ 1) : Bits (v.book.slot j).factor (side H i j) := by
    rw [side]
    split
    · subst j
      change Bits (v.pane i).factor _
      rw [v.opened ((v.hidden_iff _).mp h)]
      exact ((Bits.refl (stretch i)).pow 2).mono (by omega)
    exact (v.invoice_bits _).factor h
  have := linear_room u.dim
  exact (w.again.mul ((active_bits (U := v.book) (j := j)
    (fun h => w.carry.mul (w.pair (m := (v.book.slot j).m) (hh h)))).mul
      (w.exact_bits u))).mono (by omega)

theorem bridge_fee (v : Kit H) (w : Cover v.book a e g z) (hi : i < g) :
    Bits (v.book.bridge a e i) (allowance z*g+∑ j ∈ range i, invoice H j) := by
  have h (j : ℕ) (hj : j ∈ range i) :
      Bits (v.book.extra a e j) (allowance z+invoice H j) := by
    have u := w.each j ((mem_range.mp hj).trans hi)
    have hl := linear_room u.dim
    unfold Layout.extra
    split
    · rename_i hj
      exact ((u.raw hj).mul (u.exact (hj.trans_le w.inside))).mono (by omega)
    split
    · exact (u.exact ‹_›).mono (by omega)
    by_cases hn : v.book.P j = 1
    · rw [hn]
      exact ((Bits.one 0).div _).succ.mono (by omega)
    have hh := (v.invoice_bits j).count hn
    rw [Int.toNat_natCast] at hh
    exact hh.mono (Nat.le_add_left ..)
  have hc := Bits.prod (b := fun j => allowance z+invoice H j) h
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm i] at hc
  exact hc.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)
end Design
end
end Erdos1183.Growth
