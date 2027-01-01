import Erdos1183.GrowthKit
import Erdos1183.GrowthFit
import Erdos1183.PriceFinal

/-! Numeric charges for the actual book, including the exact
geometric price of an active scalar at every slot. -/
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

theorem small_digits : SmallDigits v.pane := by
  intro i
  by_cases hi : On H i
  · exact (v.radix_cost i).mono (v.small _ hi.1)
  rw [v.shut hi,Pane.empty_P]
  exact Bits.one _

theorem place (hi : 0 < i) :
    2^(2^i) ≤ v.book.D i ∧ v.book.D i < 2^(2^i+1) :=
  ⟨place_lower _ hi,v.small_digits.place_upper i⟩

theorem raw (i : ℕ) : 2^(2^i/2) ≤ v.book.R i ∧ v.book.R i ≤ 2^(2^(i+1)) :=
  ⟨v.small_digits.raw_lower i,raw_le _ _⟩

theorem invoice_bits (i : ℕ) : Bins v.book i (invoice H i) := by
  constructor
  · intro hi
    have h := (v.hidden_iff i).mp hi
    change Bits (v.pane i).factor _
    rw [invoice,ite_eq_left h,v.opened h]
    exact ((Bits.refl (stretch i)).pow 2).mono (by unfold fee;omega)
  · intro hi
    have h := (v.hidden_iff i).mp hi
    change Bits ((v.pane i).P / (((v.pane i).B:ℕ):ℤ).toNat+1) _
    rw [invoice,ite_eq_left h,v.opened h,Int.toNat_natCast]
    exact (v.large _ h.1).bin_bits _

theorem coprime (i j : ℕ) : (v.book.P i).Coprime (channels j).period := by
  change (v.pane i).P.Coprime _
  by_cases hi : On H i
  · rw [v.opened hi]
    exact (v.large _ hi.1).coprime _ _
  rw [v.shut hi,Pane.empty_P]
  exact Nat.coprime_one_left _
end Kit
end Design
end
end Erdos1183.Growth
