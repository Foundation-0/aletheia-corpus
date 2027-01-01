import Erdos1183.StockTags
import Erdos1183.CleanLidBands

/-! The product of the tag counts fits strictly inside one
exponential moment. No dependence on the number of sites. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type*} {R : α → Record} {G : Finset Ray} {A H e c w h q Q : ℕ}
    {M : Finset ℕ} {r : Ray}

abbrev Indices := ℕ × ℕ × ℕ
abbrev Check := Σ _ : Indices, Tag

def triples (P : World) (J : ℕ) : Finset Indices :=
  ((Lid.bands P J) ×ˢ range (pad (2*J)+1) ×ˢ range (pad (2*J)+1)).filter
    fun a => a.2.1 ≤ pad a.1 ∧ a.2.2 ≤ a.2.1

def menu (P : World) (J : ℕ) : Finset Check :=
  (triples P J).sigma fun a => tags a.1 a.2.1 a.2.2

variable (hb : P.Batch J S (Lid.bands P J))
include hb

theorem triple {a : Indices} : a ∈ triples P J ↔
    a.1 ∈ Lid.bands P J ∧ a.2.1 ≤ pad a.1 ∧ a.2.2 ≤ a.2.1 := by
  rw [triples,mem_filter,mem_product,mem_product]
  refine ⟨fun ⟨⟨hi,_⟩,h⟩ => ⟨hi,h⟩,fun ⟨hi,hm,hh⟩ => ⟨⟨hi,?_⟩,hm,hh⟩⟩
  have ht := hm.trans (pad_mono ((hb.opened _ hi).le.trans hb.short))
  exact ⟨mem_range.mpr (Nat.lt_succ_of_le ht),mem_range.mpr (Nat.lt_succ_of_le (hh.trans ht))⟩

theorem triple_count : Bits (triples P J).card (6*J+6) := by
  have hi : Bits (Lid.bands P J).card (2*J) :=
    (Bits.nat _).sub ((card_filter_le _ _).trans ((card_range _).le.trans hb.short))
  have hn : Bits (range (pad (2*J)+1)).card (2*J+3) := by
    rw [card_range]
    exact (length_bits le_rfl).succ
  unfold triples
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_product]
  exact (hi.mul (hn.mul hn)).mono (by omega)

theorem menu_bits (hi : i ∈ Lid.bands P J) (hh : h ≤ pad i) :
    Bits (tagBits i h) (4*J+10) := by
  have hu := (hb.opened _ hi).le.trans hb.short
  have h₁ := (Bits.nat (i+3)).mono (show i+3 ≤ 2*J+3 by omega)
  have h₂ := ((Bits.nat (i+2)).mul (length_bits hh)).mono (show i+2+(i+2) ≤ 4*J+9 by omega)
  exact (((Bits.refl 2).mul h₁).succ.mono (show 2+(2*J+3)+1 ≤ 4*J+9 by omega)).add h₂

theorem menu_count : Bits (menu P J).card (moment J) := by
  have ht : Bits (6*J+6 + 2^(4*J+10)) (32*slab J) := by
    have h₀ := hb.room
    have h₁ := hb.high
    exact ((Bits.nat _).add ((Bits.refl _).mono (by omega : 4*J+10 ≤ 6*J+6))).mono
      (by omega)
  rw [menu,card_sigma]
  refine le_trans (sum_le_sum (g := fun _ => 2^(2^(4*J+10))) ?_) ?_
  · intro a ha
    obtain ⟨hi,hm,hh⟩ := (triple hb).mp ha
    exact (tag_count (h := a.2.2) hm).mono (menu_bits hb hi (hh.trans hm))
  rw [sum_const,smul_eq_mul]
  exact ((triple_count hb).mul (Bits.refl _)).mono ht
end Stock
end World
end
end Erdos1183
