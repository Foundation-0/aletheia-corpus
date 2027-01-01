import Erdos1183.StockMoment
import Erdos1183.WorldHeader
import Erdos1183.CleanLidRecall
import Mathlib.Data.Nat.Choose.Bounds

/-! A tag stores only geometry and a subset of actual discrepancies.
No step value or word in the ambient alphabet is enumerated. -/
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

abbrev Tag := ℕ × ℕ × Cut × Finset ℕ
def tags (i m h : ℕ) : Finset Tag :=
  range (pad i+1) ×ˢ range m ×ˢ cuts m ×ˢ powersetCard h (range m)

def kept (m : ℕ) (t : Tag) := ((range m).erase t.2.1) \ t.2.2.2

theorem kept_spec {t : Tag} (ht : t ∈ tags i m h) :
    t.2.1 < m ∧ kept m t ⊆ range m ∧ t.2.1 ∉ kept m t ∧ m ≤ (kept m t).card + (h+1) := by
  obtain ⟨_,hk,_,he⟩ := show t.1 ≤ pad i ∧ t.2.1 < m ∧ t.2.2.1 ∈ cuts m ∧
      t.2.2.2 ∈ powersetCard h (range m) from by simpa [tags] using ht
  refine ⟨hk,sdiff_subset.trans (erase_subset _ _),by simp [kept],?_⟩
  have ha := card_le_card_sdiff_add_card (s := (range m).erase t.2.1) (t := t.2.2.2)
  rw [card_erase_of_mem (mem_range.mpr hk),card_range,(mem_powersetCard.mp he).2] at ha
  unfold kept
  omega

def tagBits (i h : ℕ) := 4*(i+3)+1+(i+2)*h

theorem tag_count (hm : m ≤ pad i) : Bits (tags i m h).card (tagBits i h) := by
  have hi : Bits (pad i+1) (i+3) := (length_bits le_rfl).succ
  have hn : Bits m (i+2) := length_bits hm
  have he : Bits (m.choose h) ((i+2)*h) := (hn.pow h).sub (Nat.choose_le_pow m h)
  simp only [tags,cuts,card_product,card_powersetCard,card_range,card_univ,Fintype.card_bool]
  exact (hi.mul (hn.mul ((hn.succ.mul (hn.succ.mul (Bits.refl 1))).mul he))).mono
    (by unfold tagBits; omega)

theorem tag_room (h₀ : Rates i) (hi : 100 ≤ i) (hr : 16 ≤ rank i) (h : ℕ) :
    tagBits i h + (threshold i h+1) ≤ Lid.priorBits i h := by
  have h₁ : 262144*(rank i+1) ≤ (rank i+1)^10 := by
    rw [show (10:ℕ) = 9+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 262144 ≤ 16^9)
      (Nat.pow_le_pow_left (by omega) 9))
  refine le_trans ?_ (Nat.mul_le_mul_right (budget i+i*h) h₁)
  have hb := h₀.low
  have hh := Nat.le_mul_of_pos_left h (by omega : 0 < i)
  unfold tagBits threshold toll width gap
  nlinarith only [hb,hi,hh,Nat.zero_le (rank i*budget i),Nat.zero_le (rank i*(i*h))]
end Stock
end World
end
end Erdos1183
