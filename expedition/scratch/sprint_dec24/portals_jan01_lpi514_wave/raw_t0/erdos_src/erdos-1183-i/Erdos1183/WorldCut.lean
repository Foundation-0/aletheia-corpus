import Erdos1183.World

/-! A single two-change target convention. Redundant cut codes
are harmless in the incidence count and include constant targets. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

abbrev Cut := ℕ × ℕ × Bool

def cutBit (c : Cut) (j : ℕ) : Bool :=
  c.2.2 ^^ decide (c.1 ≤ j) ^^ decide (c.2.1 ≤ j)

def cuts (n : ℕ) : Finset Cut := range (n+1) ×ˢ range (n+1) ×ˢ univ

def labels (i : ℕ) := range (pad i+1) ×ˢ cuts (pad i)

theorem cut_iff {c : Cut} : c ∈ cuts n ↔ c.1 ≤ n ∧ c.2.1 ≤ n := by
  simp [cuts]

theorem cut_mono (h : n ≤ m) : cuts n ⊆ cuts m := by
  intro c hc
  exact cut_iff.mpr ⟨(cut_iff.mp hc).1.trans h,(cut_iff.mp hc).2.trans h⟩

theorem label_mem {c : Cut} (hn : n ≤ pad i) (hc : c ∈ cuts n) :
    (n,c) ∈ labels i :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),cut_mono hn hc⟩

theorem label_count (hi : 0 < i) : Bits (labels i).card ((i+1)^8) := by
  have h : Bits (pad i+1) (i+3) := (length_bits (le_refl _)).succ
  have he : (i+1)^4 ≤ (i+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : i+3+(i+3+(i+3+1)) ≤ (i+1)^8 := by
    have hu : 1 ≤ i^4 := Nat.pow_pos hi
    have hv : 1 ≤ i^3 := Nat.pow_pos hi
    have hw : 1 ≤ i^2 := Nat.pow_pos hi
    nlinarith only [he,hi,hu,hv,hw]
  simpa only [labels,cuts,card_product,card_univ,Fintype.card_bool,card_range,pow_one] using
    (h.mul (h.mul (h.mul (Bits.refl 1)))).mono hc

theorem no_change (b : Bool) (j : ℕ) : cutBit (0,0,b) j = b := by
  cases b <;> simp [cutBit]

theorem add_change (b : Bool) (a k j : ℕ) :
    ((b ^^ decide (a ≤ j)) ^^ decide (k ≤ j)) = cutBit (a,k,b) j := rfl
end World
end
end Erdos1183
