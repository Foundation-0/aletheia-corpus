module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.LabelMap

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace WindowBalancing
variable {𝓛 : CellLayout} {N q s : ℕ}

def Vol (𝓛 : CellLayout) (N : ℕ) : Prop :=
  card 𝓛.WindowIndex₃ * (card 𝓛.Ls + card 𝓛.Sl) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.Rt + 𝓛.qa + 1) ≤ N

namespace Vol
variable (h : Vol 𝓛 N)
include h
lemma slots : card (𝓛.WindowIndex₃ × 𝓛.Sl) + card (Pos 𝓛) ≤ N := by
  have e : card (Pos 𝓛) = 2 ^ 𝓛.T * 𝓛.Rt := by simp
  rw [Fintype.card_prod, e]
  simp only [Vol, mul_add] at h
  omega
lemma names : card 𝓛.SlotSourceLabel + 1 ≤ 2 * N := by
  have e : card 𝓛.SlotSourceLabel = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.Rt) + 2 ^ 𝓛.T * 𝓛.qa := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [Vol, mul_add, mul_one] at h
  omega
lemma lists : card 𝓛.WindowIndex₃ * card 𝓛.Ls ≤ N := by simp only [Vol, mul_add] at h; omega
lemma copies : 2 ^ 𝓛.T ≤ N := by simp only [Vol, mul_add] at h; omega

variable {Tw : Type} [Fintype Tw]
lemma records (h3 : card Tw + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.WindowIndex₃ * card (𝓛.Ls ⊕ 𝓛.Sl × ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.WindowIndex₃ * (card 𝓛.Ls + card 𝓛.Sl) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.Sl]
  calc _ ≤ card 𝓛.WindowIndex₃ * (card 𝓛.Ls * q + card 𝓛.Sl * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.WindowIndex₃ * (card 𝓛.Ls + card 𝓛.Sl) * q := by ring
    _ ≤ _ := by gcongr
lemma sources (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.WindowIndex₃ × 𝓛.Sl) × Option 𝓛.LayoutTagIndex) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.slots) (by simp; omega)
lemma cells (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.SlotSourceLabel × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.names) (by simpa)
lemma places (h3 : card Tw + 1 ≤ q) : card (Fin (card (Pos 𝓛)) × Option Tw) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.slots) (by simpa)
lemma outputs (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (Bits 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.Wc) × (𝓛.Ls ⊕ 𝓛.Sl × Option 𝓛.LayoutTagIndex) ⊕
      (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (Bits 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.Wc) × (𝓛.Ls ⊕ 𝓛.Sl × Option 𝓛.LayoutTagIndex) ⊕
      (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa) × Option (Fin 𝓛.b))) = card 𝓛.WindowIndex₃ * card 𝓛.Ls +
      card ((𝓛.WindowIndex₃ × 𝓛.Sl) × Option 𝓛.LayoutTagIndex) + card (𝓛.SlotSourceLabel × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.lists
  have := h.copies
  have := h.sources (q := q) (by omega)
  have := h.cells (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma total (h3 : card Tw + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.WindowIndex₃ × (𝓛.Ls ⊕ 𝓛.Sl × ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (Pos 𝓛)) × Option Tw) ⊕
      (𝓛.WindowIndex₃ × 𝓛.Sl) × Option 𝓛.LayoutTagIndex) ⊕ 𝓛.SlotSourceLabel × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (Bits 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.Wc) × (𝓛.Ls ⊕ 𝓛.Sl × Option 𝓛.LayoutTagIndex) ⊕
        (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.records (Tw := Tw) (q := q) (by omega)
  have := h.sources (q := q) (by omega)
  have := h.cells (q := q) (by omega)
  have := h.places (Tw := Tw) (q := q) (by omega)
  have := h.outputs (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.copies
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.WindowIndex₃, mul_assoc 3]
  omega
end Vol

end WindowBalancing
end
end AbcFoundations.Diagonal
