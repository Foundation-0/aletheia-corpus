module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.Layout

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J Kt : Type} [Fintype J] [Fintype Kt]

lemma card_transferKind : card (TransferKind₂ x) = 2 * (x + 2) := by simp
lemma card_Mk : card (MaskIndex x) = 3 * x + 7 := by simp; omega
lemma card_maskAndAuxiliaryIndex_le (h : 3 * x + 7 ≤ w) : card (MaskAndAuxiliaryIndex x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_Sh : card (HalfAxisShareIndex x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_instanceFlagPlace_le (hN : card J ≤ N) : card (InstanceFlagPlace J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_remainderIndex_le (hN : card J ≤ N) : card (TransferKind₂ x × J × TSl (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (TSl (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_transferKind]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_newPairCheckItem_le (hN : card J ≤ N) : card (NewPairCheckItem J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_remainderIndex_le (x := x) hN
  have : card (Option (AuxiliarySlotIndex x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma le_sq : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_A (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (A1 J x w) + card (A2 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_maskAndAuxiliaryIndex_le h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 le_sq)))
    (card_Sh (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_instanceFlagPlace_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 le_sq)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_remainderIndex_le (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := TransferKind₂ x × _), Fintype.card_prod J, Fintype.card_sum (α := MaskAndAuxiliaryIndex x w),
    Fintype.card_prod Bool (InstanceFlagPlace J x), Fintype.card_prod (TransferKind₂ x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_termName_le (hN : card J ≤ N) (hT : card Kt ≤ τ) : card (TermLabelBitIndex J Kt x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ Kt) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (le_sq (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (MaskIndex x) ≤ 4 * (x + 2) ^ 2 by
    have := le_sq (x := x); rw [card_Mk]; omega)) t
  have a3 := Nat.mul_le_mul (card_remainderIndex_le (x := x) hN) t
  have a4 := Nat.mul_le_mul ((card_instanceFlagPlace_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 le_sq))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := TransferKind₂ x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (MaskIndex x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma size_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × InstanceFlagPlace J x) + (card (Bool × InstanceFlagPlace J x) +
    (card J * (200 * (s + x * w + card (MaskAndAuxiliaryIndex x w) + card (HalfAxisShareIndex x w))) + card (TransferKind₂ x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := le_sq (x := x)
  have a1 : s + x * w + card (MaskAndAuxiliaryIndex x w) + card (HalfAxisShareIndex x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_maskAndAuxiliaryIndex_le h; have := card_Sh (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_instanceFlagPlace_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_transferKind]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma norm_le (hN : card J ≤ N) : card J * (2 * s) + card (TransferKind₂ x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (TransferKind₂ x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := le_sq (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_transferKind]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end AbcFoundations.Diagonal.InstanceStep
