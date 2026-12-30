module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.CellRewriting
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.SlotAssignmentNet
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.Relocation
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.Lookup

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open Splitting

def SplitN (P : SplittingParameters) (k σ₁ nR : ℕ) (nw sz : Bool → ℕ) {X Wn : Type} [Fintype X] [Fintype Wn] (E : (Wn → F) → WeightRing)
    (f : (X → F) → WeightRing) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → WeightRing), Ref P k f lab V ∧
    card R ≤ nR ∧ ∀ big, ∃ Rn : ((R ⊕ X) ⊕ Fin (nw big) × Wn → F) → WeightRing, IsTableFreeNet (sz big) Rn ∧ (∀ x, IsSignOrZero (Rn x)) ∧
      ∀ κ, big = true ∨ Good σ₁ lab κ → ∀ x,
        V κ x = ∑ w, Rn (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem inner_net {P : SplittingParameters} {k σ₁ nR nT G q₀ u l Λ : ℕ} {cap : Bool → ℕ} {X Lg Ls Sl : Type} [Fintype X] [Fintype Lg]
    [Fintype Ls] [Fintype Sl] (e : X ≃ Lg × Bits l) {E : (Ls ⊕ Sl × Bits l → F) → WeightRing} {f : (X → F) → WeightRing}
    (h : Splits P k σ₁ nR nT G q₀ u cap E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (cap b * (u + card (Ls ⊕ Sl × Bits l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    SplitN P k σ₁ nR cap (fun b => 2 * cap b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (cap b * card (Ls ⊕ Sl × Bits l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, Tg, _, _, lab, V, hRef, hR, hTg, H⟩ := h
  have hX : card X = card (Lg × Bits l) := Fintype.card_congr e
  let ε : (X → F) ≃ (Lg → BitWord l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, lab, fun κ x => V κ (ε x), ?_, hR, fun big => ?_⟩
  · simpa [ε] using hRef.equiv ε
  have h1 := h1 big
  rw [mul_add (cap big)] at h1
  have hLg : card Lg ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨cL, h0⟩ := exists_code_embedding_none_eq_zero (A := Lg) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨cw, h0'⟩ := exists_code_embedding_none_eq_zero (A := Tg) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨ls, tg, hF, -, hOk⟩ := H big (Fin (cap big)) (Fin Λ) (Fin Λ) cL cw (cap big * u) (q₀ + 3 * Λ) Λ h0 h0'
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := Deliver.card_slotItem_le (Lg := Lg) (Wi := Fin (cap big)) (Ls := Ls) (Sl := Sl) (l := l)
  have hnet := Deliver.net e h0 h0' hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at hnet
  refine ⟨_, @isPlainNet_mono .nil _ _ _ _ hnet ?_, fun _ => IsSignOrZero.ind _, fun κ hκ x => Deliver.sum_done (hOk κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem relocate_bad_covers [Val] {P : SplittingParameters} {k σ₁ nR T Wb x : ℕ} {nw sz : Bool → ℕ} {X Wn Q : Type} [Fintype X] [Fintype Wn]
    [Fintype Q] {E : (Wn → F) → WeightRing} {f : (X → F) → WeightRing} (h : SplitN P k σ₁ nR nw sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (Wb * 2 ^ T))
    (h3 : (card Q + Wb + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    Pre P.Fr P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + nw false * card Wn + nR + (k + 1) * T) +
        Wb * (sz true + nw true * card Wn + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
        card Q * (nR + nw false * card Wn + 3 * T) + Wb * (nR + card X + nw true * card Wn + 3 * T)⟩
      (allW (T := T) (J := Q) f) (both (PrX (J := Q ⊕ Fin Wb) (Kt := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (allW (J := Q × Fin (nw false) ⊕ Fin Wb × Fin (nw true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  relocate_of_split hV hR H h0 hT h1 h2 h3 h4 h5

def binaryWeightTable (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (nv v : ℤ) - 2 ^ d)

theorem look [V : Val] {Fr : Frame} {T i c h D₁ m d k W : ℕ} {J Wn : Type} [Fintype J] [Fintype Wn] {E : (Wn → F) → WeightRing}
    (hE : ∀ x, nrm D₁ (E x) ≤ 2 ^ m ∧ VariablesInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ Fr.D)
    (hV : ∀ j ≤ i, V.Has j (binaryWeightTable d)) (h3 : card Wn + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : Fr.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Fr.s ≤ h) :
    Pre Fr i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (allW (T := T) (J := J) E)
      (ConsistencyBatchIndicator (Q := Fin W) (J := Fin (2 ^ (2 * k))) (Kt := Fin (k - 2)) (Kv := Fin 2)) :=
  Look.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end AbcFoundations.Diagonal
