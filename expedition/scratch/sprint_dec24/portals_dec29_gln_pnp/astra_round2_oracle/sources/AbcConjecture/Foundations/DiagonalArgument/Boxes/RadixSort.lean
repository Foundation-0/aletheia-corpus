module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort
import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort.AllPasses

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
attribute [local instance] Val.nil
open RadixSort

theorem cons_red (T k : ℕ) (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv] (hJ : card J ≤ 2 ^ k) :
    CRed (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
      (ConsistencyBatchIndicator (Q := Q) (J := J) (Kt := Unit ⊕ Kt) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := pairCheck_eq_sum_signed_consistency (J := J) (Kt := Kt) (Kv := Kv) hJ
  have H : PlainNetReduction _ _ PairCheckIndicator Cons := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .var _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.prod Q).cred T

private lemma radix_books {G β L n d b τ₁ τ₂ : ℕ} (G0 : 0 < G) (β0 : 0 < β) (n0 : 0 < n) (L0 : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right L0
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have b1 : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ β0
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have k0 : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have k1 : V * b ≤ V * w := by gcongr; omega
  have k2 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have k3 : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have k4 : V * τ₁ ≤ V * w := by gcongr; omega
  have k5 : U * τ₂ ≤ V * w := by gcongr; omega
  have k6 : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have k7 := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have k8 := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem radix_red {T G β L B n d b τ₁ τ₂ : ℕ} (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv]
    (G0 : 0 < G) (β0 : 0 < β) (B0 : 0 < B) (hJ : card J ≤ G * B * β) (hv : card Kt + card Kv + 1 ≤ L * d)
    (hb : L * d + card Kt + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    CRed (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (ConsistencyBatchIndicator (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
      (both (PrT (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (Kt := Fin τ₁) (Kv := Fin b))
        (PrT (Q := Q × Fin L) (J := Fin (2 * (G * n))) (Kt := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 G0
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 β0
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 B0
  have H := (cons_sorts (J := J) (Kt := Kt) (Kv := Kv) (sorts_pairCheckIndicator b d h1) (sorts_pairCheckIndicator ((β + 1) * b) d h2) hJ (by omega)
    (by omega) hn).prod Q
  have H' := H.target (g' := pair (batch Q (batch (Fin L) (batch (Fin (G + 1)) PairCheckIndicator))) (batch Q (batch (Fin L) PairCheckIndicator)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .var _)
    fun y => by simp only [pair, batch, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := pair (batch (Q × Fin L × Fin (G + 1)) PairCheckIndicator) (batch (Q × Fin L) PairCheckIndicator))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .var _)
    fun y => by simp only [pair, batch, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := radix_books (τ₁ := τ₁) (τ₂ := τ₂) G0 β0 (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).cred T
  simp only [pair, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end AbcFoundations.Diagonal
