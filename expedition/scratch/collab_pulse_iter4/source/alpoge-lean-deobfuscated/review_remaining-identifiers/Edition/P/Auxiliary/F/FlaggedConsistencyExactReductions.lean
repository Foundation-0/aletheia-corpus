/- Reading edition
Proves exact reductions for flagged consistency products with explicit auxiliary size
bounds, including a batched version controlled by group, block and width parameters with
supporting arithmetic inequalities.
-/

module

public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions
public import P.Auxiliary.S.SignMatrixAndSortingCircuits
import P.Auxiliary.L.LayeredSortingAvailabilityComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2
open ReductionCalculus

theorem pair_reduction_of_card_le_two_pow (T k : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv]
    (hIndexJ : card J ≤ 2 ^ k) :
    ExactReduction (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (deductionProduct (Q := Q) (J := J) (CodeBit := Unit ⊕ CodeBit) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := exists_signed_consistency_reduction (CodeBit := CodeBit) (Kv := Kv) hIndexJ
  exact ((Reduces.abelianProd Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.DependsOnOneCoord.coord3 _, e⟩).lift_translation
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma layer_reduction_cost_bounds {G β L n d b τ₁ τ₂ : ℕ} (hGPos4 : 0 < G) (hBetaPos : 0 < β) (n0 : 0 < n)
    (hLPos6 : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at hLPos6)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ hBetaPos
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have hVTauOneLeEightVW : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have hGnTauTwoLeEightVW : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have hVWidthLeThreeVW : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have hGnTauTwoLeVW : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add hVTauOneLeEightVW hGnTauTwoLeEightVW),
    Nat.mul_le_mul_left L (add_le_add hVWidthLeThreeVW hGnTauTwoLeVW), Nat.mul_le_mul_left L P]

theorem layered_reduction_bounds {T G β L B n d b τ₁ τ₂ : ℕ} (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J]
    [Fintype CodeBit] [Fintype Kv] (hGPos4 : 0 < G) (hBetaPos : 0 < β) (hBPos : 0 < B) (hIndexJ : card J ≤ G * B * β)
    (hWitness : card CodeBit + card Kv + 1 ≤ L * d) (hb : L * d + card CodeBit + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    ExactReduction (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (deductionProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (both
        (flaggedConsistencyProduct (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (CodeBit := Fin τ₁) (Kv := Fin b))
        (flaggedConsistencyProduct (Q := Q × Fin L) (J := Fin (2 * (G * n))) (CodeBit := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have hCombinedBound := layer_reduction_cost_bounds (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) hGPos4 hBetaPos
    (by omega) (by omega) (by omega)
  have H := ((deduction_reduction (J := J) (CodeBit := CodeBit) (Kv := Kv) (L := L) (B := B) (sortingAvailable_of_le b d h1)
    (sortingAvailable_of_le ((β + 1) * b) d h2) hIndexJ (by omega) (by omega) hn).abelianProd Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.DependsOnOneCoord.coord3 _)
    (g' := pair2
      (productCopies (Q × Fin L × Fin (G + 1))
        (pairConsistencyIndicator (J := Fin (2 * (n * (β + 1)))) (CodeBit := Fin τ₁) (Kv := Fin b)))
      (productCopies (Q × Fin L)
        (pairConsistencyIndicator (J := Fin (2 * ((G + 1) * n))) (CodeBit := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [productCopies, pair2, prod_mul_distrib, Fintype.prod_prod_type]
  refine ExactReduction.mono ?_ ((Nat.mul_le_mul_left (card Q) hCombinedBound.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) hCombinedBound.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.lift_translation T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, flaggedConsistencyProduct, pair2, productCopies, prod_mul_distrib])⟩

end
end AuxiliaryTheory.SignedSumProduct
