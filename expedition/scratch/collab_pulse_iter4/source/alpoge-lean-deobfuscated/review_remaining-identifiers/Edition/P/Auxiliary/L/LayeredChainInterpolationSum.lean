/- Reading edition
Defines the threshold interpolation between two cell assignments across layers and proves
that a sum over consistent layer sequences with fixed endpoints collapses to a product of
per-column factors.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2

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

namespace LayeredLayout
variable (𝓛 : LayeredLayout)

def thresholdInterpolation (A B : 𝓛.CellAssignment) (t : Fin (𝓛.H + 2)) : 𝓛.CellAssignment :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma complement_eq_iff_agree_off_block (c : Fin (𝓛.H + 1)) (s s' : 𝓛.CellAssignment) :
    (𝓛.splitCellAssignment c s).2 = (𝓛.splitCellAssignment c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [splitCellAssignment, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma valid_path_iff_replacement_path (A B : 𝓛.CellAssignment) (sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) ↔
    sg = 𝓛.thresholdInterpolation A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.complement_eq_iff_agree_off_block c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [thresholdInterpolation]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.complement_eq_iff_agree_off_block c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [thresholdInterpolation]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [thresholdInterpolation, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma sum_replacement_paths_eq_prod (A B : 𝓛.CellAssignment) (G : Fin (𝓛.H + 1) → 𝓛.ColumnAssignment → 𝓛.ColumnAssignment → LaurentPoly) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment, indicator2 (sg 0 = A) * indicator2 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.splitCellAssignment c (sg c.castSucc)).1 (𝓛.splitCellAssignment c (sg c.succ)).1 *
        indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) =
      ∏ c, G c (𝓛.splitCellAssignment c A).1 (𝓛.splitCellAssignment c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prod_boolIndicator, ← mul_assoc, mul_right_comm,
    indicator_mul, indicator_mul, bool_indicator_congr (𝓛.valid_path_iff_replacement_path A B sg)]
  rw [sum_indicator_eq_mul_right]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [splitCellAssignment, thresholdInterpolation]
end LayeredLayout

end
end AuxiliaryTheory.SignedSumProduct
