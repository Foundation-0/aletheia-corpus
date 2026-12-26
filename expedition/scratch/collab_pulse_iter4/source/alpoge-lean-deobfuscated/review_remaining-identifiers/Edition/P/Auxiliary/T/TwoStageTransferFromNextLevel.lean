/- Reading edition
Defines a two-stage transfer property for tagged inputs with block coordinates and shows
it follows, for a suitable constant, from a tagged gadget together with paired flag
transfers at the next level.
-/

module

public import P.Auxiliary.P.PairedFlagTransfer
import P.Auxiliary.C.CombinedStageSizeBounds
import P.Auxiliary.T.TrueBitWeightBoundEstimates
import P.Auxiliary.A.AuxiliaryIndexCardinalityBounds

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
variable [Val]

abbrev TwoStageInput (J CodeBit : Type) (x w : ℕ) := J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w) ⊕ Bool × J × BlockCoordinate x w

def HasTwoStageTransfer (D i : ℕ) (p : GadgetParams) (x w s C : ℕ) : Prop :=
  ∀ (J CodeBit : Type) [Fintype J] [Fintype CodeBit] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card CodeBit ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' TriBits IsPlaneNorm : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype TriBits)
    (_ : Fintype IsPlaneNorm)
    (F₁ : (TwoStageInput J CodeBit x w → F) → (A₁ → F) → LaurentPoly) (paddedTensor : ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → LaurentPoly)
    (r : ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → TriBits → A₁) (f₂ : Bool → TriBits → A₂) (nm : ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → IsPlaneNorm → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card TriBits ≤ C * N ∧ card IsPlaneNorm ≤ C * N * (τ + 1) ∧
    hasSizeBound (C * N * (s + w)) paddedTensor ∧ (∀ z, VarsInRange i (i + 2) (paddedTensor z) ∧ norm2 D (paddedTensor z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, DependsOnOneCoord (r · j)) ∧
    batchedBoxRep D i p N (C * N * w) (fun z : TwoStageInput J CodeBit x w → F => pairConsistencyIndicator (fun j => z (.inl j)) *
      indicator2 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c => wt fun j => a (f₁ c j)) ∧
    batchedBoxRep D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (TwoStageInput J CodeBit x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => paddedTensor (Sum.elim (Sum.elim z.1 z.2) a) * pairConsistencyIndicator (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
        (b h)
        fun z : TwoStageInput J CodeBit x w → F => ∑ a₁, ∑ a₂, indicator2 (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (paddedTensor (Sum.elim (Sum.elim z a₁) a₂) * pairConsistencyIndicator (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → paddedTensor z * pairConsistencyIndicator (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open TaggedPairConsistency in
theorem two_stage_transfer_of_next_level (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : GadgetParams) (w s : ℕ), HasTaggedGadget D i p x w s →
    (∀ x' ≤ x + 1, HasPairedFlagTransfer D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → HasTwoStageTransfer D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s hR hT J CodeBit _ _ N k τ hBound hNLeK hScaledK hParameterAux hw => ?_⟩
  have hLinearAddCOneBound : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le (x ^ 2 * C₁), Nat.zero_le (x * C₁)]
  have hHundredSqBound : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  set C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  have hFiveMulXAddTwoLeC : 5 * (x + 2) ≤ C := by nlinarith [add_two_le_square (x := x)]
  have hCAddTauLeW : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have hThreeXAddSevenLeW : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, hASpec, hA, h0, h1, h2, h3⟩ := hR
  choose paddedTensor hpc hAtomCount2 hc using fun κ : Fin (x + 2) => hT κ (Nat.le_of_lt_succ κ.2) J CodeBit N k τ hBound hNLeK
    hScaledK hParameterAux ((Nat.mul_le_mul_right (τ + 1) (by omega : C₁ ≤ C)).trans hw)
  have hPaddedTensorBound : HasTranslatedWeightBound paddedTensor (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α =>
    ((hc κ c v).2.2.2 α).mono (by push_cast [transferWeightOffset]; linarith)
  obtain ⟨codeBitEmbedding⟩ : Nonempty (CodeBit ↪ Fin (τ + C₁)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (CombinedMaskIndex x ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (MaskIndex x) ⊕ squareCoords x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨FirstAuxIndex J x w, SecondAuxIndex J _ x w, ConsistencyRowIndex J x, TriBits J x, IsPlaneNorm J CodeBit x, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, firstStageValue A, combinedStageValue A paddedTensor, taggedConsistencyRows codeBitEmbedding em e, (.inr <| Prod.mk · ·),
    (.inr <| Prod.mk · ·), fun z q => z (selectedCoordinate q), (card_aux_indices_add_le hBound hThreeXAddSevenLeW (by omega)).trans (by gcongr),
    card_consistency_row_index_le hBound, (card_weight_flag_index_le hBound).trans (by gcongr), (card_selected_index_le hBound hScaledK).trans (by gcongr),
    of_size_le (auxiliary_space_combined_stage hASpec hpc) (quadratic_base_le_power hBound hThreeXAddSevenLeW), fun z => (combined_stage_range_and_norm hA hAtomCount2 z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (combined_box_parameters_le hBound).1)),
    tagged_rows_depend_on_one_coord codeBitEmbedding em e, (first_stage_batched_box_rep h0 h1 h2).mono hBound (Nat.zero_le _), (second_stage_batched_box_rep paddedTensor codeBitEmbedding em e h1 hA
      fun κ c v => (hc κ c v).1).mono (by rw [card_direction_slot]; nlinarith) (combined_box_parameters_le hBound).2,
    selected_eq_implies_rows_and_flags_eq codeBitEmbedding em e, fun ν => ⟨_,
      fun h => cut_out_coordinate_fiber_sum paddedTensor codeBitEmbedding em e h0 h1 h3 hPaddedTensorBound (fun κ c v => (hc κ c v).2.2.1) ν h,
      fun z hz hZCondition => ?_⟩⟩
  subst hz
  have hb := sum_directional_allowances_le codeBitEmbedding em e h1 (fun κ c v => (hc κ c v).2.1) hBound hZCondition
  rw [Fintype.sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end
end AuxiliaryTheory.SignedSumProduct
