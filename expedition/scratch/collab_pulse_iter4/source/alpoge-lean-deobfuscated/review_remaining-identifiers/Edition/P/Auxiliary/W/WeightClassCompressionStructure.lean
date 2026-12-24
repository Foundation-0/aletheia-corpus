/- Reading edition
Packs auxiliary assignments into combined inputs and factors the combined stage value with
consistency. Shows nonzero terms satisfy a compression structure, then sums out
auxiliaries under fixed false bits to bound the resulting family.
-/

module

public import P.Auxiliary.C.CombinedStageConsistencyRows

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w)
  (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

def HasFixedFalseBits : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F), hasOppositePairs (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def packFirstAux (m : J → CombinedMaskIndex x → F) (θ : J → MaskIndex x × Fin w → F) (σ : J × TaggedSlotIndex x w → F)
    (f : Bool × TriBits J x → F) : FirstAuxIndex J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def packSecondAux (Y : squareCoords x → MaskPayloadIndex J T x w → F) (f : Bool × TriBits J x → F) : SecondAuxIndex J T x w → F :=
  Sum.elim (fun q => Y q.1 q.2) f

lemma sum_first_aux_eq (G : (FirstAuxIndex J x w → F) → LaurentPoly) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (packFirstAux m θ σ f) := by
  exact (Fintype.sum_equiv ⟨fun p : (J → CombinedMaskIndex x → F) × (J × TaggedSlotIndex x w → F) × (J → MaskIndex x × Fin w → F) ×
      (Bool × TriBits J x → F) => packFirstAux p.1 p.2.2.1 p.2.1 p.2.2.2,
      fun a => (fun j k => a (.inl (j, .inl (.inl k))), fun q => a (.inl (q.1, .inr q.2)),
        fun j k => a (.inl (j, .inl (.inr k))), fun q => a (.inr q)),
      fun _ => rfl, fun a => funext fun q => by rcases q with ⟨j, (k | k) | k⟩ | q <;> rfl⟩ _ G
      fun _ => rfl).symm.trans (by simp only [Fintype.sum_prod_type]; rfl)
lemma sum_second_aux_eq (G : (SecondAuxIndex J T x w → F) → LaurentPoly) : ∑ a, G a = ∑ Y, ∑ f, G (packSecondAux Y f) :=
  (sum_sum_elim G).trans (sum_uncurry fun Y => ∑ f, G (packSecondAux Y f))

lemma combined_consistency_factorization (h1 : HasSparseSupport A) (z : CombinedInputIndex J CodeBit T x w → F) : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z) =
    indicator2 ((fun q => z (.inr (.inr q))) = secondWeightFlags fun κ k => z (.inr (.inl (κ, k)))) *
    (firstFlagIndicator (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (indicator2 (hasOppositePairs (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (partner2 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j,
          .inl k))))) *
      localFactorProduct A (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, translateWitt paddedTensor (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        pairConsistencyIndicator fun k => z (.inr (.inl (κ, k))))) := by
  rw [combinedStageValue, tagged_pair_consistency_eq, mul_assoc, mul_assoc, labeled_tensor_consistency_factor paddedTensor intervalProjection2 em h1]

structure IsValidTaggedAssignment (c : J → Bool ⊕ CodeBit → F) (m : J → CombinedMaskIndex x → F) (Y : squareCoords x → MaskPayloadIndex J T x w → F)
    (f₁ f₂ : Bool × TriBits J x → F) : Prop where
  valid5 : hasOppositePairs c
  ok : ∀ j, AdmissibleMask (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (partner2 c j)
  one : f₁ = firstWeightFlags c m
  two : f₂ = secondWeightFlags Y
  tr : ∃ σ, ∀ κ, translateWitt paddedTensor c m σ κ (Y κ) * pairConsistencyIndicator (Y κ) ≠ 0

lemma constraints_of_combined_ne_zero (h1 : HasSparseSupport A) {z : CombinedInputIndex J CodeBit T x w → F} (h : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z) ≠ 0) :
    IsValidTaggedAssignment paddedTensor (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
      (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q))))
      fun q => z (.inr (.inr q)) := by
  rw [combined_consistency_factorization paddedTensor intervalProjection2 em e h1] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨h₂, h₁, ⟨hWitness, hΦ⟩, hP⟩ := h
  have hWitness := of_indicator_ne_zero hWitness
  exact ⟨hWitness.1, fun j => (constraints_of_product_ne_zero h1 hΦ j).1, fun j => funext fun k => congrFun (hWitness.2 j) (.inl k),
    of_indicator_ne_zero h₁,
    of_indicator_ne_zero h₂, _, fun κ => prod_ne_zero_iff.1 hP κ (mem_univ _)⟩

lemma IsValidTaggedAssignment.second_flags_eq_of_true_bits_eq (h4 : HasFixedFalseBits paddedTensor) {c : J → Bool ⊕ CodeBit → F} {m : J → CombinedMaskIndex x → F}
    {Y Y' : squareCoords x → MaskPayloadIndex J T x w → F} {f₁ f₂} (h : IsValidTaggedAssignment paddedTensor c m Y f₁ f₂) {σ}
    (h' : ∀ κ, TaggedPairConsistency.translateWitt paddedTensor c m σ κ (Y' κ) * pairConsistencyIndicator (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = secondWeightFlags Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]; funext ⟨b, q⟩
  rcases q with j | ⟨κ, j, r⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (slot_mask_pairing_consistency (L := Unit) (chosen_pairing_is_involution c h.valid5) h.ok h.eq κ).1
  show Y κ _ * Y κ _ = Y' κ _ * Y' κ _
  rw [a, hρ _ _ (h₀ κ) (j, r, b), hρ _ _ (h' κ) (j, r, b)]

lemma supported_fiber_sum_eq_core (h1 : HasSparseSupport A) (h4 : HasFixedFalseBits paddedTensor) {z₀ : CombinedInputIndex J CodeBit T x w → F}
    (h : combinedStageValue A paddedTensor z₀ * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z₀) ≠ 0)
    (z : BaseInputIndex J CodeBit x w → F) :
    ∑ a₁, ∑ a₂, indicator2 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (selectedCoordinate q)) = fun q => z₀ (selectedCoordinate q)) *
      (combinedStageValue A paddedTensor (Sum.elim (Sum.elim z a₁) a₂) * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e (Sum.elim (Sum.elim z a₁) a₂))) =
    indicator2 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A paddedTensor (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := constraints_of_combined_ne_zero paddedTensor intervalProjection2 em e h1 h
  have key : ∀ m θ σ f₁ (Y : squareCoords x → MaskPayloadIndex J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (packFirstAux m θ σ f₁)) (packSecondAux Y f₂) (selectedCoordinate q)) = fun q => z₀ (selectedCoordinate q)) ↔
      f₂ = (fun q => z₀ (.inr (.inr q))) ∧
      f₁ = (fun q => z₀ (.inl (.inr (.inr q)))) ∧
      m = (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      (fun j k => z (.inl (j, .inl k))) = (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true)))) := by
    intros
    simp only [funext_iff, Sum.forall, Prod.forall, selectedCoordinate, packFirstAux, packSecondAux, Sum.elim_inl, Sum.elim_inr]
    tauto
  simp only [sum_first_aux_eq, sum_second_aux_eq, key]
  simp only [combined_consistency_factorization paddedTensor intervalProjection2 em e h1, Sum.elim_inl, Sum.elim_inr, packFirstAux, packSecondAux, firstFlagIndicator]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  · simp only [hc, ← indicator_mul, mul_assoc, ← mul_sum, sum_indicator_eq_mul_right, boolIndicator_true, one_mul, Core]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_prod_pi, sum_mul_sum]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib (f := fun _ => indicator2 _), prod_boolIndicator, bool_indicator_of_true L.one, bool_indicator_of_true L.valid5,
      bool_indicator_congr (forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j)))]
    by_cases a : ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true))))
    · rcases eq_or_ne (∏ κ, translateWitt paddedTensor c m (fun j k => σ (j, k)) κ (Y κ) * pairConsistencyIndicator (Y κ)) 0 with n | n
      · simp only [n, mul_zero]
      rw [bool_indicator_of_true (L.second_flags_eq_of_true_bits_eq paddedTensor h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]; ring
    · simp only [bool_indicator_of_false a, zero_mul, mul_zero]
  · simp only [hc, false_and, and_false, boolIndicator_false, zero_mul, sum_const_zero]

lemma cut_out_coordinate_fiber_sum (h0 : TrueBranchIndependent A) (h1 : HasSparseSupport A) (h2 : HasPairedWeightBound A) (h3 : HasTranslatedWeightBound paddedTensor γ) (h4 : HasFixedFalseBits paddedTensor)
    (ν : IsPlaneNorm J CodeBit x → F)
    (h : Bool) : CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ +
        ∑ κ, transferWeightOffset x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : BaseInputIndex J CodeBit x w → F => ∑ a₁, ∑ a₂,
        indicator2 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (selectedCoordinate q)) = ν) *
        (combinedStageValue A paddedTensor (Sum.elim (Sum.elim z a₁) a₂) *
          pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases hν : ∃ z₀ : CombinedInputIndex J CodeBit T x w → F, (fun q => z₀ (selectedCoordinate q)) = ν ∧
    combinedStageValue A paddedTensor z₀ * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z₀) ≠ 0
  · obtain ⟨z₀, rfl, hz⟩ := hν
    have L := constraints_of_combined_ne_zero paddedTensor intervalProjection2 em e h1 hz
    refine (((CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side (T := fun z : BaseInputIndex J CodeBit x w → F => indicator2 ((fun j k => z (.inl (j, .inl k))) =
      fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))) false fun z z' H => ?_).mul
      (cut_out_core h0 h2 h3 L.valid5 L.ok L.eq
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
      (zero_add _).le).congr fun z => supported_fiber_sum_eq_core paddedTensor intervalProjection2 em e h1 h4 hz z
    exact congrArg (fun c => indicator2 (c = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))))
      (funext₂ fun j k => H _ rfl)
  · refine CutOutInWeight2.topPath.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
    by_contra H
    exact hν ⟨Sum.elim (Sum.elim z a₁) a₂, of_indicator_ne_zero (left_ne_zero_of_mul H), right_ne_zero_of_mul H⟩

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
