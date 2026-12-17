/- Reading edition
Under a true-bit weight bound hypothesis, bounds Hamming weights of mask and slot
coordinates by twice the paired flag counts, decomposes tagged weights, and combines these
into a total size budget inequality for nonzero terms.
-/

module

public import P.Auxiliary.W.WeightClassCompressionStructure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J CodeBit T T' : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype T']
  {A : FourVertexGadgets x w} (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 : CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w)
  (e : (Option (MaskIndex x) ⊕ squareCoords x) ⊕ T ↪ T')

def HasTrueBitWeightBound : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F), hasOppositePairs (fun j k => c (j, k)) →
  ∀ z y, paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * pairedFlagCount y b

lemma wt_le_twice_paired_wt {c : J → Bool ⊕ CodeBit → F} {π : J → J} (h : isPairingInvolution c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {paddedTensor} {c : J → Bool ⊕ CodeBit → F} {m : J → CombinedMaskIndex x → F} {Y : squareCoords x → MaskPayloadIndex J T x w → F}
  {f₁ f₂ : Bool × TriBits J x → F}
lemma IsValidTaggedAssignment.mask_weight_le_first_flags (h : IsValidTaggedAssignment paddedTensor c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [sum_wt_comm]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, hWitness, sum_wt_comm (I := J), h.one, wt_first_weight_flags]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => wt_le_twice_paired_wt (chosen_pairing_is_involution c h.valid5) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma IsValidTaggedAssignment.true_bit_weight_le_second_flags (h5 : HasTrueBitWeightBound paddedTensor) (h : IsValidTaggedAssignment paddedTensor c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, wt_second_weight_flags]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (pairing_after_activity_replacement (L := Unit) (chosen_pairing_is_involution c h.valid5) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [weight_prod_eq_sum_weights]; exact (sum_congr rfl fun j _ => sum_wt_comm _).trans sum_comm

lemma wt_tagged_true_column (z : CombinedInputIndex J CodeBit T x w → F) : wt (fun j => taggedConsistencyRows intervalProjection2 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [wt_sum_type, weight_prod_eq_sum_weights, weight_prod_eq_sum_weights, Fintype.sum_option]; rfl

lemma sum_directional_allowances_le (h1 : HasSparseSupport A) (h5 : HasTrueBitWeightBound paddedTensor) {N : ℕ} (hN : card J ≤ N) {z : CombinedInputIndex J CodeBit T x w → F}
    (h : combinedStageValue A paddedTensor z * pairConsistencyIndicator (taggedConsistencyRows intervalProjection2 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, transferWeightOffset x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => taggedConsistencyRows intervalProjection2 em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := constraints_of_combined_ne_zero _ intervalProjection2 em e h1 h
  have hLProp := L.mask_weight_le_first_flags
  have hTrueBitWeightLe := L.true_bit_weight_le_second_flags h5
  have ha := weaken_factorial_parameter fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have hwNonneg : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at hLProp hTrueBitWeightLe ha hN
  rw [wt_tagged_true_column]; push_cast
  simp only [transferWeightOffset, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at hLProp hTrueBitWeightLe p ⊢
  nlinarith [mul_le_mul_of_nonneg_right hLProp hwNonneg,
    mul_le_mul_of_nonneg_right hTrueBitWeightLe (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha hwNonneg, mul_le_mul_of_nonneg_right hN hwNonneg,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hwNonneg,
    mul_nonneg hwNonneg p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) hwNonneg) p]
end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
