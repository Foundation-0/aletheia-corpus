/- Reading edition
Defines the core sum over row factors and translated pieces, and combines per-row and
per-coordinate cut-weight estimates under pairing and admissibility hypotheses to bound
the core weight on each side.
-/

module

public import P.Auxiliary.L.LabeledTensorBatchedBoxRepresentation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J CodeBit T : Type} [Fintype J] [Fintype CodeBit] [Fintype T]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (c : J → Bool ⊕ CodeBit → F)

abbrev BaseInputIndex (J CodeBit : Type) (x w : ℕ) := J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w) ⊕ Bool × J × BlockCoordinate x w
def HasPairedWeightBound : Prop := ∀ h a m,
  CutOutInWeight2 (Sum.elim (fun q : Bool × (BlockCoordinate x w ⊕ TaggedSlotIndex x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × BlockCoordinate x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def transferWeightOffset (x w : ℕ) (α : J × TransferRowIndex (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def HasTranslatedWeightBound (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F), hasOppositePairs (fun j k => c (j, k))
    →
  ∀ α : J × TransferRowIndex (x + 1) → F, CutOutInWeight2 (fun r : J × BlockCoordinate κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + transferWeightOffset x w α)
    fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator
        y)
def Core (m : J → CombinedMaskIndex x → F) (α : squareCoords x → J × TransferRowIndex (x + 1) → F) (z : BaseInputIndex J CodeBit x w → F) : LaurentPoly :=
  ∑ σ : J × TaggedSlotIndex x w → F, (∑ θ : J → MaskIndex x × Fin w → F, indicator2 (∀ j, θ j = θ (partner2 c j)) *
    localFactorProduct A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, indicator2 (∀ j, Y (j, .inl (.inl true)) = α κ j) * (translateWitt paddedTensor c m (fun j q => σ (j, q)) κ Y *
        pairConsistencyIndicator Y)

lemma cut_out_block_equality {Λ : Type} (sd : Λ → Bool) (r : Bool × BlockCoordinate x w → Λ) : CutOutInWeight2 sd (x * w) fun z => equalHalvesIndicator fun q
    => z (r q) := by
  refine ((CutOutInWeight2.abelianProd fun k : BlockCoordinate x w => CutOutInWeight2.coord_eq_indicator (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : BlockCoordinate x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [equalHalvesIndicator, prod_boolIndicator]

def selectSide (h : Bool) : BaseInputIndex J CodeBit x w ⊕ J × TaggedSlotIndex x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def exists_rounded_average (h : Bool) (m : CombinedMaskIndex x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def rowFactor (m : J → CombinedMaskIndex x → F) (z : BaseInputIndex J CodeBit x w ⊕ J × TaggedSlotIndex x w → F) (j : J) (θ : MaskIndex x × Fin w → F) : LaurentPoly
    :=
  squareInterp A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A paddedTensor c} {π : J → J} {m : J → CombinedMaskIndex x → F}
lemma cut_out_inactive_row_sum (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight2 (selectSide c h) (exists_rounded_average h (m j) w) fun y => ∑ θ, rowFactor A c m y j θ := by
  refine (((CutOutInWeight2.abelianProd fun q : TaggedSlotIndex x w => CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side (sd := selectSide c h) (T := fun y => indicator2 (y (.inr (j,
      q)) = 0))
      (selectSide c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (cut_out_block_equality (selectSide c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [exists_rounded_average, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [rowFactor, squareInterp, a, z, prod_boolIndicator, funext_iff]
    · intro θ n
      simp only [rowFactor, squareInterp, if_neg a, z]
      rw [bool_indicator_of_false fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma cut_out_paired_row_sum (h0 : TrueBranchIndependent A) (h2 : HasPairedWeightBound A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight2 (selectSide c h) (exists_rounded_average h (m j) w + exists_rounded_average h (m j') w) fun y => ∑ θ, rowFactor A c m y j θ * rowFactor A
            c m y j' θ := by
  obtain ⟨boundExponent, hkAddTwo, hLower, hFirstTerm⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).reindex2 (propEquiv := selectSide c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (cut_out_block_equality (selectSide c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [selectSide, hkAddTwo, hFirstTerm]
  · rw [← e]; simp only [exists_rounded_average]; linarith
  · simp only [rowFactor, squareInterp, if_pos boundExponent, if_pos hkAddTwo, if_pos hLower, if_neg hFirstTerm, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma cut_out_translated_factor_sum (h3 : HasTranslatedWeightBound paddedTensor γ) (h : Bool) (κ : squareCoords x) (v : hasOppositePairs fun j k => replaceActivityBit c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × TransferRowIndex (x + 1) → F) : CutOutInWeight2 (selectSide c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + transferWeightOffset x w α else 0)
      fun y => ∑ Y, indicator2 (∀ j, Y (j, .inl (.inl true)) = α j) * (translateWitt paddedTensor c m (fun j q => y (.inr (j,
          q))) κ Y * pairConsistencyIndicator Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (replaceActivityBit c fun j => m j (.inr κ)) v α).reindex2 (propEquiv := selectSide c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [selectSide, replaceActivityBit, hκ]
  · rw [if_neg hκ]
    exact CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side false fun y y' hy => by
      simp only [translateWitt, fun p : J × BlockCoordinate κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [selectSide, hκ])]

lemma row_and_slot_weight_bound (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, exists_rounded_average h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (sum_wt_comm fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [weight_eq_sum_single_bit_encodings, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [exists_rounded_average, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma cut_out_core (h0 : TrueBranchIndependent A) (h2 : HasPairedWeightBound A) (h3 : HasTranslatedWeightBound paddedTensor γ) (v : hasOppositePairs c) (z : ∀ j, AdmissibleMask (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (partner2 c j)) (α : squareCoords x → J × TransferRowIndex (x + 1) → F) (h : Bool) :
    CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, transferWeightOffset x w (α (h, κ))) (Core A paddedTensor c m
          α) := by
  have hCompat := chosen_pairing_is_involution c v
  have hP : ∀ j : {j // DegreeCompatible c j}, CutOutInWeight2 (selectSide c h)
      (exists_rounded_average h (m j) w + if partner2 c j.1 = j.1 then 0 else exists_rounded_average h (m (partner2 c j)) w)
      fun y => ∑ θ, rowFactor A c m y j θ * if partner2 c j.1 = j.1 then 1 else rowFactor A c m y (partner2 c j) θ
          :=
    fun j => if n : partner2 c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using cut_out_inactive_row_sum h (fixed_point_inactive hCompat n) ((z j).1 (fixed_point_inactive
          hCompat n))
    else by simpa only [if_neg n] using cut_out_paired_row_sum h0 h2 h (paired_activity_and_side_bits hCompat n j.2) (e j)
  have ha := row_and_slot_weight_bound (m := m) (w := w) h fun j => (z j).2.1 h
  refine (CutOutInWeight2.sum2 (sd := Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
    (fun q : J × TaggedSlotIndex x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((CutOutInWeight2.abelianProd hP).mul
      (CutOutInWeight2.abelianProd fun κ => cut_out_translated_factor_sum h3 h κ ((pairing_after_activity_replacement (L := Unit) (b := fun j => m j (.inr κ)) hCompat fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (branchSelector (pairing_involution_side_properties hCompat) fun j => rowFactor A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (pairing_involution_side_properties hCompat) fun j => exists_rounded_average h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
