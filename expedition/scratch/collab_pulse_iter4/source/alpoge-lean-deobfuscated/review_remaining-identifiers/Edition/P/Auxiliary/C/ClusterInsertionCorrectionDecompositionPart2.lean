/- Reading edition
Splits the auxiliary tensor for inserting one cluster into the inserted growth tensor plus
per-grade corrections, bounds each part, and combines these estimates to bound the
inserted tensor's valuation.
-/

module

public import P.Auxiliary.E.EmptyComponentTensorEntropyBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X)
  (T₀ : StructuralData B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def fixedGradeFactor (ι : Z₀) :
    ∀ p, CombinedTensorIndex Z₀ W₀ X X₀ t → sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p → ℚ :=
  growthFactor t (IsGradeExposed (insert i H)) (IsSelected (insert i H)) fun q z => if auxClass D q = some i then ι else z
    (auxNode D q)

def imported_height_final_tail : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (fun h : CombinedTensorIndex Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => fixedGradeFactor t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def gradeCorrection (ι : Z₀) : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (wt t T T₀ (drop s (D.nodeOfIndex i) ι)) (fixedGradeFactor t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem weight_drop_eq (b : B) (ι : Z₀) (h : CombinedTensorIndex Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = indicator2 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← boolIndicator_and]
  congr 2
  refine boolIndicator_congr ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem grade_active_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    IsGradeExposed (insert i H) q ↔ auxClass D q = some i ∨ IsGradeExposed H q := by
  rw [IsGradeExposed, IsGradeExposed, selected_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem fixedGradeFactor_off_component (ι : Z₀) {q : Q D} (hq : auxClass D q ≠ some i) (h : CombinedTensorIndex Z₀ W₀ X X₀ t)
    (x : SampleDomain Z₀ W₀ t) :
    fixedGradeFactor t H i ι (.inr q) h x =
      growthFactor t (IsGradeExposed H) (IsSelected H) (fun q z => z (auxNode D q)) (.inr q) h x := by
  simp [fixedGradeFactor, growthFactor, grade_active_insert_iff, selected_insert_iff, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem fixedGradeFactor_on_component (ι : Z₀) {q : Q D} (hq : auxClass D q = some i) (h : CombinedTensorIndex Z₀ W₀ X X₀ t)
    (x : SampleDomain Z₀ W₀ t) :
    fixedGradeFactor t H i ι (.inr q) h x = indicator2 (q.isLeft → x.1.2 = h.1.2.2 (auxNode D q)) * indicator2 (x.1.1 = ι) *
      (post t q (readCoordinate t q (h.2 ι)) x.2.2 *
        indicator2 (∀ ι', ι' ≠ ι → x.2.1 ι' = readCoordinate t q (h.2 ι'))) := by
  simp [fixedGradeFactor, growthFactor, gen, singleCoordinateWeight, box_coord_of_active t (selected_insert_iff.2 (.inl hq)), hq, grade_active_insert_iff]

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem auxiliary_eq_insert_add_corrections : imported_height_final_tail t T T₀ s H i = growthTensor t T T₀ s (insert i H) + ∑ ι, gradeCorrection t T T₀ s H i ι := by
  funext x
  simp only [imported_height_final_tail, growthTensor, gradeCorrection, weightedProductSum, Pi.add_apply, Finset.sum_apply, weight_drop_eq,
    Fintype.sum_prod_type (α₁ := CombinedTensorIndex Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, fixedGradeFactor t H i (h.1.2.1 (D.nodeOfIndex i)) p h (x p) =
      ∏ p, growthFactor t (IsGradeExposed (insert i H)) (IsSelected (insert i H)) (fun q z => z (auxNode D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [fixedGradeFactor, growthFactor]
    split_ifs with hq <;> simp [node_eq hD, hq]
  rw
    [← hn, ← sum_boolIndicator_eq_mul_rev (h.1.2.1 (D.nodeOfIndex i)) fun ι => wt t T T₀ s h * ∏ p, fixedGradeFactor t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.nodeOfIndex i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem factor_before_insertion {q : Q D} (hq : auxClass D q = some i) (h : CombinedTensorIndex Z₀ W₀ X X₀ t) (x : SampleDomain Z₀ W₀ t) :
    growthFactor t (IsGradeExposed H) (IsSelected H) (fun q z => z (auxNode D q)) (.inr q) h x =
      indicator2 (q.isLeft → x.1.2 = h.1.2.2 (auxNode D q)) * indicator2 (x.2.1 = fun ι => readCoordinate t q (h.2 ι)) := by
  simp only [growthFactor, gen]
  rw [indexed_box_of_inactive t (not_selected_of_class_not_mem hi hq),
    boolIndicator_of_true fun h' => absurd h' (not_exposed_of_class_not_mem hD hi hq), mul_one]

theorem auxiliary_ratRestricts_tensor_copy [Nonempty Z₀] :
    RatRestricts (imported_height_final_tail t T T₀ s H i)
      (tensor2 (growthTensor t T T₀ s H) (equalityTensor Z₀ (indexSet V fun q => auxClass D q = some i))) := by
  rw [imported_height_final_tail, growthTensor, equalityTensor, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.reindex4 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [fixedGradeFactor, growthFactor]
  by_cases hq : auxClass D q = some i
  · refine Loc.sum2 (fun y (k : CoordinatePair t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, fixedGradeFactor_on_component t H i _ hq, factor_before_insertion t hD hi hq, inr_mem_indexSet_iff, hq,
      true_implies, indicator_update_eq]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (readCoordinate t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [boolIndicator_of_false hk]
    · simp [boolIndicator_of_false hy]
  · exact Loc.reindex4 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [fixedGradeFactor_off_component t H i h.2 hq, hq]

theorem correction_tensor_ratRestricts (ι : Z₀) : RatRestricts (tensor2 (gradeCorrection t T T₀ s H i ι) (selectedBoxTensor t V ∅))
    (tensor2 (selectedBoxTensor t V {i}) (growthTensor t T T₀ (drop s (D.nodeOfIndex i) ι) H)) := by
  rw [gradeCorrection, selectedBoxTensor, selectedBoxTensor, growthTensor, tensor_weightedProductSum, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (swapAssignmentsEquiv t fun _ => only (D.nodeOfIndex i) ι) (fun h => ?_) fun p => ?_
  · simp only [swapAssignmentsEquiv, Equiv.coe_fn_mk, mul_one, one_mul, weight_drop_eq]
    by_cases hz : h.1.1.2.1 (D.nodeOfIndex i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.nodeOfIndex i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, swapNodeAssignments, hl]
  rcases p with v | q
  · exact Loc.reindex4 (fun x => (x.2, x.1)) fun h _ x => by simp [fixedGradeFactor, growthFactor, selectedBoxFactor, swapAssignmentsEquiv]
  by_cases hn : auxNode D q = D.nodeOfIndex i
  · have hc : only (D.nodeOfIndex i) ι (auxNode D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => indicator2 (auxClass D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : auxClass D q = some i
    · simp [fixedGradeFactor_on_component t H i ι hq, selectedBoxFactor, swapAssignmentsEquiv, hq, factor_before_insertion    t hD hi hq, read_coordinate_swap_fst, hc,
        read_swap_family_eq_update t _ _ q hc, indicator_update_eq_update, box_coord_of_inactive                     t (not_selected_empty q),
        box_coord_of_active t (selected_singleton_iff.2 hq)]
      ring
    have hImageNeIota : h.1.1.2.1 (auxNode D q) ≠ ι := by
      rw [hn]; exact of_boolIndicator_ne_zero (left_ne_zero_of_mul (by            rwa [mul_one, weight_drop_eq] at hS))
    have key := indexed_box_update_other t (IsSelected H q) q hImageNeIota (fun ι' =>     readCoordinate t q (h.1.2 ι')) x.1.2.1 x.2.1
      (readCoordinate t q h.2) x.1.2.2
    beta_reduce at key
    simp [fixedGradeFactor_off_component t H i ι hq, selectedBoxFactor, swapAssignmentsEquiv, growthFactor, gen,    hq, read_coordinate_swap_fst, hc,
      read_swap_family_eq_update t _ _ q hc, box_coord_of_inactive t (not_selected_empty                     q), box_coord_of_inactive t
        (hq ∘ selected_singleton_iff.1)]
    linear_combination (-(indicator2 (q.isLeft → x.1.1.2 = h.1.1.2.2 (auxNode D q)) *
      indicator2 (IsGradeExposed H q → x.1.1.1 = h.1.1.2.1 (auxNode D q)))) * key
  · have hq : auxClass D q ≠ some i := fun e => hn (node_eq hD e)
    have hc : only (D.nodeOfIndex i) ι (auxNode D q) = none := by simp [only, hn]
    exact Loc.reindex4 (fun x => (x.2, x.1)) fun h _ x => by
      simp [fixedGradeFactor_off_component t H i ι hq, selectedBoxFactor, swapAssignmentsEquiv, growthFactor, read_coordinate_swap_fst, hc,
        read_swap_family_of_none t _ _ q hc, box_coord_of_inactive t (not_selected_empty q), box_coord_of_inactive t
          (hq ∘ selected_singleton_iff.1)]
      ring

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, growthTensor t T T₀ s H ≠ 0 → F.val (mkLabeled (growthTensor t T T₀ s H) (D.extendedPositions y)) ≤ U)
include hU

theorem val_auxiliary_le [Nonempty Z₀] (h0 : imported_height_final_tail t T T₀ s H i ≠ 0) :
    F.val (mkLabeled (imported_height_final_tail t T T₀ s H i) (D.extendedPositions y)) ≤
      U + halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := auxiliary_ratRestricts_tensor_copy t T T₀ s hD hi
  have hn : growthTensor t T T₀ s H ≠ 0 := fun e => hr.ne_zero_of_ne_zero h0 (by rw [e]; funext; simp [tensor2])
  refine (F.upper_companion hr _).trans ((F.val_prod_le_add _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [val_copy, extendedPositions_image_indexSet]
  exact mul_le_mul_of_nonneg_right (halfPerimeter_component_indices_le hD i) (Real.log_natCast_nonneg _)

theorem val_gradeCorrection_le (ι : Z₀) (h0 : gradeCorrection t T T₀ s H i ι ≠ 0) :
    F.val (mkLabeled (gradeCorrection t T T₀ s H i ι) (D.extendedPositions y)) ≤ U - t.componentEntropy i := by
  have hr := correction_tensor_ratRestricts t T T₀ s hD hi ι
  have he := empty_component_tensor_ne_zero (V := V) t
  have h1 := (F.upper_companion hr (D.extendedPositions y)).trans (F.val_prod_le_add _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [val_singleton_le_sub_componentEntropy t hD F y i, sum_nodeEntropy_le_val_empty t F y,
    hU _ fun e => hr.ne_zero_of_ne_zero (tensor_ne_zero h0 he) (by rw [e]; funext; simp [tensor2])]

theorem val_insert_component_le [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.halfSupportIntegral (D.extendedPositions y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.componentEntropy i) (h0 : growthTensor t T T₀ s (insert i H) ≠ 0) :
    F.val (mkLabeled (growthTensor t T T₀ s (insert i H)) (D.extendedPositions y)) ≤
      U + halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hGValueLeG : F.g (D.extendedPositions y) ≤ G := (F.g_le_half_support_integral _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (halfPerimeter_nonneg (Set.toFinite (D.pos '' {a | D.indexOf a = some i})).isBounded) hL
  have hProductNonneg := mul_nonneg ((F.g_nonneg2 _).trans hGValueLeG) h2
  have hI := val_auxiliary_le t T T₀ s hD hi F y hU
  have hR : ∑ ι, gradeCorrection t T T₀ s H i ι ≠ 0 →
      F.val (mkLabeled (-∑ ι, gradeCorrection t T T₀ s H i ι) (D.extendedPositions y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.val_sum_le_log_card _ _ (val_gradeCorrection_le t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right hGValueLeG hL]
  rw [← add_neg_cancel_right (growthTensor t T T₀ s (insert i H)) (∑ ι, gradeCorrection t T T₀ s H i ι),
    ← auxiliary_eq_insert_add_corrections t T T₀ s H i hD] at h0 ⊢
  by_cases hTermZero2 : imported_height_final_tail t T T₀ s H i = 0
  · rw [hTermZero2, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, gradeCorrection t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI hTermZero2]
  exact (F.add _ _ _ hTermZero2 (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI hTermZero2)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hGValueLeG h2)))

end AuxiliaryTheory.PlanarValuation.TensorGrowth
