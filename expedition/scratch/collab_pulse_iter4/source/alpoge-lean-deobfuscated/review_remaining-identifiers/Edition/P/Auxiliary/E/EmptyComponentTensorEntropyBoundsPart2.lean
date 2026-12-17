/- Reading edition
Bounds the valuation of component tensors by sums of node entropies, using rational
restriction to tensor copies, and shows that inserting a single cluster lowers the bound
by its component entropy.
-/

module

public import P.Auxiliary.I.IndexSetsAndHalfSupportBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : PlanarGrowthData B}
  (t : Decoration D Z W)

theorem sum_nodeEntropy_eq : ∑ b, t.nodeEntropy b = ∑ b, halfSupportIntegral2 (D.nodePoints b) * Real.log (Fintype.card t.ExtendedLabel) +
    ∑ j, D.segmentLength j * Real.log (Fintype.card t.Db) := by
  simp only [Decoration.nodeEntropy, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem copies_ratRestrict_empty :
    RatRestricts (tensor2 (combinedTensor (fun _ : B => t.ExtendedLabel) fun b => indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b)
      (combinedTensor (fun _ : D.J => t.Db) fun j =>
        indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (selectedBoxTensor t V ∅) := by
  rw [combinedTensor, combinedTensor, tensor_weightedProductSum, selectedBoxTensor]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.reindex4 (fun _ => Classical.arbitrary (CoordinatePair t × SegmentOutputs t)) fun h _ y => by
      simp [isComparisonPoint, selectedBoxFactor]
  · exact Loc.readCoordinate (readCoordinate t _) (fun k => (k, Classical.arbitrary (SegmentOutputs t)))
      (fun y k => indicator2 (y.1 (D.node a) = k.1)) (fun h _ k => box_coord_of_inactive t (not_selected_empty _) _ _ _ _)
      fun h _ y => by simp [isComparisonPoint, readCoordinate, auxNode]
  all_goals
    exact Loc.readCoordinate (readCoordinate t _) (fun k => (k, Classical.arbitrary (SegmentOutputs t)))
      (fun y k => indicator2 (y.2 j = k.2)) (fun h _ k => box_coord_of_inactive t (not_selected_empty _) _ _ _ _)
      fun h _ y => by simp [isComparisonPoint, readCoordinate, auxNode]

theorem empty_component_tensor_ne_zero : selectedBoxTensor t V ∅ ≠ 0 :=
  (copies_ratRestrict_empty t).ne_zero_of_ne_zero (tensor_ne_zero (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _))

theorem sum_nodeEntropy_le_val_empty (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.nodeEntropy b ≤ F.val (mkLabeled (selectedBoxTensor t V ∅) (D.extendedPositions y)) := by
  refine Eq.trans_le ?_ (F.upper_companion (copies_ratRestrict_empty t) _)
  rw [F.mul _ _ _ (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _), val_multiCopy, val_multiCopy, sum_nodeEntropy_eq]
  simp only [extendedPositions_image_indexSet, left_node_image_eq_nodePoints, halfPerimeter_segment_endpoints]

def IsComplementarySelection (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.component3 j ∈ H
  | q => ¬IsSelected H q

def componentFactor (H : Finset D.C) : V ⊕ Q D → LabelAssignment t × SegmentOutputs t → CoordinatePair t × SegmentOutputs t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => boxCoord t (IsSelected H (.inl a)) (.inl a) (readCoordinate t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    indicator2 (x.2 j = h.2 j) * if D.component3 j ∈ H then 1 else indicator2 (x.1 = readCoordinate t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => indicator2 (x.1 = readCoordinate t (.inr (.inr j)) h.1) *
    if D.component3 j ∈ H then t.η j (h.1.1 (D.segmentNode j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem first_endpoint_active_iff {H : Finset D.C} {j : D.J} : IsSelected H (.inr (.inl j)) ↔ D.component3 j ∈ H := by
  simp [IsSelected, auxClass]

omit [Fintype B] [DecidableEq B] in
theorem second_endpoint_not_active {H : Finset D.C} {j : D.J} : ¬IsSelected H (.inr (.inr j)) := by
  simp [IsSelected, auxClass]

omit [DecidableEq V] in
theorem component_tensor_eq_product_sum (H : Finset D.C) : selectedBoxTensor t V H = weightedProductSum (fun _ => 1) (componentFactor t H) := by
  funext x
  simp only [selectedBoxTensor, weightedProductSum, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [selectedBoxFactor, componentFactor, Sum.elim_inr]
    by_cases hj : D.component3 j ∈ H
    · rw [box_coord_of_active t (first_endpoint_active_iff.2 hj), box_coord_of_inactive t second_endpoint_not_active, if_pos hj, if_pos hj]
      simp [post, readCoordinate, mul_comm]
    · rw [box_coord_of_inactive t (mt first_endpoint_active_iff.1 hj), box_coord_of_inactive t second_endpoint_not_active, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (boolIndicator_of_false (Ne.symm hj)) _)

theorem component_tensor_ratRestricts_copies (H : Finset D.C) :
    RatRestricts (selectedBoxTensor t V H) (tensor2 (tensor2 (combinedTensor (fun _ : B => t.ExtendedLabel) fun b =>
            indexSet V fun q : Q D => IsComplementarySelection H q ∧ auxNode D q = b)
      (combinedTensor (fun _ : D.J => t.Db) fun j => indexSet V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.component3 j ∉ H ∧ q = .inr (.inl j))))
      (combinedTensor t.Dc fun j =>
        indexSet V fun q : Q D => q = .inr (.inl j) ∨ (D.component3 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [component_tensor_eq_product_sum, combinedTensor, combinedTensor, combinedTensor, tensor_weightedProductSum, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => by simp) fun p => Loc.of_equivalence_indicator
    (prod_equivalence (prod_equivalence (agreement_equivalence _ p) (agreement_equivalence _ p))
      (agreement_equivalence _ p)) id (componentFactor t H p) ?_ (fun h _ y => by rw [boolIndicator_and, boolIndicator_and] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : IsSelected H (.inl c)
    · simp only [componentFactor, box_coord_of_active t hA]; rfl
    · simp only [componentFactor, readCoordinate, h1 (D.node c) (inr_mem_indexSet_iff.2 ⟨hA, rfl⟩)]
  · have hAtJ := h3 j (inr_mem_indexSet_iff.2 (Or.inl rfl))
    by_cases hj : D.component3 j ∈ H
    · simp only [componentFactor, if_pos hj, hAtJ]
    · simp only [componentFactor, if_neg hj, readCoordinate, hAtJ,
        h1 (D.segmentNode j) (inr_mem_indexSet_iff.2 ⟨mt first_endpoint_active_iff.1 hj, rfl⟩),
        h2 j (inr_mem_indexSet_iff.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (inr_mem_indexSet_iff.2 (Or.inl rfl))
    by_cases hj : D.component3 j ∈ H
    · simp only [componentFactor, if_pos hj, readCoordinate, e2, h1 (D.segmentNode j) (inr_mem_indexSet_iff.2 ⟨hj, rfl⟩),
        h3 j (inr_mem_indexSet_iff.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [componentFactor, if_neg hj, readCoordinate, e2]

theorem val_component_tensor_le (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (mkLabeled (selectedBoxTensor t V H) (D.extendedPositions y)) ≤
      ∑ b, halfSupportIntegral2 (indexPosition D '' {q | IsComplementarySelection H q ∧ auxNode D q = b}) * Real.log (Fintype.card t.ExtendedLabel) +
        ∑ j, D.segmentLength j * Real.log (Fintype.card t.Db) - ∑ j with D.component3 j ∈ H,
          D.segmentLength j * (Real.log (Fintype.card t.Db) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.upper_companion (component_tensor_ratRestricts_copies t H) _).trans_eq ?_
  rw [F.mul _ _ _ (tensor_ne_zero (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _)) (multiCopy_ne_zero _ _),
    F.mul _ _ _ (multiCopy_ne_zero _ _) (multiCopy_ne_zero _ _), val_multiCopy, val_multiCopy, val_multiCopy, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [extendedPositions_image_indexSet]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.component3 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, halfPerimeter_single_index, halfPerimeter_segment_endpoints, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem val_empty_le_sum_nodeEntropy (F : Flat) (y : V → EuclideanPlane) :
    F.val (mkLabeled (selectedBoxTensor t V ∅) (D.extendedPositions y)) ≤ ∑ b, t.nodeEntropy b := by
  refine (val_component_tensor_le t F y ∅).trans ?_
  simp only [sum_nodeEntropy_eq, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (halfPerimeter_node_subset_le hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem singleton_halfPerimeter_le_sub_weight (i : D.C) :
    halfSupportIntegral2 (indexPosition D '' {q | IsComplementarySelection {i} q ∧ auxNode D q = D.nodeOfIndex i}) ≤
      halfSupportIntegral2 (D.nodePoints (D.nodeOfIndex i)) - D.clusterWeight i := by
  have hR : (D.combined_hypotheses i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (halfPerimeter_mono ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.selectedPoint j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.hIndexOfEdge j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem val_singleton_le_sub_componentEntropy (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (mkLabeled (selectedBoxTensor t V {i}) (D.extendedPositions y)) ≤ ∑ b, t.nodeEntropy b - t.componentEntropy i := by
  have hL : 0 ≤ Real.log (Fintype.card t.ExtendedLabel) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (val_component_tensor_le t F y {i}).trans ?_
  rw [sum_nodeEntropy_eq, Decoration.componentEntropy, ← add_sum_erase _ _ (mem_univ (D.nodeOfIndex i)),
    ← add_sum_erase _ _ (mem_univ (D.nodeOfIndex i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (singleton_halfPerimeter_le_sub_weight hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.nodeOfIndex i)) => mul_le_mul_of_nonneg_right
      (halfPerimeter_node_subset_le hD (r := fun q => IsComplementarySelection {i} q ∧ auxNode D q = b) fun q h => h.2) hL]

end AuxiliaryTheory.PlanarValuation.TensorGrowth
