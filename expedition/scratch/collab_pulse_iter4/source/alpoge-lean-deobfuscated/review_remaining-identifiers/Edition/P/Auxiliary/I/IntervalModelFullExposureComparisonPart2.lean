/- Reading edition
Rewrites the interval model as an agreement-weighted sum and compares it with the fully
exposed growth tensor, losing at most a half-perimeter error times log of the grade count
per node.
-/

module

public import P.Auxiliary.C.CopyFiltrationAndBranchEmbeddingPart2
public import P.Auxiliary.A.AgreementIndicatorValuationCostsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀)

def fullySelectedTensor : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (wt t T T₀ fun _ => univ) (growthFactor t (fun _ => True) (IsSelected univ) fun q z => z (auxNode D q))

def splitPowerCoordinates : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × LabelAssignment t) × (Z₀ → LabelAssignment t) ≃
    CombinedTensorIndex Z₀ W₀ X X₀ t × LabelAssignment t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rat_restricts_tensor_product :
    RatRestricts (tensor2 (tensor2 (maskedGradedTensor T₀ fun _ => True) (act2 t T))
            (bigTensor (X := fun (_ : Z₀) _ => CoordinatePair t × SegmentOutputs t) fun _ => selectedBoxTensor t V ∅))
      (tensor2 (selectedBoxTensor t V ∅) (fullySelectedTensor t T T₀)) := by
  unfold maskedGradedTensor act2 selectedBoxTensor fullySelectedTensor
  rw [bigTensor_unweightedProductSum (fun (_ : Z₀) => selectedBoxFactor t V ∅)]
  simp only [tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts ((splitPowerCoordinates t).trans (swapAssignmentsEquiv t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, splitPowerCoordinates, swapAssignmentsEquiv, swapNodeAssignments]
  rintro (v | q)
  · refine Loc.reindex4 (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [gradeCopyFactor, fullBoxFactor, selectedBoxFactor, growthFactor, splitPowerCoordinates, swapAssignmentsEquiv, boolIndicator_and, mul_comm]
  refine Loc.reindex4 (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, indexData, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [gradeCopyFactor, fullBoxFactor, selectedBoxFactor, growthFactor, gen, Sum.elim_inr, Equiv.trans_apply, splitPowerCoordinates, swapAssignmentsEquiv,
    Equiv.coe_fn_mk, box_coord_of_inactive t (not_selected_empty q), read_coordinate_swap_fst, Option.elim_some]
  rw [read_swap_family_eq_update t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (auxNode D q)
  · subst hι
    rw [singleCoordinateWeight, indicator_off_update_eq, prod_boolIndicator, Function.update_self, Function.update_self]
    have : indicator2 (∀ i, (κ i).1 = readCoordinate t q (σ i)) = indicator2 (_ ∧ _) :=
      boolIndicator_congr ⟨fun h => ⟨h (z (auxNode D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (auxNode D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, boolIndicator_and]
    ring
  · simp [hι]

def coordinateGrade {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, sumFamily Y (fun _ : Q D => SampleDomain Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem intervalModel_eq_agreement_sum (z₀ : B → Z₀) : fullySelectedTensor t T T₀ = weightedProductSum (wt t T T₀ fun _ => univ) fun p h x =>
    growthFactor t (IsGradeExposed univ) (IsSelected univ) (fun q z => z (auxNode D q)) p h x *
      indicator2 (∀ b, p ∈ indexSet V (fun q => auxNode D q = b) → coordinateGrade t (z₀ b) p x = h.1.2.1 b) := by
  unfold fullySelectedTensor
  congr 1
  funext p h x
  rcases p with v | q
  · simp [growthFactor]
  · by_cases hq : x.1.1 = h.1.2.1 (auxNode D q) <;> simp [growthFactor, gen, coordinateGrade, hq]

omit [Fintype B] [DecidableEq B] in
theorem retained_implies_grade_active_univ {a : D.A} (ha : D.IsRetained a) : IsGradeExposed univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem full_grade_positions_nonempty (b : B) : (indexSet V fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.scheme_base_of_smooth_curve_inputs b).1
  exact ⟨.inr (.inl a), inr_mem_indexSet_iff.2 ⟨retained_implies_grade_active_univ ha, rfl⟩⟩

theorem node_halfPerimeter_loss_le (b : B) :
    halfSupportIntegral2 (indexPosition D '' {q | auxNode D q = b}) - halfSupportIntegral2 (indexPosition D '' {q | IsGradeExposed univ q ∧ auxNode D q = b}) ≤ ε := by
  have h2 : halfSupportIntegral2 (D.pos '' {a | D.node a = b ∧ D.IsRetained a}) ≤
      halfSupportIntegral2 (indexPosition D '' {q | IsGradeExposed univ q ∧ auxNode D q = b}) :=
    halfPerimeter_mono (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨retained_implies_grade_active_univ ha, rfl⟩, rfl⟩)
      (indexPosition_image_bounded _)
  linarith [(hD.scheme_base_of_smooth_curve_inputs b).2, halfPerimeter_node_subset_le hD (r := (auxNode D · = b)) fun _ => id]

theorem intervalModel_le_full_with_error (z₀ : B → Z₀) (h0 : fullySelectedTensor t T T₀ ≠ 0) : growthTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mkLabeled (fullySelectedTensor t T T₀) (D.extendedPositions y)) ≤
      F.val (mkLabeled (growthTensor t T T₀ (fun _ => univ) univ) (D.extendedPositions y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := full_grade_positions_nonempty (V := V) hD
  have hRestrictedFiberSubset : ∀ b, indexSet V (fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b) ⊆ indexSet V fun q => auxNode D q = b :=
    fun b => indexSet_mono fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ indexSet V (fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b), ∀ (h : CombinedTensorIndex Z₀ W₀ X X₀ t) x,
      growthFactor t (IsGradeExposed univ) (IsSelected univ) (fun q z => z (auxNode D q)) u h x ≠ 0 →
        coordinateGrade t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_indexSet v)
    obtain ⟨hq, rfl⟩ := inr_mem_indexSet_iff.1 hu
    exact of_boolIndicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [intervalModel_eq_agreement_sum t T T₀ z₀] at h0 ⊢
  have key := val_agreement_product_sum_le F (D.extendedPositions y) (wt t T T₀ fun _ => univ) (fun b => coordinateGrade t (z₀ b))
    (fun b (h : CombinedTensorIndex Z₀ W₀ X X₀ t) => h.1.2.1 b) hS hRestrictedFiberSubset hf
  refine ⟨ne_zero_of_agreement_sum_ne_zero hS hRestrictedFiberSubset hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [extendedPositions_image_indexSet]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => node_halfPerimeter_loss_le hD b

theorem exposeGrades_add_action_le_full (h0 : T₀ ≠ 0) (hact : t.weightedLabelSum T ≠ 0) : growthTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mkLabeled (T₀.exposeGrades D.node) (Sum.elim y D.pos)) + F.val (mkLabeled (t.weightedLabelSum T) (D.extendedPositions y)) ≤
      F.val (mkLabeled (growthTensor t T T₀ (fun _ => univ) univ) (D.extendedPositions y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.nodeEntropy b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (pushed_grades_restrict_copy_all (D := D) T₀).ne_zero_of_ne_zero (push_ne_zero (expose_grades_ne_zero T₀ hD.jet_block_map_eq_top h0) _)
  have ha := (aux_tensor_restrict_full_box t T).ne_zero_of_ne_zero hact
  have he := empty_component_tensor_ne_zero (V := V) t
  have hR := (rat_restricts_tensor_product t T T₀).ne_zero_of_ne_zero (tensor_ne_zero (tensor_ne_zero hc ha) (bigTensor_ne_zero fun _ => he))
  have hf : fullySelectedTensor t T T₀ ≠ 0 := fun h => hR (by funext x; simp [tensor2, h])
  obtain ⟨hn, hFResult⟩ := intervalModel_le_full_with_error t T T₀ hD F y z₀ hf
  have h1 := F.upper_companion (rat_restricts_tensor_product t T T₀) (D.extendedPositions y)
  rw [F.mul _ _ _ (tensor_ne_zero hc ha) (bigTensor_ne_zero fun _ => he), F.mul _ _ _ hc ha,
    F.bigTensor _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (val_empty_le_sum_nodeEntropy t hD F y) (sum_nodeEntropy_le_val_empty t F y)] at h1
  have h2 := F.upper_companion (pushed_grades_restrict_copy_all (D := D) T₀) (D.extendedPositions y)
  rw [F.push', show D.extendedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.upper_companion (aux_tensor_restrict_full_box t T) (D.extendedPositions y)]⟩

end AuxiliaryTheory.PlanarValuation.TensorGrowth
