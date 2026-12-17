/- Reading edition
Bounds weighted scheme values under compatible matrix transforms for j ≥ |I| and nonzero matrices.
Proves sum-renaming and column-scaling invariance under the respective valuation hypotheses.
-/

module

public import P.Auxiliary.W.WeightedSchemeSumAndGluing
public import P.Auxiliary.S.SchemeTypeClassEstimates
import P.Auxiliary.S.SchemeTensorSliceSupport
import P.Auxiliary.W.WeightedValuationBoundsByAmplification

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}
  (φ : WeightedValuationBounds (SchemeVertex E))

open Classical in
private def matrixTransformCoeff (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    SchemeVertex E → SchemeAlphabet ρ' κ' I j → SchemeAlphabet ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem prod_matrix_transform_coeff {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : BalancedWord I j) (m : κ')
    (x : SchemeVertex E → SchemeAlphabet ρ' κ' I j) :
    ∏ v, matrixTransformCoeff p q v (x v) (schemeAssignment s I E j r i ω v, if v ∈ nontrueVertices E then m else m₀) =
      ∑ r', if x = schemeAssignment s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : matrixTransformCoeff p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.classWord ⊥), m) =
      if x (.inl false) = (.inl m, ω.classWord ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [schemeAssignment, nontrueVertices, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = schemeAssignment s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (SchemeSliceEstimates.schemeAssignment_injective e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, schemeAssignment, nontrueVertices, matrixTransformCoeff, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra hNonzero
    have h := fun v => prod_ne_zero_iff.1 hNonzero v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.classWord ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', schemeAssignment, matrixTransformCoeff] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [schemeAssignment, nontrueVertices, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [schemeAssignment, nontrueVertices, matrixTransformCoeff, hq i m h0] using h (.inr a)

theorem scheme_value_le_of_matrix_transform {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hMatEq : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ s' I j ≤ weightedSchemeValue φ s I j + φ.g (nontrueVertices E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := exists_nonzero_scheme_coefficient (E := E) hs' hj
  rw [← replicated_scheme_value φ false_mem_nontrue_vertices m₀ hs hj, weightedSchemeValue, ← scheme_labeled_val_eq]
  refine val_le_of_integer_transform (N := replicateLabels false_mem_nontrue_vertices m₀ (schemeLabeledTensor s I E j)) (N' := schemeLabeledTensor s' I E j) φ _ (matrixTransformCoeff p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (exists_nonzero_scheme_coefficient hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (prod_matrix_transform_coeff p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [schemeLabeledTensor]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [hMatEq, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [schemeLabeledTensor, replicateLabels, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (scaledPathLogCount · I j) h3).le

private theorem card_image_eq_of_equiv_fibers {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem scaled_path_log_count_move {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (x : PartitionPath BinaryIndex) :
    scaledPathLogCount (x.move g) I j = scaledPathLogCount x I j := by
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  simp only [scaledPathLogCount, logClassWordCount, PartitionPath.move, card_image_eq_of_equiv_fibers e (he _)]

theorem scheme_value_sum_rename_left (s : PathScheme BinaryIndex ρ κ) (s' : PathScheme BinaryIndex ρ' κ') {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ ((s.mapPaths (PartitionPath.move g)).directSum s') I j = weightedSchemeValue φ (s.directSum s') I j := by
  have := BalancedWord.nonempty_of_card_le2 hj
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  have hNonzero : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (schemeLabeledTensor s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => exists_nonzero_scheme_coefficient h hj
  rw [weightedSchemeValue, weightedSchemeValue, scheme_sum_value_eq_relation_value φ s s' hj hNonzero, scheme_sum_value_eq_relation_value φ (s.mapPaths _) s' hj hNonzero]
  simp only [PathScheme.mapPaths, scaled_path_log_count_move hg]
  refine (ValueContext.relation_value_eq_of_equiv _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section scaleColumn
variable [DecidableEq κ] (s : PathScheme BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem scheme_tensor_scale_column (z : SchemeVertex E → SchemeAlphabet ρ κ I j) :
    schemeTensor (s.scaleColumn i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * schemeTensor s I E j z := by
  simp only [schemeTensor, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = schemeAssignment s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [PathScheme.scaleColumn, schemeAssignment, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem scheme_slice_scale_column (n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    schemeSlice (s.scaleColumn i a c) I E j n τ = (a : ℚ) ^ colCount τ i • schemeSlice s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, labelCount (fun a : SchemeAlphabet ρ κ I j => a.1) (z v) = τ v
  · rw [schemeSlice, schemeSlice, slice_eq_pow_of_counts_eq _ _ hz, slice_eq_pow_of_counts_eq _ _ hz, colCount, ← hz]
    simp only [tensorPow, scheme_tensor_scale_column, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, labelCount]
    congr
  · rw [schemeSlice, schemeSlice, slice_eq_zero_of_counts_ne _ _ hz, slice_eq_zero_of_counts_ne _ _ hz, mul_zero]

private theorem frequency_weight_scale_column (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights (s.scaleColumn i a c) I E j) τ =
      frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ + c * colCount τ i := by
  have h (i' : κ) : (s.scaleColumn i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [PathScheme.scaleColumn, hi]
  have hx : (s.scaleColumn i a c).x = s.x := rfl
  simp [frequencyWeight, Fintype.sum_sum_type, typeWeights, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem scheme_value_scale_column (ha : a ≠ 0)
    (h : ∀ {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleColumn i a 1).v ≠ 0) (hj : #I ≤ j) :
    weightedSchemeValue φ (s.scaleColumn i a 1) I j = weightedSchemeValue φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNonzero (n τ) : schemeSlice (s.scaleColumn i a 1) I E j n τ ≠ 0 ↔ schemeSlice s I E j n τ ≠ 0 := by
    rw [scheme_slice_scale_column, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have hShiftEq (n τ) (hτ : schemeSlice s I E j n τ ≠ 0) :
      φ.val (schemeSlice (s.scaleColumn i a 1) I E j n τ) + frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights (s.scaleColumn i a 1) I E j) τ =
        φ.val (schemeSlice s I E j n τ) + frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ := by
    rw [scheme_slice_scale_column, frequency_weight_scale_column, val_pow_smul_eq_sub φ ha' h hτ]
    ring
  rw [weightedSchemeValue, weightedSchemeValue, schemeWeights_eq_typeWeights_fst, schemeWeights_eq_typeWeights_fst]
  exact le_antisymm
    (weighted_val_le_of_slice_bounds φ _ _ _ _ (schemeTensor_ne_zero hs' hj) fun n τ hτ =>
      ⟨(hNonzero n τ).1 hτ, (hShiftEq n τ ((hNonzero n τ).1 hτ)).le⟩)
    (weighted_val_le_of_slice_bounds φ _ _ _ _ (schemeTensor_ne_zero hs hj) fun n τ hτ => ⟨(hNonzero n τ).2 hτ, (hShiftEq n τ hτ).ge⟩)

end scaleColumn
end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
