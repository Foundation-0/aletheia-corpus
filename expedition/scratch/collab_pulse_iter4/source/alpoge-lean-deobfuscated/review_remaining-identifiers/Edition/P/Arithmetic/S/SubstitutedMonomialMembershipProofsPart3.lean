/- Reading edition
Proves that a copied substituted monomial times a bounded-weight polynomial lies in the
required subspace, and that copy expansions leave a remainder with the expected
membership, assuming the localization hypothesis.
-/

import P.Arithmetic.N.NullMembershipReductionStatementsPart3
import P.NumberFields.S.SubstitutedWittMonomialMembershipPart3
import P.NumberFields.W.WittExpansionRemainderMembershipPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

open ArithmeticCore.NumberFields.PrimeSelectionBound.CopiedRelationMonomialEstimate in
theorem copied_relation_monomial_estimate [Size2] : CopiedRelationMonomialEstimate := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A radius15 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxiliaryBounds ι κ Unit s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by unfold indicatorWeight2; split_ifs <;> norm_num
  rw [← ev_paired_sum_monomial_eq_copy (s := s) p ρ B, map_mul_eq_sum_filter_not_add_sum_filter _ _ A (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables2 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) with hσ
  set y := vertexWittFamily (s := s) (k := k) n z ρ pl with hy
  have hIndexWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a = indexWeight p 1 B := fun a ha => by
    have e1 : indexWeight p (1 : κ → ℝ) B = indexWeight p (indicatorWeight2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicatorWeight2]
    rw [e1, index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) _ a,
      index_weight_indicator_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, paired_sum_support_weight_eq p B a ha]
  have hPartialSumMem : ∀ S : Finset (WittMultiIndex (pairedDepth2 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ truncatedSpace p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_paired_substitution_weight_bound (s := s) p hn hk ρ hρ a
      rw [hIndexWeightEq a (hS ha)] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inl ()))
          (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have haAux6 := (Finset.mem_filter.1 ha).2
    have h1 := ev_paired_substitution_filtration_zero (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightAbove p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) :=
      mem_weight_gt_iff.2 fun b hb => haAux6.trans_le (mem_weightedDegGeOne.1 h1 b hb)
    have h3 := mul_mem_weight_gt_of_gt_ge h2 (mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hFilteredSum : ∀ g : ι → Fin (vertexInputBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨hMemSupport, haAux6⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a =
        indexWeight p (indicatorWeight2 (falseCopies κ)) a + indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      rw [← index_weight_add4]; congr 1; funext quarterMin
      rcases quarterMin with ⟨b, c⟩; cases b <;> simp [indicatorWeight2, falseCopies, trueCopies]
    have hE : 2 * errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      have := hIndexWeightEq a hMemSupport; push Not at haAux6; linarith
    have h1 := translate_lifted_point_eval (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb => hE.trans_le (mem_weightedDegGeOne.1 h1 b hb))
    have h3 := mul_mem_vanishing_space (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold satisfiesExpression
  refine ⟨add_mem (hPartialSumMem _ (Finset.filter_subset _ _)) (hPartialSumMem _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (stageGridConstraintJoin κ n i) ⊔ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (baseConstraint κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hPartialSumMem _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hPartialSumMem _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold stageGridConstraintJoin
  refine mem_join_expressions2 p _ N y _ _ (hFilteredSum _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hFilteredSum _

open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound indicatorWeight_nonneg) in
theorem witt_difference_monomial_estimate [Size2] : WittDifferenceMonomialEstimate := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A hPolyCondition radius15 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hDecompEq : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support,
        copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittFiltrationBounds.eval_original_witt_family (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittFiltrationBounds.copy_add_difference_eq_original (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittFiltrationBounds.eval_copy_witt_family]
  have hIndexWeightEq : ∀ J : WittMultiIndex (fun _ : ι => m + 1),
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ 1 hPolyCondition := by
    intro J
    have hB := WittFiltrationBounds.eval_weight_le (PrimeSelectionBound.WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittFiltrationBounds.copy_degree_bound_univ (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (PrimeSelectionBound.WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) Finset.univ i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family, AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hB
    rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weightAtMost hB hH)
  have hoff : ∀ J : WittMultiIndex (fun _ : ι => m + 1), indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N → ∀ i' : Fin s, i' < i →
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N) := by
    intro J hIndexJ i' hi'
    have hB := WittFiltrationBounds.eval_weight_le (PrimeSelectionBound.WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittFiltrationBounds.copy_degree_bound_zero_of_lt (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (PrimeSelectionBound.WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) (stageSlots2 κ i') i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family] at hB
    exact relax_weight_bound (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hIndexJ) (mul_mem_weightAtMost hB hH)
  refine ⟨(wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
    fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hIndexWeightEq J, hoff J hJ'⟩
  ·
    have hsplit : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hDecompEq, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hPartialSumMem : ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        truncatedSpace p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (hIndexWeightEq J) hA) a ha).trans_lt hN
    have hEvalBound : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1),
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hIndexJ => ?_
      have hJ' : 2 * errorThreshold2 k s * N < indexWeight p 1 J := not_le.1 (Finset.mem_filter.1 hIndexJ).2
      have hI := WittFiltrationBounds.eval_monomial_translated_weight_above (PrimeSelectionBound.WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
        (PrimeSelectionBound.WittDifferenceMonomialEstimate.has_witt_degree_bound_coord_difference (p := p) i _ (PrimeSelectionBound.WittDifferenceMonomialEstimate.lifted_witt_point_spec (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_vanishing_space (indicatorWeight_nonneg _) hI (copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hPartialSumMem, ?_⟩
    unfold stageGridConstraintJoin
    refine PrimeSelectionBound.WittDifferenceMonomialEstimate.mem_join_expressions2 _ _ (hEvalBound _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hEvalBound _

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
