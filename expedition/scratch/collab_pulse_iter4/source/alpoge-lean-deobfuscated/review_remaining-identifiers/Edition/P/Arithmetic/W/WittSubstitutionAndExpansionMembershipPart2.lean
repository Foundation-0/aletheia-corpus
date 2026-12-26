/- Reading edition
Proves expression membership for substituted relation monomials, powers of Frobenius
lifts, and remainders of expansions around copied Witt coordinates under the translated
weight congruence hypothesis.
-/

import P.Arithmetic.P.ParametricTupleReductionStatementsPart2
import P.Arithmetic.D.DefectSubstitutionWeightFiltrationsPart2
import P.Arithmetic.T.TranslatedWittPowerMembershipPart2
import P.Arithmetic.C.ConstantTupleWittFiltrationBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.Sized2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

private theorem mem_expressionSubmodule_joinExpressions {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ : LatticeExpression (Constraint ι V)) (l : List (LatticeExpression (Constraint ι V)))
    (h0 : q ∈ expressionSubmodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ expressionSubmodule p dep N y w) : q ∈ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ expressionSubmodule p dep N y a ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem coordinate_depth_succ_le {ι κ φ : Type} {m s : ℕ} : ∀ t, coordinateDepth ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold coordinateDepth
  split <;> omega

open DefectSubstitution in
theorem substitution_statement_holds : RelationMonomialMembership := by
  intro hMain ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A radius15 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxiliaryBounds ι κ φ s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by unfold indicatorWeight2; split_ifs <;> norm_num
  have hCongr : ∀ v l, vertexInput (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (coordinate_depth_le_n hn l))
  rw [← ev_defect_halfSupport_eq_copy p ρ B, map_mul_eq_sum_filter_not_add_sum_filter2 _ _ A (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables3 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) with hσ
  have hIndexWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a = indexWeight p 1 B := fun a ha => by
    have e1 : indexWeight p (1 : κ → ℝ) B = indexWeight p (indicatorWeight2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicatorWeight2]
    rw [e1, indexWeight_indicator_eq (p := p) (dep := constDepth2 κ n) (n := n) (fun _ => le_rfl) _ a,
      indexWeight_indicator_eq (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, halfSupport_monomial_weight_eq p B a ha]
  have hMemFiltration4 : ∀ S : Finset (WittMultiIndex (constDepth2 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_defectWitt_monomial_weight_bound (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hIndexWeightEq a (hS ha)] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inl ())))
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) (errorThreshold2 k s * N) := by
    refine hMain p (coordinateDepth ι κ φ n s) (vertexInput (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (errorThreshold2 k s * N)
      (fun l _ => hCongr _ l) subset_rfl ?_
    have h0 : integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [integerWittPoint, vertexInput]
    rw [h0, vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have haAux6 := (Finset.mem_filter.1 ha).2
    have h1 := ev_defectWitt_monomial_mem_filtration (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightAbove p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) (errorThreshold2 k s * N) :=
      mem_weight_gt_iff.2 fun b hb => haAux6.trans_le (mem_weightedDegGeOne.1 h1 b hb)
    have h3 := mul_mem_weight_gt_of_gt_ge h2 (mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hSumEq : ∀ g : ι → Fin (vertexInputBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inr (.inr (i, g)))))
          (indicatorWeight2 (stageSlots2 (ι := ι) (φ := φ) κ i)) (2 * errorThreshold2 k s * N) := by
    intro g
    refine hMain p (coordinateDepth ι κ φ n s) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * errorThreshold2 k s * N) (fun l _ => hCongr _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨hMemSupport, haAux6⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a =
        indexWeight p (indicatorWeight2 (falseTags κ)) a + indexWeight p (indicatorWeight2 (updatedFamily2 κ)) a := by
      rw [← indexWeight_add4]; congr 1; funext quarterMin
      rcases quarterMin with ⟨b, c⟩; cases b <;> simp [indicatorWeight2, falseTags, updatedFamily2]
    have hE : 2 * errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (updatedFamily2 κ)) a := by
      have := hIndexWeightEq a hMemSupport; push_neg at haAux6; linarith
    have h1 := translate_ev_defectWitt_mem (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicatorWeight2 (stageSlots2 (ι := ι) (φ := φ) κ i)) (2 * errorThreshold2 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb => hE.trans_le (mem_weightedDegGeOne.1 h1 b hb))
    have h3 := mul_mem_vanishing_space (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold supportBelow
  refine ⟨add_mem (hMemFiltration4 _ (Finset.filter_subset _ _)) (hMemFiltration4 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageTupleConstraintJoin κ n i) ⊔ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (baseConstraint κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hMemFiltration4 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hMemFiltration4 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold stageTupleConstraintJoin
  refine mem_expression_submodule_join_expressions p _ N y' _ _ (hSumEq _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hSumEq g

section
open CoverStage
open IndexSet

theorem frobenius_power_statement_holds : FrobeniusPowerMembership := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ hnCond hnkCond _ z ρ u p _ N y' hu hy i f gg E A radius15 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hCongrSucc : ∀ v l, vertexInput (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold coordinateDepth; split <;> omega))
  have hBaseCase := (copied_substitution_weight_bounds ι κ φ (m + 1) s k (fun _ => 0) u p hnCond (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : AuxiliaryBounds ι κ φ s → ℤ => translate_frobeniusLift_sub_eval_mem (p := p) (m := m) (T := stageSlots2 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [stageSlots2]) y (u i f)
  generalize copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at hBaseCase iU ⊢
  have h0 : 0 < coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hValBound := fun y => translateWitt_X_zeroDigit (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) y _ h0
  have hCoordAtZero := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hCoordAtZero
  generalize (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) = π at hValBound hCoordAtZero
  have hPiMem : π ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtZero 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  refine mem_expression_image_iff.1 ?_
  have hBinomRewrite : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [expression_image_inf_eq_sup, hBinomRewrite, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjLeE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hMemFiltration4 : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hPiMem j) (pow_mem_weight_le (Submodule.sub_mem _ hBaseCase hPiMem) _)) hA) (by
      rw [Nat.cast_sub hjLeE]
      linarith)
  by_cases hj' : (gg + errorThreshold2 k s) * N < j
  · refine Submodule.mem_sup_right (mem_expression_image_iff.2 ⟨hMemFiltration4, h1f p _ _ _ _ _ _ (fun l _ => hCongrSucc (.inl ()) l) subset_rfl ?_⟩)
    have e : integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, vanishing_space_zero, mul_assoc]
    refine SevenSlotEmbedding.mul_mem_weightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _)
      (SevenSlotEmbedding.mem_weightAbove_of_atLeast (SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero _ j)) ?_) _
    rwa [indicatorWeight2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : AuxiliaryBounds ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ translatedWeightAbove (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y)
          (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) := fun y e => by
      have h1 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero (indicatorWeight2 (stageSlots2 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, indicatorWeight2, if_pos (by simp [stageSlots2])] at h1
      refine mul_pow_mem_translatedWeightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _) ?_ ?_ _ _
      · rw [map_sub, hValBound, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjLeE]
        linarith
    have hTermMem : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ LevelVector p (coordinateDepth ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (stageSlots2 κ i) (2 * errorThreshold2 k s))) := fun g =>
      mem_expression_image_iff.2 ⟨hMemFiltration4, h1f p _ _ _ _ _ _ (fun l _ => hCongrSucc (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [vertexInput]))⟩
    refine Submodule.mem_sup_left (mem_expression_image_joinExpressions (hTermMem _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hTermMem g

end

open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound indicatorWeight_nonneg) in
theorem constant_tuple_expression_membership : WittExpansionRemainderMembership := by
  intro hMain2 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A extraParam radius15 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hStepEq : copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support,
        copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittFiltrationBounds.eval_original_witt_family (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittFiltrationBounds.copy_add_difference_eq_original (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittFiltrationBounds.eval_copy_witt_family]
  have hIndexWeightEq : ∀ J : WittMultiIndex (fun _ : ι => m + 1),
      copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ 1 extraParam := by
    intro J
    have hB := WittFiltrationBounds.eval_weight_le (coordinate_depth_succ_le (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (WittFiltrationBounds.copy_degree_bound_univ (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (coordinate_depth_succ_le (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) Finset.univ i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family, AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hB
    rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weightAtMost hB hH)
  have hoff : ∀ J : WittMultiIndex (fun _ : ι => m + 1), indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N → ∀ i' : Fin s, i' < i →
      copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N) := by
    intro J hIndexJ i' hi'
    have hB := WittFiltrationBounds.eval_weight_le (coordinate_depth_succ_le (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittFiltrationBounds.copy_degree_bound_zero_of_lt (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (coordinate_depth_succ_le (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) (stageSlots2 κ i') i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family] at hB
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hIndexJ)
      (mul_mem_weightAtMost hB hH)
  refine ⟨(wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
    fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hIndexWeightEq J, hoff J hJ'⟩
  ·
    have hsplit : copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hStepEq, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hMemFiltration4 : ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        truncatedSpace p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (hIndexWeightEq J) hA) a ha).trans_lt hN
    have hEvalBound : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1),
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p _ (y' (.inr (.inr (i, g))))) (indicatorWeight2 (stageSlots2 κ i))
          (2 * errorThreshold2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : vertexInput (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            vertexInput (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [vertexInput]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hIndexJ => ?_
      have hJ' : 2 * errorThreshold2 k s * N < indexWeight p 1 J := not_le.1 (Finset.mem_filter.1 hIndexJ).2
      have hI := WittFiltrationBounds.eval_monomial_translated_weight_above (coordinate_depth_succ_le (ι := ι) (κ := κ) (φ := φ) (s := s))
        (WittFiltrationBounds.has_witt_degree_bound_coord_difference (p := p) i _ hy) hJ'
      have := mul_mem_vanishing_space (indicatorWeight_nonneg _) hI (copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hMemFiltration4, ?_⟩
    unfold stageTupleConstraintJoin
    refine mem_expressionSubmodule_joinExpressions _ _ (hEvalBound _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hEvalBound g

end ArithmeticCore.ConstantTuple2.Sized2
