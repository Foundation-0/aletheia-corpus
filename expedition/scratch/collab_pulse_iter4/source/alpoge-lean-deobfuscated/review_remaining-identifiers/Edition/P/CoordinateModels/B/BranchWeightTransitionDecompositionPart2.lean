/- Reading edition
Relates transition weights for branch weight pairs to threshold and energy terms,
decomposes a boxed degree combination accordingly, and shows lifted inputs yield saturated
filtrations.
-/

module

public import P.PrimeCoordinates.T.TaggedLimitSymmetrySplittingPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}
variable {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ}

theorem transitionWeights_sub_branch_cut (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h' : PrimeCoordinates.WindowParameterBounds p η' l')
    (hA : joinShiftedUnit η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    transitionWeights η l j (zeroTwoThreeMass p l') (S.indicator leftWeight2) i μ - doubleLowerThreshold η' l' =
        transitionWeights η l j (upperThreshold η' l') (energy η' l') i μ ∧
      transitionWeights η l j (zeroTwoThreeMass p l') (S.indicator rightWeight3) i μ - doubleLowerThreshold η' l' =
        transitionWeights η l j (upperThreshold η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator leftWeight2 μ - doubleLowerThreshold η' l' = energy η' l' μ := by
    by_cases hw : μ ∈ joinShiftedUnit η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : energy η' l' μ = 0 := by simpa [hw] using (h'.energy_bound_and_pos_iff μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S leftWeight2 μ).trans (tsub_eq_zero_iff_le.1 hp))
  have hIndicatorSubEqZero : S.indicator rightWeight3 μ - doubleLowerThreshold η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S rightWeight3 μ).trans hm)
  rw [residue_eq_upper_add_lower h']
  by_cases hw : μ ∈ joinShiftedUnit η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases hIEqJ : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [transitionWeights, windowIndicator, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
theorem pairedLift_box_endpoint_eq_branches (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h : PrimeCoordinates.WindowParameterBounds p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 X Y)) :
    c • pairedWindowLift D η l j X Y ⊞₂
        projectiveEndpointSupport D η l j (S.indicator fun _ => l'.toNNReal) (zeroTwoThreePoints p) X Y (6 : ZMod p) =
      degree4 D η l j c (S.indicator leftWeight2) (bracket2 1 6 X Y) ⊞₂ degree4 D η l j c (S.indicator rightWeight3) (bracket2 1 2 X Y) := by
  have hw : MeasurableSet (joinShiftedUnit η l) := measurableSet_Ioo
  have hComboSpec := nondegenerate_combo_pair one_ne_zero 6 hE
  have hComboEq : bracket2 (-4) 1 Y (bracket2 1 6 X Y) = bracket2 1 2 X Y := funext fun ω => by
    simp only [bracket2, Equiv.apply_symm_apply]
    congr 1
    module
  have hComboPairNondegenerate : Uniform2 (pair2 (bracket2 1 6 X Y) (bracket2 1 2 X Y)) :=
    nondegenerate_pair_swap (hComboEq ▸ nondegenerate_combo_pair (neg_ne_zero.2 (four_ne_zero2 h)) 1 (nondegenerate_pair_swap hComboSpec))
  obtain ⟨hIndepLeft, hDecompSpec2, -⟩ := nondegenerate_pair_iff.1 hComboPairNondegenerate
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, isAdmissibleWeight p (ω i) := fun i => by
    show isAdmissibleWeight p (ite _ _ _)
    split_ifs
    exacts [window_indicator_admissible η l, isAdmissibleWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, isAdmissibleWeight p a → ∀ i, isAdmissibleWeight p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, isAdmissibleWeight.const 0]
  have V : pairedWindowLift D η l j X Y =
      weighted_digit_sum_mem D (j + 1) ω (bracket2 1 6 X Y) ⊞₂ weighted_digit_sum_mem D (j + 1) ω (bracket2 1 2 X Y) := by
    obtain ⟨hNondegX, hDecompSpec, -⟩ := nondegenerate_pair_iff.1 hE
    rw [pairedWindowLift, windowDigitSum, weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) hNondegX,
      weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) hDecompSpec]
    refine (weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [box_comm, ← weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) (nondegenerate_pair_swap hComboSpec)
      (neg_ne_zero.2 (four_ne_zero2 h)) 1, hComboEq, box_comm]
  have hIndicatorDecomp : ∀ γ : ℝ → ℝ≥0, transitionWeights η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ joinShiftedUnit η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ joinShiftedUnit η l).indicator γ else 0) := fun γ => by
    funext i
    rw [transitionWeights, add_assoc, (indicator_mul_window S γ).1, (indicator_mul_window S γ).2]
    simp [ω]
  have q₁ := hb.hp.indicator3 (hS.diff hw)
  have q₂ := hb.hm.indicator3 (hS.diff hw)
  have q₃ := hb.hp.indicator3 (hS.inter hw)
  have hInterSpec := hb.hm.indicator3 (hS.inter hw)
  have hc : ∀ i, isAdmissibleWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → (∀ i, isAdmissibleWeight p (δ i)) →
      ∀ i, isAdmissibleWeight p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [degree4, degree4, hIndicatorDecomp, hIndicatorDecomp,
    (weighted_digit_sum_add_split D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one hInterSpec)) hComboPairNondegenerate).1,
    (weighted_digit_sum_add_split D (one q₁) (one q₂) (one q₃) (one hInterSpec) hComboPairNondegenerate).1, (weighted_digit_sum_linear_and_gram hω hω c hIndepLeft).2.1,
    (weighted_digit_sum_linear_and_gram hω hω c hDecompSpec2).2.1, ← smul_box, ← V, weightedDigitSum_single D j.succ_pos _ hIndepLeft,
    weightedDigitSum_single D j.succ_pos _ hDecompSpec2, weightedDigitSum_single D j.lt_succ_self _ hIndepLeft,
    weightedDigitSum_single D j.lt_succ_self _ hDecompSpec2, projectiveEndpointSupport, (indicator_mul_window _ _).1,
    (indicator_mul_window _ _).2, hb.digitPartition D (hS.diff hw) (nondegenerate_slot_pair hE j.succ_pos),
    hb.digitPartition D (hS.inter hw) (nondegenerate_slot_pair hE j.lt_succ_self), slot_digitLinearCombo _ _ _ _ j.succ_pos,
    slot_digitLinearCombo _ _ _ _ j.succ_pos, slot_digitLinearCombo _ _ _ _ j.lt_succ_self, slot_digitLinearCombo _ _ _ _ j.lt_succ_self]
  rfl
variable {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParameterBounds p η l) (hG : Good D η l j G)
include h hG
theorem saturated_of_lift_base (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (hS : MeasurableSet S) {x : LevelFunction W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : LinearGroup p j} (hg : Base g) :
    SaturatedFiltration O (zeroTwoThreeMass p l') (S.indicator leftWeight2) (S.indicator rightWeight3) (fibreInterp p (zeroTwoThreePoints p)
      (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)))
        (6 : ZMod p)) := by
  have hE := nondegenerate_basis_pair g zero_ne_one
  have ny := symmetric_smul (O.lift_up_zero h hG).symmetric2 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Invariant2 (pair2 (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)))
      (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) v) := fun v =>
    (fixed_box_of_eqv hx.symmetric2.eqv ny.eqv (nondegenerate_shear hE v).1).mono (nondegenerate_shear hE v).2.1
  refine ⟨((stabilizer_fixed_closed_projective_op _).fib _ _ _ fun v _ => fix v).mono hg.of_determined, matches_growth_of_subFamily_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert EventuallyMatchesGrowth.eval2 h hG (zeroTwoThreePoints p) (fun v _ => (hx.matchesGrowth_and_image_eq h hG g v).1) (6 : ZMod p) using 1
    rw [indicatorWeight_pair zero_ne_one, zeroTwoThreeMass, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.map_projective_evaluation h hG, hb.saturated_of_lift_base _ _ _ _ (generator_forms_independent g zero_ne_one) S hS, hg.pencilLine_six_eq_single_zero, hg.pencilLine_two_eq_single_one,
      generator_pair_eq_graph O h hG g zero_ne_one, generatorSum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← generator_pair_eq_graph O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.controlledApprox_fibreInterp h hG hE (zeroTwoThreePoints p) (card_zeroTwoThree h).ge (six_not_mem_zeroTwoThree h)).1
    have n₂ := controlled_approx_prefix_sum_of_unit D (by linarith [h.hScaledBound8]) hE (isUnit_pencilMatrix h)
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeMass p l') (hb.hp.indicator3 hS))
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeMass p l') (hb.hm.indicator3 hS))
    have e := (digitSum_change_basis_and_expand (W := W) (nondegenerate_fin_two hE) _ (isUnit_pencilMatrix h)).1
    rw [familyPrefixPartitionSum, familyPrefixPartitionSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair, hg.stepIntegral_eq_zero, hg.ratio_pencilMatrix_one] at e
    rw [pairedLift_box_endpoint_eq_branches D hb h hS _ hE, familyPrefixPartitionSum, finsetBoxSum_split_pair] at n₁
    rw [hg.stepIntegral_eq_zero, hg.ratio_pencilMatrix_one] at n₂
    simp only [pencilMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slotCompression_zero_one, digit_zero_cast_val] at n₂
    rw [basePairPrefixSum, e]
    exact controlled_trans n₁ (controlled_approx_symm n₂)
  · obtain ⟨-, hIndepLeft, iA⟩ := nondegenerate_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have i := iA.mono hg.of_determined fun _ _ e => e
    obtain ⟨hNondegX, -, iX⟩ := nondegenerate_pair_iff.1 ((nondegenerate_pair_iff.2 ⟨hE, hIndepLeft, i⟩).comp
      (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) :
        Uniform2 (pair2 (evenLinearForm (survives g 0)) (pair2 (evenLinearForm (survives g 1)) (inputCoord p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_renaming_conditional_perm hNondegX iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenLinearForm (survives g 0) (τ.1.symm ω) = evenLinearForm (survives g 0) ω + inputCoord p j 2 ω := congrFun t₁
    have hInvActionInvariant : ∀ ω, evenLinearForm (survives g 1) (τ.1.symm ω) = evenLinearForm (survives g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have hInputCoordFixed : rename2 τ (inputCoord p j 2) = inputCoord p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, hInputCoordFixed, ?_⟩
    · rw [hg.input_zero_eq_six_combo]; funext ω; simp only [Function.comp_apply, tX, hInvActionInvariant]; ring
    · rw [hg.input_one_eq_two_combo]; funext ω; simp only [Function.comp_apply, tX, hInvActionInvariant]; ring
    rw [box_comm, zeroTwoThreeMass, ← projective_op_box_indep_partition hIndepLeft i.symm _ _ fun v _ => fix v]
    refine (fixed_set_closed_projective_op {τ}).fib _ _ _ (fun v hFiberMem _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hFiberMem
    obtain ⟨linearMap, fL, -⟩ := nondegenerate_shear hE (s : OnePoint (ZMod p))
    obtain ⟨hPairNondegenerate, hLeftNondegenerate, -⟩ := nondegenerate_pair_iff.1 linearMap
    have hRenameProjectiveForm : rename2 τ (projectiveForm (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveForm (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) (s : OnePoint (ZMod p)) ω + inputCoord p j 2 ω := by
      funext ω; simp only [projectiveForm, Function.comp_apply, tX, hInvActionInvariant]; ring
    rw [e, Function.Embedding.coeFn_mk, component2, smul_box2, smul_box2, hx.symmetric2.eqv τ _ hPairNondegenerate, ny.eqv τ _ hLeftNondegenerate,
      smul_comm, smul_partitionElement τ hIndepLeft.1, hInputCoordFixed, hRenameProjectiveForm,
      show rename2 τ (projectiveCompanion (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) (s : OnePoint (ZMod p))) = _ from funext hInvActionInvariant,
      box_comm (x _), box_comm (x _)]
    exact box_shift_absorb hx.symmetric2.eqv hx.le (nondegenerate_pair_iff.2 ⟨linearMap, hIndepLeft, i.mono fL fun _ _ e => e⟩)
      (ny.outputNode _ hLeftNondegenerate) (ny.eqv.perm_apply_eq_of_fixes_torsion hLeftNondegenerate)
end AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
