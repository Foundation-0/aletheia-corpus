/- Reading edition
Shows transition weights shift by a lower threshold under branch weights, rewrites scaled
degree combinations using linear forms with digits 6 and 2, and derives saturation from a
lifted base.
-/

module

public import P.AuxiliaryBounds.R.RenamingTransitivityAndTaggedMatrixLimits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
open _root_.AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportData W} {G : DigitFamily W j}
variable {lowerWeight2 upperWeight : ℝ → ℝ≥0} {S : Set ℝ}

theorem branch_transition_weights_sub_double_lower (hb : ThresholdWeightSplit p η' l' lowerWeight2 upperWeight) (h' : PrimeCoordinates.WindowBounds p η' l')
    (hA : joinShiftedUnit η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    degreeWeight η l j (zeroTwoThreeWeight p l') (S.indicator lowerWeight2) i μ - doubleLowerThreshold η' l' =
        degreeWeight η l j (upperThreshold η' l') (energy η' l') i μ ∧
      degreeWeight η l j (zeroTwoThreeWeight p l') (S.indicator upperWeight) i μ - doubleLowerThreshold η' l' =
        degreeWeight η l j (upperThreshold η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator lowerWeight2 μ - doubleLowerThreshold η' l' = energy η' l' μ := by
    by_cases hw : μ ∈ joinShiftedUnit η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : energy η' l' μ = 0 := by simpa [hw] using (h'.energy_le_and_pos_iff μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S lowerWeight2 μ).trans (tsub_eq_zero_iff_le.1 hp))
  have hIndicatorSubEqZero : S.indicator upperWeight μ - doubleLowerThreshold η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S upperWeight μ).trans hm)
  rw [residue_eq_upper_add_lower h']
  by_cases hw : μ ∈ joinShiftedUnit η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases hIEqJ : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [degreeWeight, windowWeight, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
theorem scaled_pair_box_eq_branch_degrees (hb : ThresholdWeightSplit p η' l' lowerWeight2 upperWeight) (h : PrimeCoordinates.WindowBounds p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 X Y)) :
    c • pairWindowDigitSum D η l j X Y ⊞₂
        splitWindowFibreInterp D η l j (S.indicator fun _ => l'.toNNReal) (zeroTwoThreePoints p) X Y (6 : ZMod p) =
      degree4 D η l j c (S.indicator lowerWeight2) (digitLinearCombination2 1 6 X Y) ⊞₂ degree4 D η l j c (S.indicator upperWeight) (digitLinearCombination2 1 2 X Y) := by
  have hw : MeasurableSet (joinShiftedUnit η l) := measurableSet_Ioo
  have hComboSpec := nondegenerate_pair_digitLinearCombination one_ne_zero 6 hE
  have hComboEq : digitLinearCombination2 (-4) 1 Y (digitLinearCombination2 1 6 X Y) = digitLinearCombination2 1 2 X Y := funext fun ω => by
    simp only [digitLinearCombination2, Equiv.apply_symm_apply]
    congr 1
    module
  have hComboPairNondegenerate : Uniform2 (pair2 (digitLinearCombination2 1 6 X Y) (digitLinearCombination2 1 2 X Y)) :=
    nondegenerate_pair_swap (hComboEq ▸ nondegenerate_pair_digitLinearCombination (neg_ne_zero.2 (four_ne_zero2 h)) 1 (nondegenerate_pair_swap hComboSpec))
  obtain ⟨hFiltered, hDecompSpec2, -⟩ := nondegenerate_pair_iff.1 hComboPairNondegenerate
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowWeight η l else 0
  have hω : ∀ i, isAdmissibleWeight p (ω i) := fun i => by
    show isAdmissibleWeight p (ite _ _ _)
    split_ifs
    exacts [is_admissible_weight_window_weight η l, isAdmissibleWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, isAdmissibleWeight p a → ∀ i, isAdmissibleWeight p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, isAdmissibleWeight.const 0]
  have V : pairWindowDigitSum D η l j X Y =
      digitWeightedSum D (j + 1) ω (digitLinearCombination2 1 6 X Y) ⊞₂ digitWeightedSum D (j + 1) ω (digitLinearCombination2 1 2 X Y) := by
    obtain ⟨hNondegX, hDecompSpec, -⟩ := nondegenerate_pair_iff.1 hE
    rw [pairWindowDigitSum, windowSum, weighted_digit_sum_up_eq_zero_extend j.le_succ (fun _ => is_admissible_weight_window_weight η l) hNondegX,
      weighted_digit_sum_up_eq_zero_extend j.le_succ (fun _ => is_admissible_weight_window_weight η l) hDecompSpec]
    refine (digitWeightedSum_shear_invariant D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [box_comm, ← digitWeightedSum_shear_invariant D hω hω (fun _ _ _ => le_rfl) (nondegenerate_pair_swap hComboSpec)
      (neg_ne_zero.2 (four_ne_zero2 h)) 1, hComboEq, box_comm]
  have hIndicatorDecomp : ∀ γ : ℝ → ℝ≥0, degreeWeight η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ joinShiftedUnit η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ joinShiftedUnit η l).indicator γ else 0) := fun γ => by
    funext i
    rw [degreeWeight, add_assoc, (indicator_mul_windowIndicator S γ).1, (indicator_mul_windowIndicator S γ).2]
    simp [ω]
  have q₁ := hb.hp.indicator3 (hS.diff hw)
  have q₂ := hb.hm.indicator3 (hS.diff hw)
  have q₃ := hb.hp.indicator3 (hS.inter hw)
  have hInterSpec := hb.hm.indicator3 (hS.inter hw)
  have hc : ∀ i, isAdmissibleWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → (∀ i, isAdmissibleWeight p (δ i)) →
      ∀ i, isAdmissibleWeight p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [degree4, degree4, hIndicatorDecomp, hIndicatorDecomp,
    (digitWeightedSum_add_weights_box D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one hInterSpec)) hComboPairNondegenerate).1,
    (digitWeightedSum_add_weights_box D (one q₁) (one q₂) (one q₃) (one hInterSpec) hComboPairNondegenerate).1, (weighted_digit_sum_add_smul_gram hω hω c hFiltered).2.1,
    (weighted_digit_sum_add_smul_gram hω hω c hDecompSpec2).2.1, ← smul_box, ← V, digitWeightedSum_single_level D j.succ_pos _ hFiltered,
    digitWeightedSum_single_level D j.succ_pos _ hDecompSpec2, digitWeightedSum_single_level D j.lt_succ_self _ hFiltered,
    digitWeightedSum_single_level D j.lt_succ_self _ hDecompSpec2, splitWindowFibreInterp, (indicator_mul_windowIndicator _ _).1,
    (indicator_mul_windowIndicator _ _).2, hb.digitCone D (hS.diff hw) (nondegenerate_slot_pair hE j.succ_pos),
    hb.digitCone D (hS.inter hw) (nondegenerate_slot_pair hE j.lt_succ_self), slotCompression_digitLinearCombination _ _ _ _ j.succ_pos,
    slotCompression_digitLinearCombination _ _ _ _ j.succ_pos, slotCompression_digitLinearCombination _ _ _ _ j.lt_succ_self, slotCompression_digitLinearCombination _ _ _ _ j.lt_succ_self]
  rfl
variable {O : GrowthLiftData D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G)
include h hG
theorem saturated_of_lift_base (hb : ThresholdWeightSplit p η' l' lowerWeight2 upperWeight) (hS : MeasurableSet S) {x : DigitFamily W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : LinearGroup p j} (hg : Base g) :
    SaturatedFiltration O (zeroTwoThreeWeight p l') (S.indicator lowerWeight2) (S.indicator upperWeight) (fibreInterp p (zeroTwoThreePoints p)
      (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1)))
        (6 : ZMod p)) := by
  have hE := nondegenerate_pair_evenLinearForm g zero_ne_one
  have ny := equivariantPolarFamily_smul (O.lift_up h hG).symmetric2 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Invariant2 (pair2 (evenForm (basisImage g 0)) (evenForm (basisImage g 1)))
      (component2 x (fun E => l'.toNNReal • G.up (j + 1) E) (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) v) := fun v =>
    (fixedByStabilizer_pair_box hx.symmetric2.eqv ny.eqv (nondegenerate_shear hE v).1).mono (nondegenerate_shear hE v).2.1
  refine ⟨((is_fibre_closed_subcone_fixed_by_stabilizer _).fib _ _ _ fun v _ => fix v).mono hg.of_determined, eventually_matches_growth_of_subfamily_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert IsEventualGramLift.eval2 h hG (zeroTwoThreePoints p) (fun v _ => (hx.shifted_step_matches_growth_and_map h hG g v).1) (6 : ZMod p) using 1
    rw [constant_weight_pair zero_ne_one, zeroTwoThreeWeight, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.map_fibre_interp h hG, hb.saturated_of_lift_base _ _ _ _ (independent_survives g zero_ne_one) S hS, hg.pencil_line_six_eq_single_zero, hg.pencil_line_two_eq_single_one,
      box_sum_eq_graph_subgroup_pair O h hG g zero_ne_one, transformed_growth_sum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← box_sum_eq_graph_subgroup_pair O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.fibre_interp_shifted_step_approx_and_polar2 h hG hE (zeroTwoThreePoints p) (card_zeroTwoThree h).ge (six_not_mem_zeroTwoThreePoints h)).1
    have n₂ := controlledApprox_unit_matrix D (by linarith [h.hSevenLeP4]) hE (is_unit_base_matrix h)
      (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeWeight p l') (hb.hp.indicator3 hS))
      (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeWeight p l') (hb.hm.indicator3 hS))
    have e := (family_prefix_sum_matrix_and_expansion (W := W) (nondegenerate_fin_two_of_pair hE) _ (is_unit_base_matrix h)).1
    rw [familyResidueSum, familyResidueSum, finsetBoxSum_split_pair, finsetBoxSum_split_pair, hg.stepIntegral_eq_zero, hg.base_matrix_second_row_eq_input_coord_one] at e
    rw [scaled_pair_box_eq_branch_degrees D hb h hS _ hE, familyResidueSum, finsetBoxSum_split_pair] at n₁
    rw [hg.stepIntegral_eq_zero, hg.base_matrix_second_row_eq_input_coord_one] at n₂
    simp only [baseMatrix2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, slot_compression_zero_one, slot_compression_zero_val_cast] at n₂
    rw [basePairPrefixSum, e]
    exact controlled_trans n₁ (controlled_approx_symm n₂)
  · obtain ⟨-, hFiltered, iA⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_input_var_coord_two (p := p) (j := j))
    have i := iA.mono hg.of_determined fun _ _ e => e
    obtain ⟨hNondegX, -, iX⟩ := nondegenerate_pair_iff.1 ((nondegenerate_pair_iff.2 ⟨hE, hFiltered, i⟩).comp
      (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) :
        Uniform2 (pair2 (evenForm (basisImage g 0)) (pair2 (evenForm (basisImage g 1)) (evenBasisForm p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_renaming_conditional_perm hNondegX iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenForm (basisImage g 0) (τ.1.symm ω) = evenForm (basisImage g 0) ω + evenBasisForm p j 2 ω := congrFun t₁
    have hInvActionInvariant : ∀ ω, evenForm (basisImage g 1) (τ.1.symm ω) = evenForm (basisImage g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have hInputCoordFixed : rename2 τ (evenBasisForm p j 2) = evenBasisForm p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, hInputCoordFixed, ?_⟩
    · rw [hg.input_coord_zero_eq_linear_combo_six]; funext ω; simp only [Function.comp_apply, tX, hInvActionInvariant]; ring
    · rw [hg.input_coord_one_eq_linear_combo_two]; funext ω; simp only [Function.comp_apply, tX, hInvActionInvariant]; ring
    rw [box_comm, zeroTwoThreeWeight, ← fibre_interp_box_smul_partition_element hFiltered i.symm _ _ fun v _ => fix v]
    refine (is_fibre_closed_subcone_fixed_set {τ}).fib _ _ _ (fun v hFiberMem _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hFiberMem
    obtain ⟨linearMap, fL, -⟩ := nondegenerate_shear hE (s : OnePoint (ZMod p))
    obtain ⟨hPairNondegenerate, hLeftNondegenerate, -⟩ := nondegenerate_pair_iff.1 linearMap
    have hRenameProjectiveForm : rename2 τ (projectiveForm (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveForm (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) (s : OnePoint (ZMod p)) ω + evenBasisForm p j 2 ω := by
      funext ω; simp only [projectiveForm, Function.comp_apply, tX, hInvActionInvariant]; ring
    rw [e, Function.Embedding.coeFn_mk, component2, smul_box2, smul_box2, hx.symmetric2.eqv τ _ hPairNondegenerate, ny.eqv τ _ hLeftNondegenerate,
      smul_comm, smul_partitionElement τ hFiltered.1, hInputCoordFixed, hRenameProjectiveForm,
      show rename2 τ (projectiveCompanion (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hInvActionInvariant,
      box_comm (x _), box_comm (x _)]
    exact box_sum_add_eq_of_partition_bound hx.symmetric2.eqv hx.le (nondegenerate_pair_iff.2 ⟨linearMap, hFiltered, i.mono fL fun _ _ e => e⟩)
      (ny.outputNode _ hLeftNondegenerate) (ny.eqv.perm_apply_eq_of_fixes_torsion hLeftNondegenerate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
