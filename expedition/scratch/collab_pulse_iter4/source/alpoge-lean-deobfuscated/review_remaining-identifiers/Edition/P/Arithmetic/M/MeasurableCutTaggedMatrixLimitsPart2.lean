/- Reading edition
Defines energy restricted to a measurable set, computes matching squared norms for the
limit pair and target degree, and constructs a tagged matrix limit from a saturated
filtration.
-/

module

public import P.CoordinateModels.B.BranchWeightTransitionDecompositionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation.LocalConstruction
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

class MeasurableCutSet where
  S : Set ℝ
  measurableSet_carrier : MeasurableSet S
variable [K : MeasurableCutSet]
def energy (η l : ℝ) : ℝ → ℝ≥0 := K.S.indicator (PrimeCoordinates.energy η l)
theorem energy_eq_indicator (η l : ℝ) : energy η l = K.S.indicator (PrimeCoordinates.energy η l) := rfl
theorem energy_admissible (η l : ℝ) : isAdmissibleWeight p (energy η l) := (PrimeCoordinates.energy_admissible η l).indicator3 K.measurableSet_carrier
section NumericalBounds2
variable {leftWeight2 rightWeight3 : ℝ → ℝ≥0}
theorem transitionWeights_sub_branch_cut (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    transitionWeights η l j (zeroTwoThreeMass p l') (K.S.indicator leftWeight2) i μ - doubleLowerThreshold η' l' = transitionWeights η l j (upperThreshold η' l') (energy η' l') i μ ∧
      transitionWeights η l j (zeroTwoThreeMass p l') (K.S.indicator rightWeight3) i μ - doubleLowerThreshold η' l' = transitionWeights η l j (upperThreshold η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : K.S.indicator leftWeight2 μ - doubleLowerThreshold η' l' = energy η' l' μ := by
    by_cases hS : μ ∈ K.S <;> simp [energy, hS, v₂]
  have minus : K.S.indicator rightWeight3 μ - doubleLowerThreshold η' l' = 0 := by
    by_cases hS : μ ∈ K.S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [residue_eq_upper_add_lower h']
  by_cases hw : μ ∈ joinShiftedUnit η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [transitionWeights, windowIndicator, ite_apply, hw, lt, lt.ne]
    · simp [transitionWeights, windowIndicator, ite_apply, hw, plus, minus]
    · simp [transitionWeights, windowIndicator, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [transitionWeights, windowIndicator, ite_apply, hw, i₀, plus, minus]
theorem indicator_energy_mul (hb : BranchWeights p η' l' leftWeight2 rightWeight3) (h' : PrimeCoordinates.WindowParameterBounds p η' l') {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (K.S.indicator leftWeight2 μ * energy η' l' μ : ℝ) = energy η' l' μ * energy η' l' μ + doubleLowerThreshold η' l' * energy η' l' μ := by
  by_cases hS : μ ∈ K.S
  · simpa [energy, hS] using hb.indicator_energy_mul h' (Set.subset_univ _) hμ
  · simp [energy, hS]
end NumericalBounds2

def limitPair (O : GrowthActionCompatibility D η l G) (η' l' : ℝ) (a b : LevelVector p j) : O.T.N.F :=
  upperThreshold η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (energy η' l') (reduceCoeffs a)
def targetDegree (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  degree4 D η l j (upperThreshold η' l') (energy η' l') (inputCoord p j 0) ⊞₂ degree4 D η l j (upperThreshold η' l') 0 (inputCoord p j 1)

variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : PrimeCoordinates.WindowParameterBounds p η l) (hG : Good D η l j G)
include h hG
theorem norm_limitPair_sq : norm2 (limitPair O η' l' (basisVector 0) (basisVector 1)) ^ 2 =
    upperThreshold η' l' ^ 2 * (2 * (j * dyadicScale η)) + ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p := by
  rw [limitPair, normOf_box_sq, normOf_smul, mul_pow, norm_generator_pair_sq O h hG, ← inner_self (O.Z.F _ _),
    O.Z.gram_F_F_same (energy_admissible η' l') (energy_admissible η' l') (reduceCoeffs_basis_ne_zero 0), O.extendedGroupLaw h hG, inner_smul_left2,
    ((cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)).weight3 (energy_admissible η' l')).1 _ (reduceCoeffs_basis_ne_zero 0)]
  ring
omit hG in
theorem norm_targetDegree_sq : norm2 (targetDegree D η l j η' l') ^ 2 =
    upperThreshold η' l' ^ 2 * (2 * (j * dyadicScale η)) + ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p := by
  have zero : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
  rw [← inner_self, targetDegree, degree4, degree4, (weighted_digit_sum_add_split D (transition_weights_admissible (energy_admissible η' l')) (transition_weights_admissible zero)
    (transition_weights_admissible (energy_admissible η' l')) (transition_weights_admissible zero) (generalPosition_pair zero_ne_one).exists_uniform_multiplier_of_lifts).2, ← degree4, ← degree4,
    gram_transition_digit_sums h (energy_admissible η' l') (energy_admissible η' l') (generalPosition_inputCoord 0).exists_uniform_multiplier_of_lifts, gram_transition_digit_sums h zero zero (generalPosition_inputCoord 1).exists_uniform_multiplier_of_lifts]
  simp
  ring

variable {O} (h' : PrimeCoordinates.WindowParameterBounds p η' l') {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {u : W.M.F}
include h'
theorem matches_growth_rescaled (hu : EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (zeroTwoThreeMass p l')) u) (i : ℕ) :
    EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η' l')) (shiftedPairModel j (doubleLowerThreshold η' l') u i) := by
  refine matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i) ?_
  have e : indicatorWeight3 {0, 1} (upperThreshold η' l') = indicatorWeight3 {0, 1} (zeroTwoThreeMass p l') +
      (doubleLowerThreshold η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [indicatorWeight_pair zero_ne_one, indicatorWeight_pair zero_ne_one, residue_eq_upper_add_lower h', smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu).box h hG ((matches_growth_shear h hG i).smul h hG (doubleLowerThreshold η' l'))

theorem model_integral_pos (hb : BranchWeights p η' l' leftWeight2 rightWeight3)
    (hu : SaturatedFiltration O (zeroTwoThreeMass p l') (K.S.indicator leftWeight2) (K.S.indicator rightWeight3) u) (i : ℕ) :
    norm2 (limitPair O η' l' (basisVector 0) (basisVector 1)) ^ 2 ≤ pairing2 (O.inducedMap (shiftedPairModel j (doubleLowerThreshold η' l') u i)) (limitPair O η' l' (basisVector 0) (basisVector 1)) := by
  have hψ := energy_admissible (p := p) η' l'
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 g₀.exists_uniform_multiplier_of_lifts
  have hBasisPair := cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)
  set V := O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1) with hV
  set ψ := O.Z.F (energy η' l') (reduceCoeffs (basisVector 0 : LevelVector p j)) with hLiftMem7
  set n := coordinatePairCorrection W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * dyadicScale η)) ≤ pairing2 (O.inducedMap n) V := by
    rw [hV, generator_pair_eq_graph_basis O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (gram_le_gram_graph_map O _ _)
    have f₀ := (symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀
    have f₁ := (symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₁
    have par : _ + _ = _ := orthogonal_top_neg (W := W) (on_of_fixed (pairExpansion_shear_is_input i) (fixed_box_of_eqv (symmetric_up h hG).eqv (symmetric_up h hG).eqv g₀.exists_uniform_multiplier_of_lifts))
    rw [pairExpansion_shear_neg, (pairExpansion_shear_is_input i).top, inner_comm, gram_box_add g₀.exists_uniform_multiplier_of_lifts (f₀.mono (fst_factors_through_pair _ _)) (f₁.mono (snd_factors_through_pair _ _)),
      (partitionElement_pair_of_indep ind).1, gram_box_indep ind (polar_partitionElement u₀.1) (partitionElement_fixedByStabilizer u₀.1) (partitionElement_fixedByStabilizer u₁.1) f₁, box_comm,
      gram_box_indep ind.symm (polar_partitionElement u₁.1) (partitionElement_fixedByStabilizer u₁.1) (partitionElement_fixedByStabilizer u₀.1) f₀, (hG.up_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.up_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [inner_comm]
    linarith
  have n₂ : -∫ μ, (energy η' l' μ : ℝ) ∂logMeasure p ≤ pairing2 (O.inducedMap n) ψ := by
    have m₀ := (O.mass2 h hG hψ (shearToBase p j i) 0 0).2
    have m₁ := (O.mass2 h hG hψ (shearToBase p j i) 1 0).2
    rw [(survives_shearToBase i).2.2 0 (by omega) (by omega), O.extendedGroupLaw h hG] at m₀ m₁
    rw [hn, ← pairExpansion_shear_neg, pairExpansion_neg_eq_box _ zero_ne_one, GrowthActionCompatibility.inducedMap,
      (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_single_neg h hG _ 0)) (mem_growth_closure_of_matches (matches_growth_single_neg h hG _ 1))).2.1, inner_comm]
    refine le_trans (le_of_eq ?_) (inner_box_left_of_compatible _ _ _)
    rw [inner_comm, inner_comm ψ, m₀, m₁]
    simp
  have c₁ : zeroTwoThreeMass p l' * (2 * (j * dyadicScale η)) ≤ pairing2 V (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_box_left_of_compatible _ _ _)).trans (inner_box_left_of_compatible _ _ _))
    rw [inner_smul_right2, inner_self, norm_generator_pair_sq O h hG, (hBasisPair.weight3 (hb.hp.indicator3 K.measurableSet_carrier)).1 _ (by simp),
      (hBasisPair.weight3 (hb.hm.indicator3 K.measurableSet_carrier)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p + doubleLowerThreshold η' l' * ∫ μ, (energy η' l' μ : ℝ) ∂logMeasure p ≤
      pairing2 ψ (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_box_left_of_compatible _ _ _)).trans (inner_box_left_of_compatible _ _ _))
    have hd : (Finsupp.single 0 1 : CoordSpace p) ≠ 0 := by simp
    have hθ : isAdmissibleWeight p fun _ => doubleLowerThreshold η' l' := isAdmissibleWeight.const _
    have add := inner_box_left_of_compatible (O.Z.F (energy η' l') (Finsupp.single 0 1)) (O.Z.F (energy η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => doubleLowerThreshold η' l') (Finsupp.single 0 1))
    rw [← O.Z.F_add_weight hψ hθ hd, O.Z.gram_F_F_same hψ hψ hd, O.Z.gram_F_F_same hψ hθ hd, O.Z.gram_F_F_same hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [inner_smul_right2, inner_comm, hLiftMem7, (hBasisPair.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis,
      O.Z.gram_F_F_same hψ (hb.hp.indicator3 K.measurableSet_carrier) hd, O.Z.gram_F_F_indep hψ (hb.hm.indicator3 K.measurableSet_carrier) (linear_independent_basis_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.extendedGroupLaw h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_support_eq_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [indicator_energy_mul hb h' hμ]
  rw [shiftedPairModel, GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu.single_coordinate_condition))
    (mem_growth_closure_of_matches ((matches_growth_shear h hG i).smul h hG (doubleLowerThreshold η' l')))).2.1, O.T.transfer_smul2, norm_limitPair_sq O h hG, inner_comm]
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  have b₁ := inner_box_left_of_compatible (O.inducedMap u) (upperThreshold η' l' • V) ψ
  have b₂ := inner_box_left_of_compatible (O.inducedMap n) (upperThreshold η' l' • V) ψ
  rw [inner_smul_right2] at b₁ b₂
  rw [inner_smul_right2, limitPair, ← hV, ← hLiftMem7, inner_comm _ (O.inducedMap u), inner_comm _ (O.inducedMap n)]
  rw [inner_comm] at c₁ c₂
  rw [residue_eq_upper_add_lower h', NNReal.coe_add] at c₁
  have r := (upperThreshold η' l').coe_nonneg
  have t := (doubleLowerThreshold η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure HasTaggedMatrixLimit (O : GrowthActionCompatibility D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  hRouteSlots : Φ ∈ closedLevelSet G 1 {0, 1} (upperThreshold η' l')
  inducedMap : O.inducedMap Φ = limitPair O η' l' (basisVector 0) (basisVector 1)
  on : SupportedOn (pairIndexSet p j 0 1) Φ
  controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) Φ (targetDegree D η l j η' l')
  cut : Invariant2 (digitCoordPair p j 0 1) Φ → cut2 W (doubleLowerThreshold η' l') u = Φ

theorem exists_limit_of_cauchy (hb : BranchWeights p η' l' leftWeight2 rightWeight3)
    (hu : SaturatedFiltration O (zeroTwoThreeMass p l') (K.S.indicator leftWeight2) (K.S.indicator rightWeight3) u) : ∃ Φ, HasTaggedMatrixLimit O η' l' u Φ := by
  have hp : 3 ≤ p := by linarith [h.hScaledBound8]
  have weight3 := fun {a} (ha : isAdmissibleWeight p a) => transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeMass p l') ha
  obtain ⟨C, up⟩ := model_integral_le_pow D hp (weight3 (hb.hp.indicator3 K.measurableSet_carrier)) (weight3 (hb.hm.indicator3 K.measurableSet_carrier)) (doubleLowerThreshold η' l') hu.fix hu.controlled_approx_of_same_point
    (ξ := targetDegree D η l j η' l') (by
      rw [targetDegree, degree4, degree4]
      congr 1
      · exact weighted_digit_sum_congr D (transition_weights_admissible (energy_admissible η' l'))
          (fun i => (weight3 (hb.hp.indicator3 K.measurableSet_carrier) i).sub2 measurable_const)
          (fun i _ μ hμ => (transitionWeights_sub_branch_cut hb h' i hμ).1.symm) (generalPosition_inputCoord 0).exists_uniform_multiplier_of_lifts
      · exact weighted_digit_sum_congr D (transition_weights_admissible (isAdmissibleWeight.const 0))
          (fun i => (weight3 (hb.hm.indicator3 K.measurableSet_carrier) i).sub2 measurable_const)
          (fun i _ μ hμ => (transitionWeights_sub_branch_cut hb h' i hμ).2.symm) (generalPosition_inputCoord 1).exists_uniform_multiplier_of_lifts)
  set basisPairValue := limitPair O η' l' (basisVector 0) (basisVector 1)
  set β : ℕ → ℕ → W.M.F := fun m N => prefixBarycenter (fun i => shiftedPairModel j (doubleLowerThreshold η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have single_coordinate_condition : ∀ m N, EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η' l')) (β m N) := fun m N =>
    EventuallyMatchesGrowth.average2 h hG (fun i => matches_growth_rescaled h hG h' hu.single_coordinate_condition (m + i)) N
  have low : ∀ m N, norm2 basisPairValue ^ 2 ≤ pairing2 (O.inducedMap (β m N)) basisPairValue := fun m N => by
    rw [hβ, GrowthActionCompatibility.inducedMap, map_finite_average h hG O.T fun i => mem_growth_closure_of_matches (matches_growth_rescaled h hG h' hu.single_coordinate_condition (m + i))]
    exact gram_lower_bound_average (fun i => model_integral_pos h hG h' hb hu (m + i)) N
  have hDistSqAddSqLe : ∀ m N, dist (O.inducedMap (β m N)) basisPairValue ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [norm_targetDegree_sq h, ← norm_limitPair_sq O h hG] at this
    rw [dist_sq_eq_norm_sq_sub_inner, norm_graph_map]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hGraphTendsto : ∀ m, Tendsto (fun N => O.inducedMap (β m N)) atTop (𝓝 basisPairValue) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe m N])) ε)
  have iso : ∀ {x y}, x ∈ growthMatchingClosure G 1 → y ∈ growthMatchingClosure G 1 → dist (O.inducedMap x) (O.inducedMap y) = dist x y := fun hx hy =>
    (map_preserves_cone_geometry h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hGraphTendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_growth_closure_of_matches (single_coordinate_condition 0 _)) (mem_growth_closure_of_matches (single_coordinate_condition 0 _))] using this
  have hRouteSlots : Φ ∈ closedLevelSet G 1 {0, 1} (upperThreshold η' l') := mem_closure_of_tendsto lim (Eventually.of_forall (single_coordinate_condition 0))
  have inducedMap : O.inducedMap Φ = basisPairValue := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hGraphTendsto 0)
    simpa only [iso (mem_growth_closure_of_matches (single_coordinate_condition 0 _)) (closedLevelSet.mem_growth_matching_closure hRouteSlots)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← inducedMap, iso (mem_growth_closure_of_matches (single_coordinate_condition m _)) (closedLevelSet.mem_growth_matching_closure hRouteSlots)] using tendsto_iff_dist_tendsto_zero.1 (hGraphTendsto m))
  have on : SupportedOn (pairIndexSet p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_doubling_element (p := p) (j := j) I
    refine (fixed_set_closed_subcone {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((fixed_set_closed_subcone {γ}).1.closed_convex_nonempty (fixed_set_closed_subcone {γ}).2) fun i _ _ e => ?_
    exact e ▸ shifted_pair_model_supported hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, hRouteSlots, inducedMap, on, le_antisymm ?_ (asymptotic_dist_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, cut2 W (doubleLowerThreshold η' l') u = stabilizerProj (digitCoordPair p j 0 1) (shiftedPairModel j (doubleLowerThreshold η' l') u i) := fun i => by
      rw [signedStep_eq (pairExpansion_shear_is_input i) hu.fix, pairExpansion_shear_neg, shiftedPairModel]
    have cone := stabilizer_fixed_closed_subcone (X := W.M.F) (digitCoordPair p j 0 1)
    have h₁ : norm2 (cut2 W (doubleLowerThreshold η' l') u) ^ 2 ≤ pairing2 Φ (cut2 W (doubleLowerThreshold η' l') u) :=
      gram_lower_bound_limit lim fun N => gram_lower_bound_average (fun i => by rw [pr (0 + i)]; exact (subcone_projection_estimates cone.1 cone.2 _).2.1.ge) N
    have h₂ := (subcone_projection_estimates cone.1 cone.2 (shiftedPairModel j (doubleLowerThreshold η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := model_integral_pos h hG h' hb hu 0
    rw [← stabilizerProj, ← pr 0] at h₂
    rw [show limitPair O η' l' (basisVector 0) (basisVector 1) = O.inducedMap Φ from inducedMap.symm, norm_graph_map,
      (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_rescaled h hG h' hu.single_coordinate_condition 0)) (closedLevelSet.mem_growth_matching_closure hRouteSlots)).2.2] at h₃
    have h₄ := dist_sq_eq_norm_sq_sub_inner Φ (cut2 W (doubleLowerThreshold η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end ArithmeticCore.E.PreliminaryApproximation.LocalConstruction
