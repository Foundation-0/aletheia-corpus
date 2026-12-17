/- Reading edition
Builds the paired lift vector from two basis directions, computes its squared norm, and
shows a tagged matrix limit exists with the prescribed projection, support, approximation
and cut properties.
-/

module

public import P.AuxiliaryBounds.B.BranchWeightTransitionIdentities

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

def taggedPair (O : GrowthLiftData D η l G) (η' l' : ℝ) (a b : PrimePowerCoordSpace p j) : O.T.N.F :=
  upperThreshold η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (energy η' l') (reduceCoeffs a)
def inputPairModel (D : WeightedSupportData W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  degree4 D η l j (upperThreshold η' l') (energy η' l') (evenBasisForm p j 0) ⊞₂ degree4 D η l j (upperThreshold η' l') 0 (evenBasisForm p j 1)

variable [W.IsDense] (O : GrowthLiftData D η l G) (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G)
include h hG
theorem norm_tagged_basis_pair_sq : norm2 (taggedPair O η' l' (basisVector 0) (basisVector 1)) ^ 2 =
    upperThreshold η' l' ^ 2 * (2 * (j * logWindowWidth η)) + ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p := by
  have hψ := is_admissible_weight_energy (p := p) η' l'
  rw [CauchyBounds.taggedPair, normOf_box_sq, normOf_smul, mul_pow, normFromZero_basis_pair_sq O h hG, ← inner_self (O.Z.F _ _),
    O.Z.gram_F_F_same hψ hψ (reduceCoeffs_basis_ne_zero 0), O.extendedGroupLaw h hG, inner_smul_left2,
    ((cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)).weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0)]
  ring
omit hG in
theorem norm_input_pair_model_sq : norm2 (inputPairModel D η l j η' l') ^ 2 =
    upperThreshold η' l' ^ 2 * (2 * (j * logWindowWidth η)) + ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p := by
  have hψ := is_admissible_weight_energy (p := p) η' l'
  have h0 : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
  rw [← inner_self, CauchyBounds.inputPairModel, degree4, degree4, (digitWeightedSum_add_weights_box D (is_admissible_weight_degree_weight hψ) (is_admissible_weight_degree_weight h0)
    (is_admissible_weight_degree_weight hψ) (is_admissible_weight_degree_weight h0) (generalPosition_pair_evenBasisForm zero_ne_one).exists_uniform_multiplier_of_lifts).2, ← degree4, ← degree4,
    gram_degree h hψ hψ (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts, gram_degree h h0 h0 (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts]
  simp
  ring
variable {O} (h' : PrimeCoordinates.WindowBounds p η' l') {lowerWeight2 upperWeight : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
include h'
theorem eventually_matches_growth_shifted_pair_model (hu : IsEventualGramLift G 1 (constantWeight {0, 1} (zeroTwoThreeWeight p l')) u) (i : ℕ) :
    IsEventualGramLift G 1 (constantWeight {0, 1} (upperThreshold η' l')) (shiftedJointPartition j (doubleLowerThreshold η' l') u i) := by
  have e : constantWeight {0, 1} (upperThreshold η' l') = constantWeight {0, 1} (zeroTwoThreeWeight p l') +
      (doubleLowerThreshold η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [constant_weight_pair zero_ne_one, constant_weight_pair zero_ne_one, residue_eq_upper_add_lower h', smul_add, add_add_add_comm]
    simp
  refine eventually_matches_growth_of_subfamily_eq h hG (subFamily_pairShear_eq_one i) ?_
  rw [e]
  exact (eventually_matches_growth_of_subfamily_eq h hG (subFamily_pairShear_eq_one i).symm hu).box h hG ((eventuallyMatchesGrowth_jointPairPartition h hG i).smul h hG (doubleLowerThreshold η' l'))
theorem model_integral_pos (hb : ThresholdWeightSplit p η' l' lowerWeight2 upperWeight) (hS : MeasurableSet S) (hA : joinShiftedUnit η' l' ⊆ S)
    (hu : SaturatedFiltration O (zeroTwoThreeWeight p l') (S.indicator lowerWeight2) (S.indicator upperWeight) u) (i : ℕ) :
    norm2 (taggedPair O η' l' (basisVector 0) (basisVector 1)) ^ 2 ≤
      pairing2 (O.inducedMap (shiftedJointPartition j (doubleLowerThreshold η' l') u i)) (taggedPair O η' l' (basisVector 0) (basisVector 1)) := by
  have hψ := is_admissible_weight_energy (p := p) η' l'
  have g₀ := generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 g₀.exists_uniform_multiplier_of_lifts
  have hBasisPair := cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)
  set V := O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1) with hV
  set ψ := O.Z.F (energy η' l') (reduceCoeffs (basisVector 0 : PrimePowerCoordSpace p j)) with hDet
  set n := jointPairPartition W j (2 * i + 2) (2 * i + 3) with hn
  have hGramLower : -(2 * (j * logWindowWidth η)) ≤ pairing2 (O.inducedMap n) V := by
    rw [hV, growthGenerator_basis_pair_eq_graph O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (gram_le_gram_map_map O _ _)
    have f₀ := (equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀
    have f₁ := (equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₁
    have par : _ + _ = _ := orthogonal_top_neg (W := W)
      (on_of_fixed (shear_to_base_expansion_is_input_var i) (fixedByStabilizer_pair_box (equivariantPolarFamily_up h hG).eqv (equivariantPolarFamily_up h hG).eqv g₀.exists_uniform_multiplier_of_lifts))
    rw [pair_expansion_neg_shear_to_base, (shear_to_base_expansion_is_input_var i).top, inner_comm,
      gram_box_add g₀.exists_uniform_multiplier_of_lifts (f₀.mono (fst_factors_through_pair _ _)) (f₁.mono (snd_factors_through_pair _ _)), (partitionElement_pair_of_indep ind).1,
      gram_box_indep ind (polar_partitionElement u₀.1) (partitionElement_fixedByStabilizer u₀.1) (partitionElement_fixedByStabilizer u₁.1) f₁, box_comm,
      gram_box_indep ind.symm (polar_partitionElement u₁.1) (partitionElement_fixedByStabilizer u₁.1) (partitionElement_fixedByStabilizer u₀.1) f₀,
      (hG.up_properties_of_le h j.le_succ).2.2.2.2.1 _ u₀, (hG.up_properties_of_le h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [inner_comm]
    linarith
  have hNegEnergyLe : -∫ μ, (energy η' l' μ : ℝ) ∂logMeasure p ≤ pairing2 (O.inducedMap n) ψ := by
    have m₀ := (O.mass2 h hG hψ (pairShear p j i) 0 0).2
    have m₁ := (O.mass2 h hG hψ (pairShear p j i) 1 0).2
    rw [(survives_shear_to_base i).2.2 0 (by omega) (by omega), O.extendedGroupLaw h hG] at m₀ m₁
    rw [hn, ← pair_expansion_neg_shear_to_base, pair_expansion_neg_eq_box_sum _ zero_ne_one, GrowthLiftData.inducedMap,
      (to_filtration_dist_add_gram h hG O.T (mem_closure_of_eventually_matches_growth (eventuallyMatchesGrowth_single_neg h hG _ 0)) (mem_closure_of_eventually_matches_growth (eventuallyMatchesGrowth_single_neg h hG _ 1))).2.1,
      inner_comm]
    refine le_trans (le_of_eq ?_) (inner_box_left_of_compatible _ _ _)
    rw [inner_comm, inner_comm ψ, m₀, m₁]
    simp
  have hScaledLe : zeroTwoThreeWeight p l' * (2 * (j * logWindowWidth η)) ≤ pairing2 V (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_box_left_of_compatible _ _ _)).trans (inner_box_left_of_compatible _ _ _))
    rw [inner_smul_right2, inner_self, normFromZero_basis_pair_sq O h hG, (hBasisPair.weight3 (hb.hp.indicator3 hS)).1 _ (by simp),
      (hBasisPair.weight3 (hb.hm.indicator3 hS)).1 _ (by simp)]
    simp
  have hEnergySq : ∫ μ, (energy η' l' μ * energy η' l' μ : ℝ) ∂logMeasure p +
      doubleLowerThreshold η' l' * ∫ μ, (energy η' l' μ : ℝ) ∂logMeasure p ≤ pairing2 ψ (O.inducedMap u) := by
    rw [hu.inducedMap]
    refine le_trans ?_ ((add_le_add le_rfl (inner_box_left_of_compatible _ _ _)).trans (inner_box_left_of_compatible _ _ _))
    have hd : (Finsupp.single 0 1 : CoordSpace p) ≠ 0 := by simp
    have hθ : isAdmissibleWeight p fun _ => doubleLowerThreshold η' l' := isAdmissibleWeight.const _
    have add := inner_box_left_of_compatible (O.Z.F (energy η' l') (Finsupp.single 0 1))
      (O.Z.F (energy η' l') (Finsupp.single 0 1)) (O.Z.F (fun _ => doubleLowerThreshold η' l') (Finsupp.single 0 1))
    rw [← O.Z.F_add_weight hψ hθ hd, O.Z.gram_F_F_same hψ hψ hd, O.Z.gram_F_F_same hψ hθ hd,
      O.Z.gram_F_F_same hψ (hψ.add hθ) hd, integral_mul_const, mul_comm] at add
    rw [inner_smul_right2, inner_comm, hDet, (hBasisPair.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), reduce_coeffs_basis,
      O.Z.gram_F_F_same hψ (hb.hp.indicator3 hS) hd,
      O.Z.gram_F_F_indep hψ (hb.hm.indicator3 hS) (linearIndependent_single_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.extendedGroupLaw h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_support_eq_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_mul_energy_eq h' hA hμ]
  rw [shiftedJointPartition, GrowthLiftData.inducedMap, (to_filtration_dist_add_gram h hG O.T (mem_closure_of_eventually_matches_growth (eventually_matches_growth_of_subfamily_eq h hG (subFamily_pairShear_eq_one i).symm hu.eventually_matches_growth_apply))
    (mem_closure_of_eventually_matches_growth ((eventuallyMatchesGrowth_jointPairPartition h hG i).smul h hG (doubleLowerThreshold η' l')))).2.1, O.T.transfer_smul2,
    CauchyBounds.norm_tagged_basis_pair_sq O h hG, inner_comm]
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  have b₁ := inner_box_left_of_compatible (O.inducedMap u) (upperThreshold η' l' • V) ψ
  have b₂ := inner_box_left_of_compatible (O.inducedMap n) (upperThreshold η' l' • V) ψ
  rw [inner_smul_right2] at b₁ b₂
  rw [inner_smul_right2, CauchyBounds.taggedPair, ← hV, ← hDet, inner_comm _ (O.inducedMap u), inner_comm _ (O.inducedMap n)]
  rw [inner_comm] at hScaledLe hEnergySq
  rw [residue_eq_upper_add_lower h', NNReal.coe_add] at hScaledLe
  have r := (upperThreshold η' l').coe_nonneg
  have t := (doubleLowerThreshold η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left hScaledLe r, mul_le_mul_of_nonneg_left b₂ t,
    mul_le_mul_of_nonneg_left hNegEnergyLe t, mul_le_mul_of_nonneg_left hGramLower (mul_nonneg t r)]
structure HasTaggedMatrixLimit (O : GrowthLiftData D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  hClosure21 : Φ ∈ constantWeightGrowthClosure G 1 {0, 1} (upperThreshold η' l')
  inducedMap : O.inducedMap Φ = taggedPair O η' l' (basisVector 0) (basisVector 1)
  on : SupportedOn (pairDigitIndices p j 0 1) Φ
  controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) Φ (inputPairModel D η l j η' l')
  cut : Invariant2 (evenBasisPair p j 0 1) Φ → cut2 W (doubleLowerThreshold η' l') u = Φ

theorem exists_limit_of_cauchy (hb : ThresholdWeightSplit p η' l' lowerWeight2 upperWeight) (hS : MeasurableSet S) (hA : joinShiftedUnit η' l' ⊆ S)
    (hu : SaturatedFiltration O (zeroTwoThreeWeight p l') (S.indicator lowerWeight2) (S.indicator upperWeight) u) : ∃ Φ, HasTaggedMatrixLimit O η' l' u Φ := by
  have weight3 := fun {a} (ha : isAdmissibleWeight p a) =>
    is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := zeroTwoThreeWeight p l') ha
  obtain ⟨C, up⟩ := model_integral_le_pow D (by linarith [h.hSevenLeP4]) (weight3 (hb.hp.indicator3 hS))
    (weight3 (hb.hm.indicator3 hS)) (doubleLowerThreshold η' l') hu.fix hu.controlled_approx_of_same_point
    (ξ := CauchyBounds.inputPairModel D η l j η' l') (by
      rw [CauchyBounds.inputPairModel, degree4, degree4]
      congr 1
      · exact weighted_digit_sum_congr D (is_admissible_weight_degree_weight (is_admissible_weight_energy η' l'))
          (fun i => (weight3 (hb.hp.indicator3 hS) i).sub2 measurable_const)
          (fun i _ μ hμ => (branch_transition_weights_sub_double_lower hb h' hA i hμ).1.symm) (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts
      · exact weighted_digit_sum_congr D (is_admissible_weight_degree_weight (isAdmissibleWeight.const 0))
          (fun i => (weight3 (hb.hm.indicator3 hS) i).sub2 measurable_const)
          (fun i _ μ hμ => (branch_transition_weights_sub_double_lower hb h' hA i hμ).2.symm) (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts)
  set tagLimit := CauchyBounds.taggedPair O η' l' (basisVector 0) (basisVector 1)
  set β : ℕ → ℕ → W.M.F := fun m N => prefixBarycenter (fun i => shiftedJointPartition j (doubleLowerThreshold η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have hLimitFamily := fun i => CauchyBounds.eventually_matches_growth_shifted_pair_model h hG h' hu.eventually_matches_growth_apply i
  have eventually_matches_growth_apply : ∀ m N, IsEventualGramLift G 1 (constantWeight {0, 1} (upperThreshold η' l')) (β m N) := fun m N =>
    IsEventualGramLift.frobenius_lift h hG (fun i => hLimitFamily (m + i)) N
  have low : ∀ m N, norm2 tagLimit ^ 2 ≤ pairing2 (O.inducedMap (β m N)) tagLimit := fun m N => by
    rw [hβ, GrowthLiftData.inducedMap, to_filtration_frobenius_lift h hG O.T fun i => mem_closure_of_eventually_matches_growth (hLimitFamily (m + i))]
    exact le_gram_frobeniusLift (fun i => CauchyBounds.model_integral_pos h hG h' hb hS hA hu (m + i)) N
  have hDistSqAddSqLe : ∀ m N, dist (O.inducedMap (β m N)) tagLimit ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [CauchyBounds.norm_input_pair_model_sq h, ← CauchyBounds.norm_tagged_basis_pair_sq O h hG] at this
    rw [dist_sq_eq_norm_sq_sub_inner, norm_from_zero_map]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hTendsto : ∀ m, Tendsto (fun N => O.inducedMap (β m N)) atTop (𝓝 tagLimit) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe m N])) ε)
  have iso : ∀ {x y}, x ∈ eventualGramLiftClosure G 1 → y ∈ eventualGramLiftClosure G 1 → dist (O.inducedMap x) (O.inducedMap y) = dist x y :=
    fun hx hy => (to_filtration_dist_add_gram h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hTendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_closure_of_eventually_matches_growth (eventually_matches_growth_apply 0 _)) (mem_closure_of_eventually_matches_growth (eventually_matches_growth_apply 0 _))] using this
  have hClosure21 : Φ ∈ constantWeightGrowthClosure G 1 {0, 1} (upperThreshold η' l') :=
    mem_closure_of_tendsto lim (Eventually.of_forall (eventually_matches_growth_apply 0))
  have inducedMap : O.inducedMap Φ = tagLimit := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hTendsto 0)
    simpa only [iso (mem_closure_of_eventually_matches_growth (eventually_matches_growth_apply 0 _)) (constantWeightGrowthClosure.mem_growth_matching_closure hClosure21)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← inducedMap, iso (mem_closure_of_eventually_matches_growth (eventually_matches_growth_apply m _)) (constantWeightGrowthClosure.mem_growth_matching_closure hClosure21)] using
      tendsto_iff_dist_tendsto_zero.1 (hTendsto m))
  have on : SupportedOn (pairDigitIndices p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_doubling_element (p := p) (j := j) I
    refine (fixed_set_closed_subcone {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((fixed_set_closed_subcone {γ}).1.closed_convex_nonempty (fixed_set_closed_subcone {γ}).2) fun i _ _ e => ?_
    exact e ▸ supportedOn_shiftedJointPartition hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, hClosure21, inducedMap, on, le_antisymm ?_ (asymptotic_dist_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hDistSqAddSqLe 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, cut2 W (doubleLowerThreshold η' l') u = stabilizerProj (evenBasisPair p j 0 1) (shiftedJointPartition j (doubleLowerThreshold η' l') u i) :=
      fun i => by rw [signedStep_eq (shear_to_base_expansion_is_input_var i) hu.fix, pair_expansion_neg_shear_to_base, shiftedJointPartition]
    have cone := stabilizer_fixed_closed_subcone (X := W.M.F) (evenBasisPair p j 0 1)
    have h₁ : norm2 (cut2 W (doubleLowerThreshold η' l') u) ^ 2 ≤ pairing2 Φ (cut2 W (doubleLowerThreshold η' l') u) :=
      le_gram_of_tendsto lim fun N => le_gram_frobeniusLift (fun i => by
        rw [pr (0 + i)]; exact (subcone_projection_estimates cone.1 cone.2 _).2.1.ge) N
    have h₂ := (subcone_projection_estimates cone.1 cone.2 (shiftedJointPartition j (doubleLowerThreshold η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := CauchyBounds.model_integral_pos h hG h' hb hS hA hu 0
    rw [← stabilizerProj, ← pr 0] at h₂
    rw [show CauchyBounds.taggedPair O η' l' (basisVector 0) (basisVector 1) = O.inducedMap Φ from inducedMap.symm, norm_from_zero_map,
      (to_filtration_dist_add_gram h hG O.T (mem_closure_of_eventually_matches_growth (hLimitFamily 0)) (constantWeightGrowthClosure.mem_growth_matching_closure hClosure21)).2.2] at h₃
    have h₄ := dist_sq_eq_norm_sq_sub_inner Φ (cut2 W (doubleLowerThreshold η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _)))).symm
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
