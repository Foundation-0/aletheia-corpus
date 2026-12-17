/- Reading edition
Uses barycenter averaging, closedness of Gram lower bounds and graph-subgroup norm
preservation to compute squared norms of limit pairs and target degrees, then obtains a
tagged matrix limit from a saturated filtration.
-/

module

public import P.PrimeCoordinates.B.BaseChangeForPencilMatricesPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem gram_lower_bound_average (h : ∀ i, c ≤ pairing2 (u i) z) (N : ℕ) : c ≤ pairing2 (prefixBarycenter u N) z := by
  refine le_trans ?_ ((uniform_barycenter_properties u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [CompleteCATZeroSpace X] in
theorem gram_lower_bound_limit (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ pairing2 (u i) z) : c ≤ pairing2 x z := by
  have hc : Continuous fun y : X => pairing2 y z := by unfold pairing2 norm2; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def limitPair (O : GrowthActionCompatibility D η l G) (a b : LevelVector p j) : O.T.N.F :=
  upperThreshold η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (energy η l) (reduceCoeffs a)
def targetDegree (D : WeightedSupportSystem W) (η l : ℝ) (j : ℕ) : W.M.F :=
  degree4 D η l j (upperThreshold η l) (energy η l) (inputCoord p j 0) ⊞₂ degree4 D η l j (upperThreshold η l) 0 (inputCoord p j 1)

theorem gram_le_gram_graph_map (O : GrowthActionCompatibility D η l G) (u u' : W.M.F) : pairing2 u u' ≤ pairing2 (O.inducedMap u) (O.inducedMap u') :=
  O.T.inducedMap.inner_add_inner_nonpos u u'
theorem norm_graph_map (O : GrowthActionCompatibility D η l G) (u : W.M.F) : norm2 (O.inducedMap u) = norm2 u :=
  O.T.inducedMap.normOf_transfer u
variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParameterBounds p η l) (hG : Good D η l j G)
include h hG
theorem symmetric_up : EquivariantPolarFamily (G.up (j + 1)) :=
  (hG.up_properties h j.le_succ).1
theorem generator_pair_eq_graph_basis {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisVector a) ⊞₂ O.G' (basisVector b) = O.inducedMap (G.up (j + 1) (inputCoord p j a) ⊞₂ G.up (j + 1) (inputCoord p j b)) := by
  have e := generator_pair_eq_graph O h hG 1 hab
  rw [ExpansionWitness, finsetBoxSum_pair hab] at e
  exact e
theorem cancelled_generator_pair {a b : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hb : reduceCoeffs b ≠ 0) : O.Z.isCancelledAll
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.isFibreClosedCone_cancelled.cone.box _ (O.cancelled_growth_of_reduce_ne_zero h hG ha) _ (O.cancelled_growth_of_reduce_ne_zero h hG hb)
theorem norm_up_sq {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : norm2 (G.up (j + 1) L) ^ 2 = j * dyadicScale η :=
    by
  rw [LevelFunction.up]
  exact hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce j.le_succ))
theorem gram_up_eq_zero_of_nondegenerate {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    pairing2 (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, hRightNondeg, ind⟩ := nondegenerate_pair_iff.1 hL
  have n := symmetric_up h hG
  exact gram_eq_zero_of_indep ind (n.outputNode _ u₁) (n.eqv.perm_apply_eq_of_fixes_torsion u₁) (n.eqv.perm_apply_eq_of_fixes_torsion hRightNondeg)
theorem norm_generator_pair_sq : norm2 (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1)) ^ 2 = 2 * (j * dyadicScale η) := by
  have u := (generalPosition_pair (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  rw [generator_pair_eq_graph_basis O h hG zero_ne_one, norm_graph_map, normOf_box_sq, norm_up_sq h hG (nondegenerate_pair_iff.1 u).1,
      norm_up_sq h hG (nondegenerate_pair_iff.1 u).2.1,
    gram_up_eq_zero_of_nondegenerate h hG u]
  ring
theorem norm_limitPair_sq : norm2 (limitPair O (basisVector 0) (basisVector 1)) ^ 2 =
    upperThreshold η l ^ 2 * (2 * (j * dyadicScale η)) + ∫ μ, (energy η l μ * energy η l μ : ℝ) ∂logMeasure p := by
  have hψ := energy_admissible (p := p) η l
  have k := ((O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0) (reduceCoeffs_basis_ne_zero (p := p) (j :=
        j) 1))).weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
  rw [limitPair, normOf_box_sq, k, normOf_smul, mul_pow, norm_generator_pair_sq O h hG, ← inner_self,
      O.Z.gram_F_F_same hψ hψ (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0), O.extendedGroupLaw h hG]
  ring
omit hG in
theorem norm_targetDegree_sq : norm2 (targetDegree D η l j) ^ 2 =
    upperThreshold η l ^ 2 * (2 * (j * dyadicScale η)) + ∫ μ, (energy η l μ * energy η l μ : ℝ) ∂logMeasure p := by
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 (generalPosition_pair (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have hψ := energy_admissible (p := p) η l
  have h0 : isAdmissibleWeight p (0 : ℝ → ℝ≥0) := isAdmissibleWeight.const 0
  have hPolarFamily : EquivariantPolarFamily (degree4 D η l j (upperThreshold η l) (energy η l)) := weighted_digit_sum_symmetric fun i => transition_weights_admissible hψ i
  have hDegreeAtZero : EquivariantPolarFamily (degree4 D η l j (upperThreshold η l) 0) := weighted_digit_sum_symmetric fun i => transition_weights_admissible h0 i
  rw [targetDegree, normOf_box_sq, ← inner_self, ← inner_self, gram_transition_digit_sums h hψ hψ u₀, gram_transition_digit_sums h h0 h0 u₁,
    gram_eq_zero_of_indep ind (hPolarFamily.outputNode _ u₀) (hPolarFamily.eqv.perm_apply_eq_of_fixes_torsion u₀) (hDegreeAtZero.eqv.perm_apply_eq_of_fixes_torsion u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem matches_growth_single_neg (g : LinearGroup p j) (a : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single a (-1)) ((coordinateExpansion evenEmbedding g a).neg2 W) := by
  have e := eventualEquality_weightedSum h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [weighted_boxSum_single_neg_one, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem subFamily_shear_eq_one (i : ℕ) : SubFamily (shearToBase p j i) {0, 1} = SubFamily 1 {0, 1} := by
  have e := (survives_shearToBase (p := p) (j := j) i).2.2
  exact subFamily_pair_eq_of_survives (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem matches_growth_shear (i : ℕ) : EventuallyMatchesGrowth G (shearToBase p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (coordinatePairCorrection W j (2 * i + 2) (2 * i + 3)) := by
  rw [← pairExpansion_shear_neg, pairExpansion_neg_eq_box _ zero_ne_one]
  exact (matches_growth_single_neg h hG _ 0).box h hG (matches_growth_single_neg h hG _ 1)
variable {O} {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem matches_growth_rescaled (hu : EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (zeroTwoThreeMass p l)) u) (i : ℕ) :
    EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η l)) (shiftedPairModel j (doubleLowerThreshold η l) u i) := by
  have hb := (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu).box h hG ((matches_growth_shear h hG i).smul h hG (doubleLowerThreshold η l))
  unfold shiftedPairModel
  refine matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i) ?_
  convert hb using 1
  rw [indicatorWeight_pair zero_ne_one, indicatorWeight_pair zero_ne_one, residue_eq_upper_add_lower h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem model_integral_pos (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S) (hA : joinShiftedUnit η l ⊆ S)
    (hu : SaturatedFiltration O (zeroTwoThreeMass p l) (S.indicator leftWeight2) (S.indicator rightWeight3) u) (i : ℕ) :
    norm2 (limitPair O (basisVector 0) (basisVector 1)) ^ 2 ≤ pairing2 (O.inducedMap (shiftedPairModel j (doubleLowerThreshold η l) u i)) (limitPair O (basisVector 0) (basisVector 1)) := by
  set g := shearToBase p j i
  set n : ℕ → W.M.F := fun k => (coordinateExpansion evenEmbedding g k).neg2 W
  set θ := doubleLowerThreshold η l
  have hψ := energy_admissible (p := p) η l
  have ha := hb.hp.indicator3 hS
  have ha' := hb.hm.indicator3 hS
  have e0 := reduceCoeffs_basis_ne_zero (p := p) (j := j) 0
  have e1 := reduceCoeffs_basis_ne_zero (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, pairing2 x z + pairing2 y z ≤ pairing2 (x ⊞₂ y) z := fun x y z => by
    simpa only [inner_comm _ z] using inner_box_left_of_compatible z x y
  have hNMem : ∀ k, n k ∈ growthMatchingClosure G g := fun k => mem_growth_closure_of_matches (matches_growth_single_neg h hG g k)
  have hGraphExpansion : O.inducedMap (shiftedPairModel j θ u i) = O.inducedMap u ⊞₂ θ • (O.inducedMap (n 0) ⊞₂ O.inducedMap (n 1)) := by
    have a : O.inducedMap (shiftedPairModel j θ u i) = O.inducedMap u ⊞₂ O.inducedMap (θ • coordinatePairCorrection W j (2 * i + 2) (2 * i + 3)) :=
      (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (matches_growth_of_subFamily_eq h hG (subFamily_shear_eq_one i).symm hu.single_coordinate_condition))
        (mem_growth_closure_of_matches ((matches_growth_shear h hG i).smul h hG θ))).2.1
    have b : O.inducedMap (coordinatePairCorrection W j (2 * i + 2) (2 * i + 3)) = O.inducedMap (n 0) ⊞₂ O.inducedMap (n 1) := by
      rw [← pairExpansion_shear_neg, pairExpansion_neg_eq_box _ zero_ne_one]; exact (map_preserves_cone_geometry h hG O.T (hNMem 0) (hNMem 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.inducedMap.transfer_smul _ _)
  have hGraphGramValues : ∀ k m, m < 2 → pairing2 (O.inducedMap (n k)) (O.G' (basisVector m)) = if k = m then -(j * dyadicScale η) else 0 := by
    intro k m hm
    have hGAtM := reduce_basis_image_ne_zero g m
    have on : ∀ {x : W.M.F},
        Invariant2 (evenLinearForm (survives g m)) x → (coordinateExpansion evenEmbedding g m).On2 x := fun hx => hx.on (expansion_is_generator g m).ge
    have hSymmetricImage := on ((symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction hGAtM))
    rw [← (survives_shearToBase i).2.2 m (by omega) (by omega), inner_comm]
    refine ((map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (GrowthActionCompatibility.up_matchesGrowth_single h hG g m)) (hNMem k)).2.2).trans ?_
    split_ifs with hkm2
    · subst hkm2
      have e := NatPrimes.gram_up_remainder_box_neg h hG g k
      rw [(NatPrimes.orthogonal_of_on (on ((hG.tail_complement_symmetric h).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction hGAtM)))).inner_box_left_of_compatible (NatPrimes.neg_box_top _)
        (NatPrimes.orthogonal_of_on hSymmetricImage), inner_comm _ (tailComplementSum _ _ _ _ _), (hG.prepend_up_gram_and_nonpositive h (nondegenerate_of_nonzero_reduction hGAtM)).2.1] at e
      linarith
    refine gram_eq_zero_of_on_adapted ((symmetric_up h hG).outputNode _ (nondegenerate_of_nonzero_reduction hGAtM)) hSymmetricImage ?_
    simp only [SignedDigitExpansion.IsAdapted, n, coordinateExpansion, SignedDigitExpansion.neg2, inv_smul_smul]
    refine (supported_of_adapted_path (PartitionPath.supported_negative_step le_top) : SupportedOn _ (indexElement W _)).agreeOff
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact hkm2 (evenEmbedding.injective (congrArg Prod.snd e : evenEmbedding m = evenEmbedding k)).symm
  have ms : ∀ k, pairing2 (O.inducedMap (n k)) (O.Z.F (energy η l) (reduceCoeffs (basisVector 0 : LevelVector p j))) =
      -(if k = 0 then ∫ μ, (energy η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (survives_shearToBase i).2.2 0 (by omega) (by omega)]; exact (O.mass2 h hG hψ _ k 0).2
  have hPairAux := cancelled_generator_pair O h hG e0 e1
  have hAdmissibleCoord : ∀ {γ}, isAdmissibleWeight p γ → ∀ {d : CoordSpace p},
      d ≠ 0 → pairing2 (O.Z.F γ d) (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1)) = 0 :=
    fun hγ _ hd => (inner_comm _ _).trans ((hPairAux.weight3 hγ).1 _ hd)
  have hGraph := hu.inducedMap
  rw [← reduce_coeffs_basis, ← reduce_coeffs_basis] at hGraph
  have ind := linear_independent_basis_pair (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← reduce_coeffs_basis (p := p) (j := j) 0, ← reduce_coeffs_basis (p := p) (j := j) 1] at ind
  have bV : zeroTwoThreeMass p l * upperThreshold η l * (2 * (j * dyadicScale η)) ≤
      pairing2 (O.inducedMap u) (upperThreshold η l • (O.G' (basisVector 0) ⊞₂ O.G' (basisVector 1))) := by
    rw [hGraph]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [inner_smul_smul, inner_self, norm_generator_pair_sq O h hG, inner_smul_right2, inner_smul_right2, hAdmissibleCoord ha e0, hAdmissibleCoord ha' e1]
    simp
  have hIndicatorIntegralLe : ∫ μ, (S.indicator leftWeight2 μ * energy η l μ : ℝ) ∂O.Z.m ≤
      pairing2 (O.inducedMap u) (O.Z.F (energy η l) (reduceCoeffs (basisVector 0 : LevelVector p j))) := by
    rw [hGraph]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [inner_smul_left2, inner_comm _ (O.Z.F (energy η l) _), hAdmissibleCoord hψ e0, O.Z.gram_F_F_same ha hψ e0,
        O.Z.gram_F_F_indep ha' hψ ind]
    simp
  have bN : ∀ k, upperThreshold η l * ((if k = 0 then -(j * dyadicScale η) else 0) + if k = 1 then -(j * dyadicScale η) else 0) -
      (if k = 0 then ∫ μ,
          (energy η l μ : ℝ) ∂O.Z.m else 0) ≤ pairing2 (O.inducedMap (n k)) (limitPair O (basisVector 0) (basisVector 1)) := fun k => by
    refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
    rw [inner_smul_right2, ms k, ← hGraphGramValues k 0 (by norm_num), ← hGraphGramValues k 1 (by norm_num)]
    have := inner_box_left_of_compatible (O.inducedMap (n k)) (O.G' (basisVector 0)) (O.G' (basisVector 1))
    have := (upperThreshold η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.measure_compl_support_eq_zero
  have hint : ∫ μ, (S.indicator leftWeight2 μ * energy η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (energy η l μ * energy η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (energy η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).integrable2 hm)
      ((hψ.integrable2 hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.indicator_energy_mul h hA hμ
  have hGraphAux := norm_limitPair_sq O h hG
  rw [← O.extendedGroupLaw h hG] at hGraphAux
  have hBoundZero := bN 0
  have hBoundOne := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at hBoundZero hBoundOne
  have hScaledSumLe := mul_le_mul_of_nonneg_left (le_trans (add_le_add hBoundZero hBoundOne) (sup _ _ _)) θ.coe_nonneg
  rw [hGraphExpansion]
  refine le_trans ?_ (sup _ _ _)
  rw [inner_smul_left2]
  have bu : _ ≤ pairing2 (O.inducedMap u) (limitPair O (basisVector 0) (basisVector 1)) := le_trans (add_le_add bV hIndicatorIntegralLe) (inner_box_left_of_compatible _ _ _)
  rw [show ((zeroTwoThreeMass p l : ℝ≥0) : ℝ) = upperThreshold η l + θ by rw [residue_eq_upper_add_lower h, NNReal.coe_add], hint] at bu
  rw [hGraphAux]
  ring_nf at bu hScaledSumLe ⊢
  linarith
structure HasTaggedMatrixLimit (O : GrowthActionCompatibility D η l G) (u Φ : W.M.F) : Prop where
  hRouteSlots : Φ ∈ closedLevelSet G 1 {0, 1} (upperThreshold η l)
  inducedMap : O.inducedMap Φ = limitPair O (basisVector 0) (basisVector 1)
  on : SupportedOn (pairIndexSet p j 0 1) Φ
  controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) Φ (targetDegree D η l j)
  cut : Invariant2 (digitCoordPair p j 0 1) Φ → cut2 W (doubleLowerThreshold η l) u = Φ

theorem exists_limit_of_cauchy (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S) (hA : joinShiftedUnit η l ⊆ S)
    (hu : SaturatedFiltration O (zeroTwoThreeMass p l) (S.indicator leftWeight2) (S.indicator rightWeight3) u) : ∃ Φ, HasTaggedMatrixLimit O u Φ := by
  have hψ := energy_admissible (p := p) η l
  have ha := hb.hp.indicator3 hS
  have ha' := hb.hm.indicator3 hS
  obtain ⟨u₀, u₁, -⟩ := nondegenerate_pair_iff.1 (generalPosition_pair (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  obtain ⟨C,
      hC⟩ := model_integral_le_pow D (by linarith [h.hScaledBound8]) (transition_weights_admissible ha) (transition_weights_admissible ha')
          (doubleLowerThreshold η l) hu.fix
    hu.controlled_approx_of_same_point (ξ := targetDegree D η l j) (by
      rw [targetDegree, degree4, degree4]
      congr 1
      · exact weighted_digit_sum_congr D (transition_weights_admissible hψ) (fun i =>
          (transition_weights_admissible ha i).sub2 measurable_const)
          (fun i hi μ hμ => (hb.scaled_adjoint_product_nonneg h hA hi hμ).1.symm) u₀
      · exact weighted_digit_sum_congr D (transition_weights_admissible (isAdmissibleWeight.const 0)) (fun i => (transition_weights_admissible ha' i).sub2
          measurable_const) (fun i hi μ hμ => (hb.scaled_adjoint_product_nonneg h hA hi hμ).2.symm) u₁)
  set ξ := limitPair O (basisVector 0) (basisVector 1)
  set v := shiftedPairModel j (doubleLowerThreshold η l) u with hWitness
  set b : ℕ → ℕ → W.M.F := fun m N => prefixBarycenter (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have hBCondition : ∀ m N, EventuallyMatchesGrowth G 1 (indicatorWeight3 {0, 1} (upperThreshold η l)) (b m N) :=
    fun m N => EventuallyMatchesGrowth.average2 h hG (fun i => matches_growth_rescaled h hG hu.single_coordinate_condition (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [MetricCone X] (x y : X),
      dist x y ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 - 2 * pairing2 x y :=
    fun x y => by unfold pairing2; ring
  have key : ∀ m N, dist (O.inducedMap (b m N)) ξ ≤ δ N ∧
      ∀ z, SupportedOn (pairIndexSet p j 0 1) z → asymptoticDist (basePairPrefixSum W j) z (targetDegree D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : norm2 ξ ^ 2 ≤ pairing2 (O.inducedMap (b m N)) ξ := by
      show _ ≤ pairing2 (O.T.inducedMap.toFiltration3 (prefixBarycenter (fun i => shiftedPairModel j (doubleLowerThreshold η l) u (m + i)) N)) _
      rw [map_finite_average h hG O.T (fun i => mem_growth_closure_of_matches (matches_growth_rescaled h hG hu.single_coordinate_condition (m + i)))]
      exact gram_lower_bound_average (fun i => model_integral_pos h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (O.inducedMap (b m N)) ξ)
    rw [norm_graph_map] at c
    have n := norm_targetDegree_sq (D := D) (j := j) h
    rw [← norm_limitPair_sq O h hG] at n
    have := normOf_nonneg ξ
    have := normOf_nonneg (b m N)
    have : norm2 ξ ≤ norm2 (b m N) := by nlinarith
    have := pow_le_pow_left₀ (normOf_nonneg ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, norm_graph_map]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.inducedMap (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.inducedMap (b m N)) (O.inducedMap (b m' N')) :=
    fun m m' N N' => (map_preserves_cone_geometry h hG O.T (mem_growth_closure_of_matches (hBCondition m N)) (mem_growth_closure_of_matches (hBCondition m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have hGraphPhiEqXi : O.inducedMap Φ = ξ :=
      tendsto_nhds_unique ((O.T.inducedMap.lipschitz_one_transfer.continuous.tendsto Φ).comp hΦ) (tg 0)
  have hPhiSupported : SupportedOn (pairIndexSet p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := exists_doubling_element (p := p) (j := j) I'
    have cone := fixed_set_closed_subcone (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (uniform_barycenter_properties (fun i => v (m + i)) N).2.2.2 _ (cone.1.closed_convex_nonempty cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact shifted_pair_model_supported hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (hBCondition 0)), hGraphPhiEqXi, hPhiSupported,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ hPhiSupported) (asymptotic_dist_nonneg _ _ _), fun hPhiAux => ?_⟩⟩
  have hInputVarAux := stabilizer_fixed_closed_subcone (X := W.M.F) (digitCoordPair p j 0 1)
  have hPairTopEq : ∀ i, (pairExpansion (shearToBase p j i) 0 1).top W = (pairExpansion (shearToBase p j 0) 0 1).top W := fun i => by
    simp only [SignedDigitExpansion.top]; rw [← pairExpansion_shear_is_input i, ← pairExpansion_shear_is_input 0]
  have par : ∀ {y} i, Invariant2 (digitCoordPair p j 0 1) y →
      MetricCone.Orthogonal2 ((pairExpansion (shearToBase p j i) 0 1).top W) ((pairExpansion (shearToBase p j i) 0 1).neg2 W) y :=
    fun i hy => orthogonal_top_neg (hy.on (le_of_eq (pairExpansion_shear_is_input i).symm))
  have hGramEqAtZero : ∀ y, Invariant2 (digitCoordPair p j 0 1) y → ∀ i, pairing2 (v i) y = pairing2 (v 0) y := by
    suffices ∀ y, Invariant2 (digitCoordPair p j 0 1) y → ∀ i,
        pairing2 (v i) y = pairing2 y u - doubleLowerThreshold η l * pairing2 y ((pairExpansion (shearToBase p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have hOrthogonal := par i hy
    unfold MetricCone.Orthogonal2 at hOrthogonal
    rw [inner_comm, ← hPairTopEq i, hWitness, shiftedPairModel, ← pairExpansion_shear_neg, ((par i hu.fix).symm.smul_left2 (doubleLowerThreshold η l)).inner_box_left_of_compatible
      (smul_box_eq_zero (neg_box_top2 _) _) ((par i hy).symm.smul_left2 _), inner_smul_right2]
    linear_combination (doubleLowerThreshold η l : ℝ) * hOrthogonal
  have nb : ∀ i, norm2 (v i) ≤ norm2 u + doubleLowerThreshold η l * norm2 ((pairExpansion (shearToBase p j 0) 0 1).top W) := fun i => by
    rw [hWitness, shiftedPairModel, ← pairExpansion_shear_neg, ← hPairTopEq i, (norm_inner_dist_of_box_eq_zero (neg_box_top2 _)).1, ← normOf_smul]
    simpa [norm2] using dist_box_eq_of_compatible u (doubleLowerThreshold η l • (pairExpansion (shearToBase p j i) 0 1).neg2 W) 0 0
  have pc := subcone_projection_estimates hInputVarAux.1 hInputVarAux.2 (v 0)
  set P := proj {y : W.M.F | Invariant2 (digitCoordPair p j 0 1) y} (v 0)
  have hGramContinuous : ∀ z : W.M.F, Continuous fun y => pairing2 y z := fun z => by unfold pairing2 norm2; fun_prop
  have hNormPSqLeGram : norm2 P ^ 2 ≤ pairing2 Φ P :=
    ge_of_tendsto ((hGramContinuous _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => hGramEqAtZero P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((uniform_barycenter_properties (fun i => v (0 + i)) N).1 _))
  have hNormBSqLe : ∀ N,
      norm2 (b 0 N) ^ 2 ≤ pairing2 (v 0) Φ + (norm2 u + doubleLowerThreshold η l * norm2 ((pairExpansion (shearToBase p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (uniform_barycenter_properties (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        norm2 (b 0 N) ^ 2 + norm2 (v (0 + i)) ^ 2 -
      2 * pairing2 (v (0 + i)) (b 0 N) by rw [e, inner_comm]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), pairing2 (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (pairing2 (v 0) Φ + (norm2 u + doubleLowerThreshold η l * norm2 ((pairExpansion (shearToBase p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := inner_sub_le_norm_mul_dist (v (0 + i)) (b 0 N) Φ
        rw [hGramEqAtZero Φ hPhiAux] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (norm2 : W.M.F → ℝ) := by unfold norm2; fun_prop
  have t := tendsto_const_nhds (x := pairing2 (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := norm2 u + doubleLowerThreshold η l * norm2 ((pairExpansion (shearToBase p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t hNormBSqLe
  have := pc.2.2.2.2 Φ hPhiAux
  have := e Φ P
  rw [signedStep_eq (pairExpansion_shear_is_input 0) hu.fix (doubleLowerThreshold η l), pairExpansion_shear_neg]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
