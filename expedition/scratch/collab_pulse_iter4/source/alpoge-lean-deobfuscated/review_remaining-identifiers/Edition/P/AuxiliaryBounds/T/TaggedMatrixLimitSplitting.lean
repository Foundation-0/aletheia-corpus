/- Reading edition
Shows a point with a tagged matrix limit splits as a scaled upper component plus a
stabilizer projection, satisfies an exchange identity, and lifts its projected part under
suitable window hypotheses.
-/

module

public import P.AuxiliaryBounds.T.TaggedMatrixLimitSymmetries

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

variable [W.IsDense] {O : GrowthLiftData D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G)
  {u Φ : W.M.F}
include h hG
theorem HasTaggedMatrixLimit.box_input_coord_eq_swap_box (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (evenBasisForm p j 2) =
    rho2 _ evenEmbedding (swapCoords3 p j 1 2) • Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (evenBasisForm p j 1) := by
  have K := (growth_matching_closure_flat_and_closed h hG (1 : LinearGroup p j)).1
  have mem := up_evenLinearForm_mem_growthClosure h hG O 1
  have hScaledMemCone := fun a => K.smul (upperThreshold η' l') _ (mem a)
  have hPreservesConeGeometry := fun {x y : W.M.F} (hx : x ∈ eventualGramLiftClosure G 1) (hy : y ∈ eventualGramLiftClosure G 1) => to_filtration_dist_add_gram h hG O.T hx hy
  have e₀ : basisImage (swapCoords3 p j 1 2) 0 = basisVector 0 := swap_coords_basis_vector 1 2 0
  have e₁ : basisImage (swapCoords3 p j 1 2) 1 = basisVector 2 := swap_coords_basis_vector 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (swapCoords3 p j 1 2)
  have hm' := constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (g' := 1) e₀ e₁) hm)
  have hPhiSpec := constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21
  have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
  have hPairSmul := fun a b =>
    O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero a) (reduceCoeffs_basis_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := nondegenerate_pair_iff.1
    (nondegenerate_pair_input_var_coord_two.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) : Uniform2 (pair2 (evenBasisForm p j 0) (evenBasisPair p j 1 2)))
  have f := fun a => (equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion (generalPosition_evenBasisForm a).exists_uniform_multiplier_of_lifts
  have hFixedPairSpec := fun {y y'} (hy : Invariant2 (evenBasisPair p j 1 2) y) (hy' : Invariant2 (evenBasisPair p j 1 2) y') =>
    (dist_box_and_assoc_of_indep ind ((equivariantPolarFamily_up h hG).outputNode _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (fst_factors_through_pair _ (evenBasisForm p j 2))
  have f₂ := (f 2).mono (snd_factors_through_pair (evenBasisForm p j 1) _)
  have hBasisTripleEq : ∀ a b c, (O.G' (basisVector a) ⊞₂ O.G' (basisVector b)) ⊞₂ O.G' (basisVector c) =
      O.inducedMap ((G.up (j + 1) (evenBasisForm p j a) ⊞₂ G.up (j + 1) (evenBasisForm p j b)) ⊞₂ G.up (j + 1) (evenBasisForm p j c)) :=
    fun a b c => ((hPreservesConeGeometry (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (hPreservesConeGeometry (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((hPreservesConeGeometry (K.box _ hPhiSpec _ (hScaledMemCone 2)) (K.box _ hm' _ (hScaledMemCone 1))).1.symm.trans ?_)
  rw [(hPreservesConeGeometry hPhiSpec (hScaledMemCone 2)).2.1, (hPreservesConeGeometry hm' (hScaledMemCone 1)).2.1, O.T.transfer_smul2, O.T.transfer_smul2, dist_eq_zero]
  change O.inducedMap _ ⊞₂ _ • O.G' (basisVector 2) = O.inducedMap _ ⊞₂ _ • O.G' (basisVector 1)
  rw [hΦ.inducedMap, hgr, e₀, e₁, taggedPair, taggedPair, box_right_comm_of_cancelled (is_admissible_weight_energy η' l') (hPairSmul 0 1) (hConeSmul 2) (reduceCoeffs_basis_ne_zero 0),
    box_right_comm_of_cancelled (is_admissible_weight_energy η' l') (hPairSmul 0 2) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0), ← smul_box, ← smul_box, hBasisTripleEq, hBasisTripleEq,
    ← hFixedPairSpec f₁ f₂, ← hFixedPairSpec f₂ f₁, box_comm (G.up _ (evenBasisForm p j 1))]
theorem HasTaggedMatrixLimit.split (hΦ : HasTaggedMatrixLimit O η' l' u Φ) :
    Φ = upperThreshold η' l' • G.up (j + 1) (evenBasisForm p j 1) ⊞₂ stabilizerProj (evenBasisForm p j 0) Φ := by
  have hSymm9 := equivariantPolarFamily_smul (equivariantPolarFamily_up h hG) (upperThreshold η' l')
  have hfix := hΦ.perm_apply_eq_of_fixes_torsion h hG
  have σ₀ : rename2 (rho2 _ evenEmbedding (swapCoords3 p j 1 2)) (evenBasisForm p j 0) = evenBasisForm p j 0 :=
    (rename_even_linear_form _ _).trans (congrArg evenForm (swap_coords_basis_vector 1 2 0))
  have σ₁ : rename2 (rho2 _ evenEmbedding (swapCoords3 p j 1 2)) (evenBasisForm p j 1) = evenBasisForm p j 2 :=
    (rename_even_linear_form _ _).trans (congrArg evenForm (swap_coords_basis_vector 1 2 1))
  have hScaledPhiFixed : Invariant2 (evenBasisPair p j 0 2) (rho2 _ evenEmbedding (swapCoords3 p j 1 2) • Φ) := by
    rw [evenBasisPair, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : Invariant2 (evenBasisForm p j 0) (stabilizerProj (evenBasisForm p j 0) Φ) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  have keep := smul_stabilizer_proj (rho2 _ evenEmbedding (swapCoords3 p j 1 2)) (evenBasisForm p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (stabilizerProj (evenBasisPair p j 0 1)) (hΦ.box_input_coord_eq_swap_box h hG)
  rwa [box_comm, box_comm (_ • Φ),
    proj_box_eq_of_indep (nondegenerate_pair_iff.1 nondegenerate_pair_input_var_coord_two).2.2.symm (fun _ _ e => e)
      (hSymm9.outputNode _ (generalPosition_evenBasisForm 2).exists_uniform_multiplier_of_lifts) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_evenBasisForm 2).exists_uniform_multiplier_of_lifts) hfix, stabilizerProj,
    proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hfix,
    stabilizer_proj_eq_of_mutual_dep (Z := evenBasisPair p j 0 1) (Z' := evenBasisPair p j 1 0) (determined_comp _ Prod.swap)
      (determined_comp _ Prod.swap),
    pair_proj_box_of_indep (nondegenerate_pair_iff.1 (nondegenerate_pair_swap_assoc2 nondegenerate_pair_input_var_coord_two)).2.2 (fst_factors_through_pair _ _)
      (hSymm9.outputNode _ (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts) hScaledPhiFixed, ← keep] at e
theorem HasTaggedMatrixLimit.lift (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (h' : PrimeCoordinates.WindowBounds p η' l') {a a' : ℝ → ℝ≥0}
    (hu : SaturatedFiltration O (zeroTwoThreeWeight p l') a a' u) :
    O.Lift (upperThreshold η' l') (energy η' l') (orbitExtension (evenBasisForm p j 0) (stabilizerProj (evenBasisForm p j 0) Φ)) := by
  have hψ := is_admissible_weight_energy (p := p) η' l'
  have hSymm9 := equivariantPolarFamily_smul (equivariantPolarFamily_up h hG) (upperThreshold η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 (generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have f₀ : Invariant2 (evenBasisForm p j 0) (stabilizerProj (evenBasisForm p j 0) Φ) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  obtain ⟨eqv, hBase⟩ := orbit_extension_eqv_and_base u₀ f₀
  set q₀ := stabilizerProj (evenBasisForm p j 0) Φ
  set q := orbitExtension (evenBasisForm p j 0) q₀
  have n₀ : InFixedPolar q₀ := (fixed_polar_iff_fixed_proj_eq_zero _).2 (by
    rw [← (invariantPart_and_polar_box_of_indep ind.symm (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) f₀).1, ← split]
    exact (fixed_polar_iff_fixed_proj_eq_zero _).1 hΦ.outputNode)
  have hOrbitSpec : EquivariantPolarFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, hBase]
    exact n₀.g g⟩
  have hInputEstimate := O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
  have hGramG : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = upperThreshold η' l' * (j * logWindowWidth η) := fun L hL => by
    obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, ← (equivariantPolarFamily_up h hG).eqv g _ u₀, inner_smul_smul2, hBase,
      ← gram_box_indep ind.symm (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) f₀ ((equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀), ← split]
    refine (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) (up_evenLinearForm_mem_growthClosure h hG O 1 0)).2.2.symm.trans ?_
    have of_equiv2 := O.Z.of_equiv2 hψ (isAdmissibleForm_lapply 0) (d := reduceCoeffs (basisVector 0 : PrimePowerCoordSpace p j)) (by simp [reduce_coeffs_basis])
    have hPairSmul := O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _
      (cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1))
    change pairing2 (O.inducedMap Φ) (O.G' (basisVector 0)) = _
    rw [hΦ.inducedMap, taggedPair, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (orthogonal_F_H_lapply_of_cancelled hψ hPairSmul (by simp [reduce_coeffs_basis]))
        (orthogonal_F_H_lapply_of_cancelled hψ hInputEstimate (by simp [reduce_coeffs_basis])), (hInputEstimate.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), inner_smul_right2,
      box_comm, gram_box_self_right, norm_from_zero_map, normFromZero_up_sq h hG u₀,
      show pairing2 (O.G' (basisVector 0)) (O.G' (basisVector 1)) = _ from
        (to_filtration_dist_add_gram h hG O.T (up_evenLinearForm_mem_growthClosure h hG O 1 0) (up_evenLinearForm_mem_growthClosure h hG O 1 1)).2.2]
    simp [show pairing2 (G.up (j + 1) (evenForm (basisImage 1 0))) (G.up (j + 1) (evenForm (basisImage 1 1))) = 0 from
      gram_up_eq_zero_of_nondegenerate h hG (generalPosition_pair_evenBasisForm zero_ne_one).exists_uniform_multiplier_of_lifts]
  have le : Le q fun E => upperThreshold η' l' • partitionValue W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, hInputNondegenerate, i₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_input_var_coord_two (p := p) (j := j))
    have plus := Invariant2.fixed_by_finite_coord_stabilizer (Z := pair2 (evenBasisPair p j 0 1) (evenBasisForm p j 2))
        ((stabilizer_fixed_closed_subcone _).1.box _
          (((stabilizer_fixed_closed_subcone _).1.smul (zeroTwoThreeWeight p l') _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)) _
          (hu.fix.mono (fst_factors_through_pair _ _))) nondegenerate_pair_input_var_coord_two.1
    have e := smul_weight_cut τ plus (doubleLowerThreshold η' l')
    rw [fixed, weight_cut_scaled_partition_box hInputNondegenerate i₂.symm hu.fix (residue_eq_upper_add_lower h' ▸ le_add_self), residue_eq_upper_add_lower h',
      add_tsub_cancel_right, hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), split, ← hBase, smul_box2, smul_box2, smul_comm,
      smul_comm τ, smul_partitionElement τ hInputNondegenerate.1, eqv τ _ u₀, (equivariantPolarFamily_up h hG).eqv τ _ u₁, t₀, t₁, t₂, box_comm,
      box_comm (_ • partitionValue W _)] at e
    have u₃ : Uniform2 (pair2 (pair2 (evenBasisForm p j 1) fun ω => evenBasisForm p j 0 ω + evenBasisForm p j 2 ω) (evenBasisForm p j 2)) :=
      nondegenerate_comp_bijective nondegenerate_pair_input_var_coord_two (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hPairComponent := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 u₃).1).2.1
    have sh := box_sum_add_eq_of_partition_bound hSymm9.eqv ((hG.up_properties_of_le h j.le_succ).2.2.1.smul (upperThreshold η' l')) u₃
      (hOrbitSpec.outputNode _ hPairComponent) (eqv.perm_apply_eq_of_fixes_torsion hPairComponent)
    obtain ⟨-, hSwappedComponent, i₁⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_swap_assoc2 (nondegenerate_pair_input_var_coord_two (p := p) (j := j)))
    have hScaledFixed : Invariant2 (evenBasisPair p j 0 2) (upperThreshold η' l' • partitionValue W (evenBasisForm p j 2)) :=
      ((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)
    have hPermInputCoord := (eqv.perm_apply_eq_of_fixes_torsion u₀).mono (fst_factors_through_pair _ (evenBasisForm p j 2))
    have hPermInputSum := (eqv.perm_apply_eq_of_fixes_torsion hPairComponent).mono (determined_comp (evenBasisPair p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      dist_box_and_assoc_of_indep i₁ (y := y) (y' := y') (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) hy hy'
    have base : (q fun ω => evenBasisForm p j 0 ω + evenBasisForm p j 2 ω) ⊞₂ upperThreshold η' l' • partitionValue W (evenBasisForm p j 2) =
        q (evenBasisForm p j 0) ⊞₂ upperThreshold η' l' • partitionValue W (evenBasisForm p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((stabilizer_fixed_closed_subcone _).1.box _ hPermInputSum _ hScaledFixed) ((stabilizer_fixed_closed_subcone _).1.box _ hPermInputCoord _ hScaledFixed)).1,
        (cancel hPermInputSum hScaledFixed).2, (cancel hPermInputCoord hScaledFixed).2, ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq hSwappedComponent hE
    obtain rfl : rename2 g (evenBasisForm p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : rename2 g (evenBasisForm p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box2] at this
    rwa [eqv g _ hPairComponent, eqv g _ u₀, smul_comm, smul_partitionElement g hInputNondegenerate.1] at this
  refine ⟨hψ, hOrbitSpec, le, hGramG, ?_, fun L hL => ?_⟩
  · have hQZeroMem : q₀ ∈ eventualGramLiftClosure G 1 := hBase ▸ mem_closure_of_eventually_matches_growth (eventually_matches_growth_single h hG 1 0 eqv le hGramG)
    have mG := (growth_matching_closure_flat_and_closed h hG (1 : LinearGroup p j)).1.smul (upperThreshold η' l') _ (up_evenLinearForm_mem_growthClosure h hG O 1 1)
    have e : O.inducedMap Φ = upperThreshold η' l' • O.G' (basisVector 1) ⊞₂ O.inducedMap q₀ := by
      rw [← O.T.transfer_smul2, split]
      exact (to_filtration_dist_add_gram h hG O.T mG hQZeroMem).2.1
    obtain ⟨of_equiv2, hEquivAux⟩ := O.growth_coordinate_opposite_and_cancellation h hG 1 1
    have off : ∀ {y : W.M.F}, Invariant2 (evenBasisForm p j 0) y → (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 1).IsAdapted W y := fun hy => by
      rw [coordinateExpansion, map_one]
      exact copySupport_adapted_iff.2 (((generalPosition_evenBasisForm 0).supported_on_of_depends_on hy).agreeOff (by simp [evenDigitIndex_inj]))
    have par := fun {y} hy => (orthogonal_of_opposite_cancels_on_steps (x := y) of_equiv2 hy).smul_left2 (upperThreshold η' l')
    have k₀ := (flat_cancels_on_steps of_equiv2).smul (upperThreshold η' l') _ (hEquivAux _ (off ((equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀))).1
    have k₁ := (O.cancels_on_steps_f_and_gram_opposite_zero h hG hψ 1 1 (reduceCoeffs_basis_ne_zero (j := j) 0)).1
    have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
    rw [hΦ.inducedMap, taggedPair, smul_box, ← box_right_comm_of_cancelled hψ (hConeSmul 0) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0),
      box_comm _ (O.inducedMap q₀)] at e
    rw [hBase, ← reduce_coeffs_basis (j := j), ← dist_eq_zero, ← MetricCone.Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero of_equiv2 (upperThreshold η' l'))
      (par (hEquivAux _ (off f₀)).1) (par ((flat_cancels_on_steps of_equiv2).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    have p₁ := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1)
      (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') hψ)
    have p₂ := is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqv_prefix_partition_sum _ g _ u₀, degree4, ← p₁.eqv g _ u₀, hBase]
    refine DigitPartitions.controlledApprox_smul g
      (le_antisymm (le_trans (asymptoticDist_le_of_dist_le fun t => ?_) hΦ.controlled_approx_of_same_point.le) (asymptotic_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.hSevenLeP4]
    have x₀ := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefixPartitionSum_inFixedPolar_fixed (W := W) u₀).2
    have x₁ := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefixPartitionSum_inFixedPolar_fixed (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, InFixedPolar x → Invariant2 (evenBasisForm p j 1) x → InFixedPolar (x ⊞₂ t • prefixPartitionSum W (j + 1) (evenBasisForm p j 1)) →
        Invariant2 (evenBasisForm p j 0) y →
          stabilizerProj (evenBasisForm p j 0) ((x ⊞₂ y) ⊞₂ t • basePairPrefixSum W j) = y ⊞₂ t • prefixPartitionSum W (j + 1) (evenBasisForm p j 0) :=
      fun hxPolar fx hNormSq hFixedMem => by
        have hBox := (stabilizer_fixed_closed_subcone _).1.box _ hFixedMem _ x₀
        rw [basePairPrefixSum, box_comm (prefixPartitionSum W _ _), smul_box,
          (indep_product_formulas ind.symm hxPolar ((prefixPartitionSum_inFixedPolar_fixed u₁).1.smul t) hNormSq fx x₁ hFixedMem x₀).2.2,
          proj_box_eq_of_indep ind.symm (fun _ _ e => e) hNormSq ((stabilizer_fixed_closed_subcone _).1.box _ fx _ x₁) hBox, stabilizerProj,
          proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hBox]
    have hSamePointApprox := ((O.lift_up h hG).smul h hG (upperThreshold η' l')).controlled_approx_of_same_point _ u₁
    rw [← pr (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁)
        ((hSamePointApprox.slotCompression u₁ hp (is_admissible_weight_degree_weight ((isAdmissibleWeight.const 0).smul _))).1 t) f₀,
      ← pr ((equivariant_polar_weighted_digit_sum p₂).outputNode _ u₁) ((equivariant_polar_weighted_digit_sum (D := D) p₂).eqv.perm_apply_eq_of_fixes_torsion u₁)
        (((controlled_refl _ _).slotCompression u₁ hp p₂).1 t) (p₁.eqv.perm_apply_eq_of_fixes_torsion u₀), ← split,
      box_comm (digitWeightedSum D _ _ (evenBasisForm p j 1))]
    exact ((lipschitz_proj ((stabilizer_fixed_closed_subcone (evenBasisForm p j 0)).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.CauchyBounds
