/- Reading edition
Derives a shift relation and a splitting of tagged matrix limits into a threshold term
plus its stabilizer projection, then shows the projected part lifts under saturation.
-/

module

public import P.CoordinateModels.T.TaggedMatrixLimitSymmetriesPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
open MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParameterBounds p η l) (hG : Good D η l j G)
  {u Φ : W.M.F}
include h hG
theorem HasTaggedMatrixLimit.swap_tagged_limit_box (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (inputCoord p j 2) =
    rho2 _ evenEmbedding (swapBasis p j 1 2) • Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (inputCoord p j 1) := by
  have K := (isSubcone_and_isClosed h hG (1 : LinearGroup p j)).1
  have mem := up_mem_growth_closure h hG O 1
  have hScaledMemCone := fun a => K.smul (upperThreshold η' l') _ (mem a)
  have hPreservesConeGeometry := fun {x y : W.M.F} (hx : x ∈ growthMatchingClosure G 1) (hy : y ∈ growthMatchingClosure G 1) => map_preserves_cone_geometry h hG O.T hx hy
  have e₀ : survives (swapBasis p j 1 2) 0 = basisVector 0 := swapNodes_basis 1 2 0
  have e₁ : survives (swapBasis p j 1 2) 1 = basisVector 2 := swapNodes_basis 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (swapBasis p j 1 2)
  have hm' := closedLevelSet.mem_growth_matching_closure (closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_survives (g' := 1) e₀ e₁) hm)
  have hPhiSpec := closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots
  have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
  have hPairSmul := fun a b =>
    O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero a) (reduceCoeffs_basis_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := nondegenerate_pair_iff.1
    (nondegenerate_input_and_two.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) : Uniform2 (pair2 (inputCoord p j 0) (digitCoordPair p j 1 2)))
  have f := fun a => (symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion (generalPosition_inputCoord a).exists_uniform_multiplier_of_lifts
  have hFixedPairSpec := fun {y y'} (hy : Invariant2 (digitCoordPair p j 1 2) y) (hy' : Invariant2 (digitCoordPair p j 1 2) y') =>
    (dist_box_and_assoc_of_indep ind ((symmetric_up h hG).outputNode _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (fst_factors_through_pair _ (inputCoord p j 2))
  have f₂ := (f 2).mono (snd_factors_through_pair (inputCoord p j 1) _)
  have hBasisTripleEq : ∀ a b c, (O.G' (basisVector a) ⊞₂ O.G' (basisVector b)) ⊞₂ O.G' (basisVector c) =
      O.inducedMap ((G.up (j + 1) (inputCoord p j a) ⊞₂ G.up (j + 1) (inputCoord p j b)) ⊞₂ G.up (j + 1) (inputCoord p j c)) :=
    fun a b c => ((hPreservesConeGeometry (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (hPreservesConeGeometry (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((hPreservesConeGeometry (K.box _ hPhiSpec _ (hScaledMemCone 2)) (K.box _ hm' _ (hScaledMemCone 1))).1.symm.trans ?_)
  rw [(hPreservesConeGeometry hPhiSpec (hScaledMemCone 2)).2.1, (hPreservesConeGeometry hm' (hScaledMemCone 1)).2.1, O.T.transfer_smul2, O.T.transfer_smul2, dist_eq_zero]
  change O.inducedMap _ ⊞₂ _ • O.G' (basisVector 2) = O.inducedMap _ ⊞₂ _ • O.G' (basisVector 1)
  rw [hΦ.inducedMap, hgr, e₀, e₁, limitPair, limitPair, box_comm_of_cancelled (energy_admissible η' l') (hPairSmul 0 1) (hConeSmul 2) (reduceCoeffs_basis_ne_zero 0),
    box_comm_of_cancelled (energy_admissible η' l') (hPairSmul 0 2) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0), ← smul_box, ← smul_box, hBasisTripleEq, hBasisTripleEq,
    ← hFixedPairSpec f₁ f₂, ← hFixedPairSpec f₂ f₁, box_comm (G.up _ (inputCoord p j 1))]
theorem HasTaggedMatrixLimit.split (hΦ : HasTaggedMatrixLimit O η' l' u Φ) :
    Φ = upperThreshold η' l' • G.up (j + 1) (inputCoord p j 1) ⊞₂ stabilizerProj (inputCoord p j 0) Φ := by
  have hSymm9 := symmetric_smul (symmetric_up h hG) (upperThreshold η' l')
  have hfix := hΦ.perm_apply_eq_of_fixes_torsion h hG
  have σ₀ : rename2 (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 0) = inputCoord p j 0 :=
    (rename_evenLinearForm _ _).trans (congrArg evenLinearForm (swapNodes_basis 1 2 0))
  have σ₁ : rename2 (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 1) = inputCoord p j 2 :=
    (rename_evenLinearForm _ _).trans (congrArg evenLinearForm (swapNodes_basis 1 2 1))
  have hScaledPhiFixed : Invariant2 (digitCoordPair p j 0 2) (rho2 _ evenEmbedding (swapBasis p j 1 2) • Φ) := by
    rw [digitCoordPair, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : Invariant2 (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  have keep := smul_stabilizer_proj (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (stabilizerProj (digitCoordPair p j 0 1)) (hΦ.swap_tagged_limit_box h hG)
  rwa [box_comm, box_comm (_ • Φ),
    proj_box_eq_of_indep (nondegenerate_pair_iff.1 nondegenerate_input_and_two).2.2.symm (fun _ _ e => e)
      (hSymm9.outputNode _ (generalPosition_inputCoord 2).exists_uniform_multiplier_of_lifts) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_inputCoord 2).exists_uniform_multiplier_of_lifts) hfix, stabilizerProj,
    proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hfix,
    stabilizer_proj_eq_of_mutual_dep (Z := digitCoordPair p j 0 1) (Z' := digitCoordPair p j 1 0) (determined_comp _ Prod.swap)
      (determined_comp _ Prod.swap),
    pair_proj_box_of_indep (nondegenerate_pair_iff.1 (nondegenerate_reassociate nondegenerate_input_and_two)).2.2 (fst_factors_through_pair _ _)
      (hSymm9.outputNode _ (generalPosition_inputCoord 1).exists_uniform_multiplier_of_lifts) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_inputCoord 1).exists_uniform_multiplier_of_lifts) hScaledPhiFixed, ← keep] at e
theorem HasTaggedMatrixLimit.lift (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (h' : PrimeCoordinates.WindowParameterBounds p η' l') {a a' : ℝ → ℝ≥0}
    (hu : SaturatedFiltration O (zeroTwoThreeMass p l') a a' u) :
    O.Lift (upperThreshold η' l') (energy η' l') (orbitExtension (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ)) := by
  have hψ := energy_admissible (p := p) η' l'
  have hSymm9 := symmetric_smul (symmetric_up h hG) (upperThreshold η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 (generalPosition_pair (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have f₀ : Invariant2 (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  obtain ⟨eqv, hBase⟩ := orbit_extension_eqv_and_base u₀ f₀
  set q₀ := stabilizerProj (inputCoord p j 0) Φ
  set q := orbitExtension (inputCoord p j 0) q₀
  have n₀ : InFixedPolar q₀ := (fixed_polar_iff_fixed_proj_eq_zero _).2 (by
    rw [← (invariantPart_and_polar_box_of_indep ind.symm (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) f₀).1, ← split]
    exact (fixed_polar_iff_fixed_proj_eq_zero _).1 hΦ.outputNode)
  have hOrbitSpec : EquivariantPolarFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, hBase]
    exact n₀.g g⟩
  have hInputEstimate := O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
  have hGramG : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = upperThreshold η' l' * (j * dyadicScale η) := fun L hL => by
    obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, ← (symmetric_up h hG).eqv g _ u₀, inner_smul_smul2, hBase,
      ← gram_box_indep ind.symm (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) f₀ ((symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀), ← split]
    refine (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (up_mem_growth_closure h hG O 1 0)).2.2.symm.trans ?_
    have of_equiv2 := O.Z.of_equiv2 hψ (coordinate_form_admissible 0) (d := reduceCoeffs (basisVector 0 : LevelVector p j)) (by simp [reduce_coeffs_basis])
    have hPairSmul := O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _
      (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1))
    change pairing2 (O.inducedMap Φ) (O.G' (basisVector 0)) = _
    rw [hΦ.inducedMap, limitPair, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (orthogonal_of_cancelled hψ hPairSmul (by simp [reduce_coeffs_basis]))
        (orthogonal_of_cancelled hψ hInputEstimate (by simp [reduce_coeffs_basis])), (hInputEstimate.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), inner_smul_right2,
      box_comm, gram_box_self_right, norm_graph_map, norm_up_sq h hG u₀,
      show pairing2 (O.G' (basisVector 0)) (O.G' (basisVector 1)) = _ from
        (map_preserves_cone_geometry h hG O.T (up_mem_growth_closure h hG O 1 0) (up_mem_growth_closure h hG O 1 1)).2.2]
    simp [show pairing2 (G.up (j + 1) (evenLinearForm (survives 1 0))) (G.up (j + 1) (evenLinearForm (survives 1 1))) = 0 from
      gram_up_eq_zero_of_nondegenerate h hG (generalPosition_pair zero_ne_one).exists_uniform_multiplier_of_lifts]
  have le : Le q fun E => upperThreshold η' l' • partitionValue W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, hInputNondegenerate, i₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have plus := Invariant2.fixed_by_finite_coord_stabilizer (Z := pair2 (digitCoordPair p j 0 1) (inputCoord p j 2))
        ((stabilizer_fixed_closed_subcone _).1.box _
          (((stabilizer_fixed_closed_subcone _).1.smul (zeroTwoThreeMass p l') _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)) _
          (hu.fix.mono (fst_factors_through_pair _ _))) nondegenerate_input_and_two.1
    have e := smul_weight_cut τ plus (doubleLowerThreshold η' l')
    rw [fixed, weight_cut_scaled_partition_box hInputNondegenerate i₂.symm hu.fix (residue_eq_upper_add_lower h' ▸ le_add_self), residue_eq_upper_add_lower h',
      add_tsub_cancel_right, hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), split, ← hBase, smul_box2, smul_box2, smul_comm,
      smul_comm τ, smul_partitionElement τ hInputNondegenerate.1, eqv τ _ u₀, (symmetric_up h hG).eqv τ _ u₁, t₀, t₁, t₂, box_comm,
      box_comm (_ • partitionValue W _)] at e
    have u₃ : Uniform2 (pair2 (pair2 (inputCoord p j 1) fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) (inputCoord p j 2)) :=
      nondegenerate_comp_bijective nondegenerate_input_and_two (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hPairComponent := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 u₃).1).2.1
    have sh := box_shift_absorb hSymm9.eqv ((hG.up_properties h j.le_succ).2.2.1.smul (upperThreshold η' l')) u₃
      (hOrbitSpec.outputNode _ hPairComponent) (eqv.perm_apply_eq_of_fixes_torsion hPairComponent)
    obtain ⟨-, hSwappedComponent, i₁⟩ := nondegenerate_pair_iff.1 (nondegenerate_reassociate (nondegenerate_input_and_two (p := p) (j := j)))
    have hScaledFixed : Invariant2 (digitCoordPair p j 0 2) (upperThreshold η' l' • partitionValue W (inputCoord p j 2)) :=
      ((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)
    have hPermInputCoord := (eqv.perm_apply_eq_of_fixes_torsion u₀).mono (fst_factors_through_pair _ (inputCoord p j 2))
    have hPermInputSum := (eqv.perm_apply_eq_of_fixes_torsion hPairComponent).mono (determined_comp (digitCoordPair p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      dist_box_and_assoc_of_indep i₁ (y := y) (y' := y') (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁) hy hy'
    have base : (q fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) ⊞₂ upperThreshold η' l' • partitionValue W (inputCoord p j 2) =
        q (inputCoord p j 0) ⊞₂ upperThreshold η' l' • partitionValue W (inputCoord p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((stabilizer_fixed_closed_subcone _).1.box _ hPermInputSum _ hScaledFixed) ((stabilizer_fixed_closed_subcone _).1.box _ hPermInputCoord _ hScaledFixed)).1,
        (cancel hPermInputSum hScaledFixed).2, (cancel hPermInputCoord hScaledFixed).2, ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq hSwappedComponent hE
    obtain rfl : rename2 g (inputCoord p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : rename2 g (inputCoord p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box2] at this
    rwa [eqv g _ hPairComponent, eqv g _ u₀, smul_comm, smul_partitionElement g hInputNondegenerate.1] at this
  refine ⟨hψ, hOrbitSpec, le, hGramG, ?_, fun L hL => ?_⟩
  · have hQZeroMem : q₀ ∈ growthMatchingClosure G 1 := hBase ▸ mem_growth_closure_of_matches (eventualEquality_single_weight h hG 1 0 eqv le hGramG)
    have mG := (isSubcone_and_isClosed h hG (1 : LinearGroup p j)).1.smul (upperThreshold η' l') _ (up_mem_growth_closure h hG O 1 1)
    have e : O.inducedMap Φ = upperThreshold η' l' • O.G' (basisVector 1) ⊞₂ O.inducedMap q₀ := by
      rw [← O.T.transfer_smul2, split]
      exact (map_preserves_cone_geometry h hG O.T mG hQZeroMem).2.1
    obtain ⟨of_equiv2, hEquivAux⟩ := O.adapted_growth_cancellation_and_gram h hG 1 1
    have off : ∀ {y : W.M.F}, Invariant2 (inputCoord p j 0) y → (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 1).IsAdapted W y := fun hy => by
      rw [coordinateExpansion, map_one]
      exact copySupport_adapted_iff.2 (((generalPosition_inputCoord 0).supported_on_of_depends_on hy).agreeOff (by simp [evenPairIndex_inj]))
    have par := fun {y} hy => (orthogonal_of_opposite_cancels_on_steps (x := y) of_equiv2 hy).smul_left2 (upperThreshold η' l')
    have k₀ := (flat_cancels_on_steps of_equiv2).smul (upperThreshold η' l') _ (hEquivAux _ (off ((symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion u₀))).1
    have k₁ := (O.lowElement_cancels_and_orthogonal h hG hψ 1 1 (reduceCoeffs_basis_ne_zero (j := j) 0)).1
    have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
    rw [hΦ.inducedMap, limitPair, smul_box, ← box_comm_of_cancelled hψ (hConeSmul 0) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0),
      box_comm _ (O.inducedMap q₀)] at e
    rw [hBase, ← reduce_coeffs_basis (j := j), ← dist_eq_zero, ← MetricCone.Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero of_equiv2 (upperThreshold η' l'))
      (par (hEquivAux _ (off f₀)).1) (par ((flat_cancels_on_steps of_equiv2).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq u₀ hL
    have p₁ := weighted_digit_sum_symmetric (D := D) (j := j + 1)
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') hψ)
    have p₂ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← prefix_partition_sum_equivariant _ g _ u₀, degree4, ← p₁.eqv g _ u₀, hBase]
    refine DigitPartitions.controlledApprox_rename g
      (le_antisymm (le_trans (asymptoticDist_le_of_dist_le fun t => ?_) hΦ.controlled_approx_of_same_point.le) (asymptotic_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.hScaledBound8]
    have x₀ := (stabilizer_fixed_closed_subcone _).1.smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₀).2
    have x₁ := (stabilizer_fixed_closed_subcone _).1.smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, InFixedPolar x → Invariant2 (inputCoord p j 1) x → InFixedPolar (x ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 1)) →
        Invariant2 (inputCoord p j 0) y →
          stabilizerProj (inputCoord p j 0) ((x ⊞₂ y) ⊞₂ t • basePairPrefixSum W j) = y ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 0) :=
      fun hxPolar fx hNormSq hFixedMem => by
        have hBox := (stabilizer_fixed_closed_subcone _).1.box _ hFixedMem _ x₀
        rw [basePairPrefixSum, box_comm (prefixPartitionSum W _ _), smul_box,
          (indep_product_formulas ind.symm hxPolar ((inFixedPolar_and_fixed_prefix u₁).1.smul t) hNormSq fx x₁ hFixedMem x₀).2.2,
          proj_box_eq_of_indep ind.symm (fun _ _ e => e) hNormSq ((stabilizer_fixed_closed_subcone _).1.box _ fx _ x₁) hBox, stabilizerProj,
          proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hBox]
    have hSamePointApprox := ((O.lift_up_zero h hG).smul h hG (upperThreshold η' l')).controlled_approx_of_same_point _ u₁
    rw [← pr (hSymm9.outputNode _ u₁) (hSymm9.eqv.perm_apply_eq_of_fixes_torsion u₁)
        ((hSamePointApprox.slotCompression u₁ hp (transition_weights_admissible ((isAdmissibleWeight.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_digit_sum_symmetric p₂).outputNode _ u₁) ((weighted_digit_sum_symmetric (D := D) p₂).eqv.perm_apply_eq_of_fixes_torsion u₁)
        (((controlled_refl _ _).slotCompression u₁ hp p₂).1 t) (p₁.eqv.perm_apply_eq_of_fixes_torsion u₀), ← split,
      box_comm (weighted_digit_sum_mem D _ _ (inputCoord p j 1))]
    exact ((lipschitz_proj ((stabilizer_fixed_closed_subcone (inputCoord p j 0)).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end AuxiliaryTheory.CoordinateModels.TaggedMatrixLimits2
