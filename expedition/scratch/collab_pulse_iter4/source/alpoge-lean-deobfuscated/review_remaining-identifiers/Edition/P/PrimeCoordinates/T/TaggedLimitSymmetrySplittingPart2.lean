/- Reading edition
Shows that any two nondegenerate variables are related by a renaming group element, that
this action preserves controlled approximation, and that a tagged matrix limit splits as a
scaled generator plus a stabilizer projection.
-/

module

public import P.PrimeCoordinates.T.TaggedMatrixLimitsAndRenamingsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

theorem exists_renaming_of_fiberCount_eq {Γ : Type} [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem controlledApprox_rename (g : RenamingGroup) {Ξ x y : W.M.F} (h : ControlledApprox Ξ x y) : ControlledApprox (g • Ξ) (g • x) (g • y) := by
  unfold ControlledApprox asymptoticDist at h ⊢
  simpa only [← smul_comm g _ Ξ, ← smul_box2, _root_.dist_smul] using h
variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : WindowParameterBounds p η l) (hG : Good D η l j G) {u Φ : W.M.F}
include h hG
theorem HasTaggedMatrixLimit.swap_tagged_limit_box (hΦ : HasTaggedMatrixLimit O u Φ) : Φ ⊞₂ upperThreshold η l • G.up (j + 1) (inputCoord p j 2) =
    rho2 _ evenEmbedding (swapBasis p j 1 2) • Φ ⊞₂ upperThreshold η l • G.up (j + 1) (inputCoord p j 1) := by
  have ub := (isSubcone_and_isClosed h hG (1 : LinearGroup p j)).1
  have U : ∀ i, G.up (j + 1) (inputCoord p j i) ∈ growthMatchingClosure G 1 := up_mem_growth_closure h hG O 1
  have R := fun i => ub.smul (upperThreshold η l) _ (U i)
  have mv := hΦ.move h hG (swapBasis p j 1 2)
  have s₀ : survives (swapBasis p j 1 2) 0 = basisVector 0 := swapNodes_basis 1 2 0
  have s₁ : survives (swapBasis p j 1 2) 1 = basisVector 2 := swapNodes_basis 1 2 1
  have sU := closedLevelSet.mem_growth_matching_closure (closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_survives (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (symmetric_up h hG).eqv.perm_apply_eq_of_fixes_torsion (generalPosition_inputCoord i).exists_uniform_multiplier_of_lifts
  have c := fun {a b : W.M.F} (ha : Invariant2 (digitCoordPair p j 1 2) a) (hb : Invariant2 (digitCoordPair p j 1 2) b) =>
    (dist_box_and_assoc_of_indep ((generalPosition_inputCoord 0).linear_independent_of_cover (generalPosition_pair (by norm_num)) (by simp [pairIndexSet, evenPairIndex_inj]))
      ((symmetric_up h hG).outputNode _ (generalPosition_inputCoord 0).exists_uniform_multiplier_of_lifts) (F 0) ha hb).2
  refine dist_eq_zero.1 ((map_preserves_cone_geometry h hG O.T (ub.box _ (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero (j := j) a))
  have hConeSmulPair := fun a b => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero (j := j) a) (reduceCoeffs_basis_ne_zero (j := j) b))
  rw [(map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (R 2)).2.1, (map_preserves_cone_geometry h hG O.T sU (R 1)).2.1,
    FiniteRankModel.DimensionPreservingMap.transfer_smul, FiniteRankModel.DimensionPreservingMap.transfer_smul]
  change O.inducedMap Φ ⊞₂ _ = O.inducedMap (_ • Φ) ⊞₂ _
  rw [hΦ.inducedMap, mv.2.1, s₀, s₁, limitPair, limitPair, box_comm_of_cancelled (energy_admissible η l) (hConeSmulPair 0 1) (k 2) (reduceCoeffs_basis_ne_zero 0),
    box_comm_of_cancelled (energy_admissible η l) (hConeSmulPair 0 2) (k 1) (reduceCoeffs_basis_ne_zero 0), ← smul_box, ← smul_box]
  simp only [GrowthActionCompatibility.G', GrowthActionCompatibility.inducedMap]
  rw [← (map_preserves_cone_geometry h hG O.T (U 0) (U 1)).2.1, ← (map_preserves_cone_geometry h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (map_preserves_cone_geometry h hG O.T (U 0) (U 2)).2.1, ← (map_preserves_cone_geometry h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (fst_factors_through_pair _ _)) ((F 2).mono (snd_factors_through_pair _ _)), box_comm (G.up _ (inputCoord p j 1)),
    c ((F 2).mono (snd_factors_through_pair _ _)) ((F 1).mono (fst_factors_through_pair _ _))]
theorem HasTaggedMatrixLimit.split (hΦ : HasTaggedMatrixLimit O u Φ) : Φ = upperThreshold η l • G.up (j + 1) (inputCoord p j 1) ⊞₂ stabilizerProj (inputCoord p j 0) Φ := by
  set g := rho2 _ evenEmbedding (swapBasis p j 1 2)
  have n := symmetric_smul (symmetric_up h hG) (upperThreshold η l)
  have A := fun i => n.outputNode _ (generalPosition_inputCoord i).exists_uniform_multiplier_of_lifts
  have B := fun i => n.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_inputCoord i).exists_uniform_multiplier_of_lifts
  have e₀ : rename2 g (inputCoord p j 0) = inputCoord p j 0 := by rw [rename_evenLinearForm]; exact congrArg evenLinearForm (swapNodes_basis 1 2 0)
  have e₂ : rename2 g (inputCoord p j 1) = inputCoord p j 2 := by rw [rename_evenLinearForm]; exact congrArg evenLinearForm (swapNodes_basis 1 2 1)
  have hSmulPhiFixed : Invariant2 (digitCoordPair p j 0 2) (g • Φ) := by
    have := (hΦ.perm_apply_eq_of_fixes_torsion h hG).smul g
    rwa [show rename2 g (digitCoordPair p j 0 1) = pair2 (rename2 g (inputCoord p j 0)) (rename2 g (inputCoord p j 1)) from rfl, e₀, e₂]
      at this
  have hPhiFixed : Invariant2 (digitCoordPair p j 1 0) Φ :=
    (hΦ.perm_apply_eq_of_fixes_torsion h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = stabilizerProj (digitCoordPair p j 1 0) (upperThreshold η l • G.up (j + 1) (inputCoord p j 2) ⊞₂ Φ) := by
        rw [proj_box_eq_of_indep ((generalPosition_inputCoord 2).linear_independent_of_cover (generalPosition_pair one_ne_zero) (by simp [pairIndexSet, evenPairIndex_inj]))
          (fun _ _ e => e)
          (A 2) (B 2) hPhiFixed, stabilizerProj, proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hPhiFixed]
    _ = stabilizerProj (digitCoordPair p j 1 0) (upperThreshold η l • G.up (j + 1) (inputCoord p j 1) ⊞₂ g • Φ) := by
        rw [box_comm, hΦ.swap_tagged_limit_box h hG, box_comm]
    _ = _ := by
        rw [pair_proj_box_of_indep ((generalPosition_inputCoord 1).linear_independent_of_cover (generalPosition_pair (by norm_num)) (by simp [pairIndexSet, evenPairIndex_inj]))
          (fst_factors_through_pair _ _) (A 1) (B 1) hSmulPhiFixed, ← e₀, ← smul_stabilizer_proj, e₀,
          (show Invariant2 (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ) from
            (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1) g e₀]
theorem HasTaggedMatrixLimit.lift (hΦ : HasTaggedMatrixLimit O u Φ) {a a' : ℝ → ℝ≥0} (hu : SaturatedFiltration O (zeroTwoThreeMass p l) a a' u) :
    O.Lift (upperThreshold η l) (energy η l) (orbitExtension (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := stabilizerProj (inputCoord p j 0) Φ
  have hψ := energy_admissible (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 (generalPosition_pair (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have hYFixed : Invariant2 (inputCoord p j 0) y := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  obtain ⟨eqv, hEquivSpec⟩ := orbit_extension_eqv_and_base u₀ hYFixed
  set q := orbitExtension (inputCoord p j 0) y
  have hSymmetricThreshold := symmetric_smul (symmetric_up h hG) (upperThreshold η l)
  have a₁ := hSymmetricThreshold.outputNode _ u₁
  have b₁ := hSymmetricThreshold.eqv.perm_apply_eq_of_fixes_torsion u₁
  have hSymmetricEquiv := (symmetric_up h hG).eqv
  have cf := fun {Γ : Type} (Z : SampleDomain → Γ) => (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have ny : InFixedPolar y := by
    rw [fixed_polar_iff_fixed_proj_eq_zero, ← (invariantPart_and_polar_box_of_indep ind.symm a₁ b₁ hYFixed).1, ← sp, ← fixed_polar_iff_fixed_proj_eq_zero]
    exact hΦ.outputNode
  have hQSpec : EquivariantPolarFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, hEquivSpec]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (inputCoord p j i) ∈ growthMatchingClosure G 1 := up_mem_growth_closure h hG O 1
  have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero (j := j) a))
  have hGramEq : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = upperThreshold η l * (j * dyadicScale η) := fun L hL => by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, ← hSymmetricEquiv g _ u₀, inner_smul_smul2, hEquivSpec,
      ← gram_box_indep ind.symm a₁ b₁ hYFixed (hSymmetricEquiv.perm_apply_eq_of_fixes_torsion u₀), ← sp,
      ← (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (U 0)).2.2]
    have of_equiv2 := O.Z.of_equiv2 hψ (coordinate_form_admissible 0) (d := reduceCoeffs (basisVector 0 : LevelVector p j)) (by simp [reduce_coeffs_basis])
    have k := O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
    change pairing2 (O.inducedMap Φ) (O.G' (basisVector 0)) = _
    rw [hΦ.inducedMap, limitPair, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (orthogonal_of_cancelled hψ (O.Z.isFibreClosedCone_cancelled.cone.smul _ _
        (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1))) (by simp [reduce_coeffs_basis]))
        (orthogonal_of_cancelled hψ k (by simp [reduce_coeffs_basis])), (k.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), inner_smul_right2,
      box_comm,
      gram_box_self_right, norm_graph_map, norm_up_sq h hG u₀,
      show pairing2 (O.G' (basisVector 0)) (O.G' (basisVector 1)) = _ from (map_preserves_cone_geometry h hG O.T (U 0) (U 1)).2.2]
    simp [show pairing2 (G.up (j + 1) (inputCoord p j 0)) (G.up (j + 1) (inputCoord p j 1)) = 0 from
      gram_up_eq_zero_of_nondegenerate h hG (generalPosition_pair zero_ne_one).exists_uniform_multiplier_of_lifts]
  have le : Le q fun E => upperThreshold η l • partitionValue W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, hInputNondegenerate, i₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have pl : FixedByFiniteCoordStabilizer (zeroTwoThreeMass p l • partitionValue W (inputCoord p j 2) ⊞₂ u) :=
      Invariant2.fixed_by_finite_coord_stabilizer (Z := pair2 (digitCoordPair p j 0 1) (inputCoord p j 2)) ((cf _).box _
        (((cf _).smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)) _ (hu.fix.mono (fst_factors_through_pair _ _)))
      nondegenerate_input_and_two.1
    have e := smul_weight_cut τ pl (doubleLowerThreshold η l)
    rw [fixed, weight_cut_scaled_partition_box hInputNondegenerate i₂.symm hu.fix (residue_eq_upper_add_lower h ▸ le_add_self), residue_eq_upper_add_lower h,
      add_tsub_cancel_right, hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), sp, ← hEquivSpec, smul_box2, smul_box2, smul_comm, smul_comm τ,
      smul_partitionElement τ hInputNondegenerate.1, eqv τ _ u₀,
      hSymmetricEquiv τ _ u₁, t₀, t₁, t₂, box_comm, box_comm (_ • partitionValue W _)] at e
    have u₃ : Uniform2 (pair2 (pair2 (inputCoord p j 1) fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) (inputCoord p j 2)) :=
      nondegenerate_comp_bijective nondegenerate_input_and_two (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hInnerSndNondeg := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 u₃).1).2.1
    obtain ⟨-, hSwappedComponent, i₁⟩ := nondegenerate_pair_iff.1 (nondegenerate_reassociate (nondegenerate_input_and_two (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : Invariant2 (digitCoordPair p j 0 2) a) (hb : Invariant2 (digitCoordPair p j 0 2) b) =>
      dist_box_and_assoc_of_indep i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (upperThreshold η l) _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair (inputCoord p j 0) _)
    have f₀ := (eqv.perm_apply_eq_of_fixes_torsion u₀).mono (fst_factors_through_pair _ (inputCoord p j 2))
    have f₁ := (eqv.perm_apply_eq_of_fixes_torsion hInnerSndNondeg).mono (determined_comp (digitCoordPair p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) ⊞₂ upperThreshold η l • partitionValue W (inputCoord p j 2) =
        q (inputCoord p j 0) ⊞₂ upperThreshold η l • partitionValue W (inputCoord p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact (box_shift_absorb hSymmetricThreshold.eqv ((hG.up_properties h j.le_succ).2.2.1.smul (upperThreshold η l)) u₃ (hQSpec.outputNode _ hInnerSndNondeg)
        (eqv.perm_apply_eq_of_fixes_torsion hInnerSndNondeg)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_renaming_of_fiberCount_eq hSwappedComponent hE
    obtain rfl : rename2 g (inputCoord p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : rename2 g (inputCoord p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box2] at this
    rwa [eqv g _ hInnerSndNondeg, eqv g _ u₀, smul_comm, smul_partitionElement g hInputNondegenerate.1] at this
  refine ⟨hψ, hQSpec, le, hGramEq, ?_, fun L hL => ?_⟩
  · have e : O.inducedMap Φ = upperThreshold η l • O.G' (basisVector 1) ⊞₂ O.inducedMap y := by
      rw [← O.T.transfer_smul2, sp]
      exact (map_preserves_cone_geometry h hG O.T ((isSubcone_and_isClosed h hG 1).1.smul _ _ (U 1))
        (hEquivSpec ▸ mem_growth_closure_of_matches (eventualEquality_single_weight h hG 1 0 eqv le hGramEq))).2.1
    obtain ⟨of_equiv2, hDiagonalSpec⟩ := O.adapted_growth_cancellation_and_gram h hG 1 1
    have off : ∀ {x : W.M.F}, Invariant2 (inputCoord p j 0) x → (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 1).IsAdapted W x := fun hx => by
      rw [coordinateExpansion, map_one]
      exact copySupport_adapted_iff.2 (((generalPosition_inputCoord 0).supported_on_of_depends_on hx).agreeOff (by simp [evenPairIndex_inj]))
    have par := fun {x} hx => (orthogonal_of_opposite_cancels_on_steps (x := x) of_equiv2 hx).smul_left2 (upperThreshold η l)
    rw [hΦ.inducedMap, limitPair, smul_box, ← box_comm_of_cancelled hψ (hConeSmul 0) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0), box_comm _ (O.inducedMap y)] at e
    rw [hEquivSpec, ← reduce_coeffs_basis (j := j), ← dist_eq_zero, ← MetricCone.Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero of_equiv2 (upperThreshold η l))
      (par (hDiagonalSpec _ (off hYFixed)).1) (par ((flat_cancels_on_steps of_equiv2).box _
        ((flat_cancels_on_steps of_equiv2).smul _ _ (hDiagonalSpec _ (off (hSymmetricEquiv.perm_apply_eq_of_fixes_torsion u₀))).1) _
        (O.lowElement_cancels_and_orthogonal h hG hψ 1 1 (reduceCoeffs_basis_ne_zero 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    have p₁ := weighted_digit_sum_symmetric (D := D) (j := j + 1)
      (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) hψ)
    have p₂ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) (isAdmissibleWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← prefix_partition_sum_equivariant _ g _ u₀, degree4, ← p₁.eqv g _ u₀, hEquivSpec]
    refine controlledApprox_rename g (le_antisymm (le_trans (asymptoticDist_le_of_dist_le fun t => ?_) hΦ.controlled_approx_of_same_point.le) (asymptotic_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.hScaledBound8]
    have x₀ := (cf _).smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₀).2
    have x₁ := (cf _).smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, InFixedPolar a → Invariant2 (inputCoord p j 1) a → InFixedPolar (a ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 1)) →
        Invariant2 (inputCoord p j 0) b →
          stabilizerProj (inputCoord p j 0) ((a ⊞₂ b) ⊞₂ t • basePairPrefixSum W j) = b ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 0) :=
      fun firstInput fa na' fb => by
        have hBoxFixed := (cf _).box _ fb _ x₀
        rw [basePairPrefixSum, box_comm (prefixPartitionSum W _ _), smul_box,
          (indep_product_formulas ind.symm firstInput ((inFixedPolar_and_fixed_prefix u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          proj_box_eq_of_indep ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) hBoxFixed, stabilizerProj,
          proj_eq_self ((cf _).closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hBoxFixed]
    rw [← pr a₁ b₁ (((((O.lift_up_zero h hG).smul h hG (upperThreshold η l)).controlled_approx_of_same_point _ u₁).slotCompression u₁ hp
        (transition_weights_admissible ((isAdmissibleWeight.const 0).smul _))).1 t) hYFixed,
      ← pr ((weighted_digit_sum_symmetric p₂).outputNode _ u₁) ((weighted_digit_sum_symmetric (D := D) p₂).eqv.perm_apply_eq_of_fixes_torsion u₁)
        (((controlled_refl _ _).slotCompression u₁ hp p₂).1 t) (p₁.eqv.perm_apply_eq_of_fixes_torsion u₀), ← sp,
      box_comm (weighted_digit_sum_mem D _ _ (inputCoord p j 1))]
    exact ((lipschitz_proj ((cf _).closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
