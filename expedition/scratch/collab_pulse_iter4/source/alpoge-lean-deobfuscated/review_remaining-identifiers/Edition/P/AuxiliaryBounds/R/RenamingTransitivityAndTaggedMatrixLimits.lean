/- Reading edition
Shows that the renaming group acts transitively on nondegenerate labellings and preserves
controlled approximation, then derives swap, splitting and lifting properties for families
with a tagged matrix limit.
-/

module

public import P.AuxiliaryBounds.T.TaggedLimitFlatnessUnderSwaps

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (asymptoticDist_le_of_dist_le gram_box_self_right gram_box_indep)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (fixed_by_finite_coord_stabilizer)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (weight_cut_scaled_partition_box smul_weight_cut smul_stabilizer_proj fixed_polar_iff_fixed_proj_eq_zero proj_box_eq_of_indep orbit_extension_eqv_and_base)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportData W} {G : DigitFamily W j}

theorem exists_renaming_of_fiberCount_eq {Γ : Type} [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem controlledApprox_smul (g : RenamingGroup) {Ξ x y : W.M.F} (h : ControlledApprox Ξ x y) : ControlledApprox (g • Ξ) (g • x) (g • y) := by
  unfold ControlledApprox asymptoticDist at h ⊢
  simpa only [← smul_comm g _ Ξ, ← smul_box2, _root_.dist_smul] using h
variable [W.IsDense] {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G) {u Φ : W.M.F}
include h hG
theorem HasTaggedMatrixLimit.box_input_coord_eq_swap_box (hΦ : HasTaggedMatrixLimit O u Φ) : Φ ⊞₂ upperThreshold η l • G.up (j + 1) (evenBasisForm p j 2) =
    rho2 _ evenEmbedding (swapCoords3 p j 1 2) • Φ ⊞₂ upperThreshold η l • G.up (j + 1) (evenBasisForm p j 1) := by
  have ub := (growth_matching_closure_flat_and_closed h hG (1 : LinearGroup p j)).1
  have U : ∀ i, G.up (j + 1) (evenBasisForm p j i) ∈ eventualGramLiftClosure G 1 := up_evenLinearForm_mem_growthClosure h hG O 1
  have R := fun i => ub.smul (upperThreshold η l) _ (U i)
  have mv := hΦ.move h hG (swapCoords3 p j 1 2)
  have s₀ : basisImage (swapCoords3 p j 1 2) 0 = basisVector 0 := swap_coords_basis_vector 1 2 0
  have s₁ : basisImage (swapCoords3 p j 1 2) 1 = basisVector 2 := swap_coords_basis_vector 1 2 1
  have sU := constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion (generalPosition_evenBasisForm i).exists_uniform_multiplier_of_lifts
  have c := fun {a b : W.M.F} (ha : Invariant2 (evenBasisPair p j 1 2) a) (hb : Invariant2 (evenBasisPair p j 1 2) b) =>
    (dist_box_and_assoc_of_indep ((generalPosition_evenBasisForm 0).linear_independent_of_cover (generalPosition_pair_evenBasisForm (by norm_num)) (by simp [pairDigitIndices, evenDigitIndex_inj]))
      ((equivariantPolarFamily_up h hG).outputNode _ (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts) (F 0) ha hb).2
  refine dist_eq_zero.1 ((to_filtration_dist_add_gram h hG O.T (ub.box _ (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero (j := j) a))
  have hConeSmulPair := fun a b => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero (j := j) a) (reduceCoeffs_basis_ne_zero (j := j) b))
  rw [(to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) (R 2)).2.1, (to_filtration_dist_add_gram h hG O.T sU (R 1)).2.1,
    FiniteRankModel.DimensionPreservingMap.transfer_smul, FiniteRankModel.DimensionPreservingMap.transfer_smul]
  change O.inducedMap Φ ⊞₂ _ = O.inducedMap (_ • Φ) ⊞₂ _
  rw [hΦ.inducedMap, mv.2.1, s₀, s₁, taggedPair, taggedPair, box_right_comm_of_cancelled (is_admissible_weight_energy η l) (hConeSmulPair 0 1) (k 2) (reduceCoeffs_basis_ne_zero 0),
    box_right_comm_of_cancelled (is_admissible_weight_energy η l) (hConeSmulPair 0 2) (k 1) (reduceCoeffs_basis_ne_zero 0), ← smul_box, ← smul_box]
  simp only [GrowthLiftData.G', GrowthLiftData.inducedMap]
  rw [← (to_filtration_dist_add_gram h hG O.T (U 0) (U 1)).2.1, ← (to_filtration_dist_add_gram h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (to_filtration_dist_add_gram h hG O.T (U 0) (U 2)).2.1, ← (to_filtration_dist_add_gram h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (fst_factors_through_pair _ _)) ((F 2).mono (snd_factors_through_pair _ _)), box_comm (G.up _ (evenBasisForm p j 1)),
    c ((F 2).mono (snd_factors_through_pair _ _)) ((F 1).mono (fst_factors_through_pair _ _))]
theorem HasTaggedMatrixLimit.split (hΦ : HasTaggedMatrixLimit O u Φ) : Φ = upperThreshold η l • G.up (j + 1) (evenBasisForm p j 1) ⊞₂ stabilizerProj (evenBasisForm p j 0) Φ := by
  set g := rho2 _ evenEmbedding (swapCoords3 p j 1 2)
  have n := equivariantPolarFamily_smul (equivariantPolarFamily_up h hG) (upperThreshold η l)
  have A := fun i => n.outputNode _ (generalPosition_evenBasisForm i).exists_uniform_multiplier_of_lifts
  have B := fun i => n.eqv.perm_apply_eq_of_fixes_torsion (generalPosition_evenBasisForm i).exists_uniform_multiplier_of_lifts
  have e₀ : rename2 g (evenBasisForm p j 0) = evenBasisForm p j 0 := by rw [rename_even_linear_form]; exact congrArg evenForm (swap_coords_basis_vector 1 2 0)
  have e₂ : rename2 g (evenBasisForm p j 1) = evenBasisForm p j 2 := by rw [rename_even_linear_form]; exact congrArg evenForm (swap_coords_basis_vector 1 2 1)
  have hSmulPhiFixed : Invariant2 (evenBasisPair p j 0 2) (g • Φ) := by
    have := (hΦ.perm_apply_eq_of_fixes_torsion h hG).smul g
    rwa [show rename2 g (evenBasisPair p j 0 1) = pair2 (rename2 g (evenBasisForm p j 0)) (rename2 g (evenBasisForm p j 1)) from rfl, e₀, e₂]
      at this
  have hPhiFixed : Invariant2 (evenBasisPair p j 1 0) Φ :=
    (hΦ.perm_apply_eq_of_fixes_torsion h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = stabilizerProj (evenBasisPair p j 1 0) (upperThreshold η l • G.up (j + 1) (evenBasisForm p j 2) ⊞₂ Φ) := by
        rw [proj_box_eq_of_indep ((generalPosition_evenBasisForm 2).linear_independent_of_cover (generalPosition_pair_evenBasisForm one_ne_zero) (by simp [pairDigitIndices, evenDigitIndex_inj]))
          (fun _ _ e => e)
          (A 2) (B 2) hPhiFixed, stabilizerProj, proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hPhiFixed]
    _ = stabilizerProj (evenBasisPair p j 1 0) (upperThreshold η l • G.up (j + 1) (evenBasisForm p j 1) ⊞₂ g • Φ) := by
        rw [box_comm, hΦ.box_input_coord_eq_swap_box h hG, box_comm]
    _ = _ := by
        rw [pair_proj_box_of_indep ((generalPosition_evenBasisForm 1).linear_independent_of_cover (generalPosition_pair_evenBasisForm (by norm_num)) (by simp [pairDigitIndices, evenDigitIndex_inj]))
          (fst_factors_through_pair _ _) (A 1) (B 1) hSmulPhiFixed, ← e₀, ← smul_stabilizer_proj, e₀,
          (show Invariant2 (evenBasisForm p j 0) (stabilizerProj (evenBasisForm p j 0) Φ) from
            (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1) g e₀]
theorem HasTaggedMatrixLimit.lift (hΦ : HasTaggedMatrixLimit O u Φ) {a a' : ℝ → ℝ≥0} (hu : SaturatedFiltration O (zeroTwoThreeWeight p l) a a' u) :
    O.Lift (upperThreshold η l) (energy η l) (orbitExtension (evenBasisForm p j 0) (stabilizerProj (evenBasisForm p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := stabilizerProj (evenBasisForm p j 0) Φ
  have hψ := is_admissible_weight_energy (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := nondegenerate_pair_iff.1 (generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have hYFixed : Invariant2 (evenBasisForm p j 0) y := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  obtain ⟨eqv, hEquivSpec⟩ := orbit_extension_eqv_and_base u₀ hYFixed
  set q := orbitExtension (evenBasisForm p j 0) y
  have hSymmetricThreshold := equivariantPolarFamily_smul (equivariantPolarFamily_up h hG) (upperThreshold η l)
  have a₁ := hSymmetricThreshold.outputNode _ u₁
  have b₁ := hSymmetricThreshold.eqv.perm_apply_eq_of_fixes_torsion u₁
  have hSymmetricEquiv := (equivariantPolarFamily_up h hG).eqv
  have cf := fun {Γ : Type} (Z : SampleDomain → Γ) => (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have ny : InFixedPolar y := by
    rw [fixed_polar_iff_fixed_proj_eq_zero, ← (invariantPart_and_polar_box_of_indep ind.symm a₁ b₁ hYFixed).1, ← sp, ← fixed_polar_iff_fixed_proj_eq_zero]
    exact hΦ.outputNode
  have hQSpec : EquivariantPolarFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, hEquivSpec]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (evenBasisForm p j i) ∈ eventualGramLiftClosure G 1 := up_evenLinearForm_mem_growthClosure h hG O 1
  have hConeSmul := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η l) _
    (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero (j := j) a))
  have hGramEq : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = upperThreshold η l * (j * logWindowWidth η) := fun L hL => by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    rw [← eqv g _ u₀, ← hSymmetricEquiv g _ u₀, inner_smul_smul2, hEquivSpec,
      ← gram_box_indep ind.symm a₁ b₁ hYFixed (hSymmetricEquiv.perm_apply_eq_of_fixes_torsion u₀), ← sp,
      ← (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) (U 0)).2.2]
    have of_equiv2 := O.Z.of_equiv2 hψ (isAdmissibleForm_lapply 0) (d := reduceCoeffs (basisVector 0 : PrimePowerCoordSpace p j)) (by simp [reduce_coeffs_basis])
    have k := O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
    change pairing2 (O.inducedMap Φ) (O.G' (basisVector 0)) = _
    rw [hΦ.inducedMap, taggedPair, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (orthogonal_F_H_lapply_of_cancelled hψ (O.Z.isFibreClosedCone_cancelled.cone.smul _ _
        (cancelled_growthGenerator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1))) (by simp [reduce_coeffs_basis]))
        (orthogonal_F_H_lapply_of_cancelled hψ k (by simp [reduce_coeffs_basis])), (k.weight3 hψ).1 _ (reduceCoeffs_basis_ne_zero 0), inner_smul_right2,
      box_comm,
      gram_box_self_right, norm_from_zero_map, normFromZero_up_sq h hG u₀,
      show pairing2 (O.G' (basisVector 0)) (O.G' (basisVector 1)) = _ from (to_filtration_dist_add_gram h hG O.T (U 0) (U 1)).2.2]
    simp [show pairing2 (G.up (j + 1) (evenBasisForm p j 0)) (G.up (j + 1) (evenBasisForm p j 1)) = 0 from
      gram_up_eq_zero_of_nondegenerate h hG (generalPosition_pair_evenBasisForm zero_ne_one).exists_uniform_multiplier_of_lifts]
  have le : Le q fun E => upperThreshold η l • partitionValue W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, hInputNondegenerate, i₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_input_var_coord_two (p := p) (j := j))
    have pl : FixedByFiniteCoordStabilizer (zeroTwoThreeWeight p l • partitionValue W (evenBasisForm p j 2) ⊞₂ u) :=
      Invariant2.fixed_by_finite_coord_stabilizer (Z := pair2 (evenBasisPair p j 0 1) (evenBasisForm p j 2)) ((cf _).box _
        (((cf _).smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)) _ (hu.fix.mono (fst_factors_through_pair _ _)))
      nondegenerate_pair_input_var_coord_two.1
    have e := smul_weight_cut τ pl (doubleLowerThreshold η l)
    rw [fixed, weight_cut_scaled_partition_box hInputNondegenerate i₂.symm hu.fix (residue_eq_upper_add_lower h ▸ le_add_self), residue_eq_upper_add_lower h,
      add_tsub_cancel_right, hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), sp, ← hEquivSpec, smul_box2, smul_box2, smul_comm, smul_comm τ,
      smul_partitionElement τ hInputNondegenerate.1, eqv τ _ u₀,
      hSymmetricEquiv τ _ u₁, t₀, t₁, t₂, box_comm, box_comm (_ • partitionValue W _)] at e
    have u₃ : Uniform2 (pair2 (pair2 (evenBasisForm p j 1) fun ω => evenBasisForm p j 0 ω + evenBasisForm p j 2 ω) (evenBasisForm p j 2)) :=
      nondegenerate_comp_bijective nondegenerate_pair_input_var_coord_two (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hInnerSndNondeg := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 u₃).1).2.1
    obtain ⟨-, hSwappedComponent, i₁⟩ := nondegenerate_pair_iff.1 (nondegenerate_pair_swap_assoc2 (nondegenerate_pair_input_var_coord_two (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : Invariant2 (evenBasisPair p j 0 2) a) (hb : Invariant2 (evenBasisPair p j 0 2) b) =>
      dist_box_and_assoc_of_indep i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (upperThreshold η l) _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair (evenBasisForm p j 0) _)
    have f₀ := (eqv.perm_apply_eq_of_fixes_torsion u₀).mono (fst_factors_through_pair _ (evenBasisForm p j 2))
    have f₁ := (eqv.perm_apply_eq_of_fixes_torsion hInnerSndNondeg).mono (determined_comp (evenBasisPair p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => evenBasisForm p j 0 ω + evenBasisForm p j 2 ω) ⊞₂ upperThreshold η l • partitionValue W (evenBasisForm p j 2) =
        q (evenBasisForm p j 0) ⊞₂ upperThreshold η l • partitionValue W (evenBasisForm p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact (box_sum_add_eq_of_partition_bound hSymmetricThreshold.eqv ((hG.up_properties_of_le h j.le_succ).2.2.1.smul (upperThreshold η l)) u₃ (hQSpec.outputNode _ hInnerSndNondeg)
        (eqv.perm_apply_eq_of_fixes_torsion hInnerSndNondeg)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_renaming_of_fiberCount_eq hSwappedComponent hE
    obtain rfl : rename2 g (evenBasisForm p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : rename2 g (evenBasisForm p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box2] at this
    rwa [eqv g _ hInnerSndNondeg, eqv g _ u₀, smul_comm, smul_partitionElement g hInputNondegenerate.1] at this
  refine ⟨hψ, hQSpec, le, hGramEq, ?_, fun L hL => ?_⟩
  · have e : O.inducedMap Φ = upperThreshold η l • O.G' (basisVector 1) ⊞₂ O.inducedMap y := by
      rw [← O.T.transfer_smul2, sp]
      exact (to_filtration_dist_add_gram h hG O.T ((growth_matching_closure_flat_and_closed h hG 1).1.smul _ _ (U 1))
        (hEquivSpec ▸ mem_closure_of_eventually_matches_growth (eventually_matches_growth_single h hG 1 0 eqv le hGramEq))).2.1
    obtain ⟨of_equiv2, hDiagonalSpec⟩ := O.growth_coordinate_opposite_and_cancellation h hG 1 1
    have off : ∀ {x : W.M.F}, Invariant2 (evenBasisForm p j 0) x → (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 1).IsAdapted W x := fun hx => by
      rw [coordinateExpansion, map_one]
      exact copySupport_adapted_iff.2 (((generalPosition_evenBasisForm 0).supported_on_of_depends_on hx).agreeOff (by simp [evenDigitIndex_inj]))
    have par := fun {x} hx => (orthogonal_of_opposite_cancels_on_steps (x := x) of_equiv2 hx).smul_left2 (upperThreshold η l)
    rw [hΦ.inducedMap, taggedPair, smul_box, ← box_right_comm_of_cancelled hψ (hConeSmul 0) (hConeSmul 1) (reduceCoeffs_basis_ne_zero 0), box_comm _ (O.inducedMap y)] at e
    rw [hEquivSpec, ← reduce_coeffs_basis (j := j), ← dist_eq_zero, ← MetricCone.Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero of_equiv2 (upperThreshold η l))
      (par (hDiagonalSpec _ (off hYFixed)).1) (par ((flat_cancels_on_steps of_equiv2).box _
        ((flat_cancels_on_steps of_equiv2).smul _ _ (hDiagonalSpec _ (off (hSymmetricEquiv.perm_apply_eq_of_fixes_torsion u₀))).1) _
        (O.cancels_on_steps_f_and_gram_opposite_zero h hG hψ 1 1 (reduceCoeffs_basis_ne_zero 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq u₀ hL
    have p₁ := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1)
      (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) hψ)
    have p₂ := is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) (isAdmissibleWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqv_prefix_partition_sum _ g _ u₀, degree4, ← p₁.eqv g _ u₀, hEquivSpec]
    refine controlledApprox_smul g (le_antisymm (le_trans (asymptoticDist_le_of_dist_le fun t => ?_) hΦ.controlled_approx_of_same_point.le) (asymptotic_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.hSevenLeP4]
    have x₀ := (cf _).smul t _ (prefixPartitionSum_inFixedPolar_fixed (W := W) u₀).2
    have x₁ := (cf _).smul t _ (prefixPartitionSum_inFixedPolar_fixed (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, InFixedPolar a → Invariant2 (evenBasisForm p j 1) a → InFixedPolar (a ⊞₂ t • prefixPartitionSum W (j + 1) (evenBasisForm p j 1)) →
        Invariant2 (evenBasisForm p j 0) b →
          stabilizerProj (evenBasisForm p j 0) ((a ⊞₂ b) ⊞₂ t • basePairPrefixSum W j) = b ⊞₂ t • prefixPartitionSum W (j + 1) (evenBasisForm p j 0) :=
      fun firstInput fa na' fb => by
        have hBoxFixed := (cf _).box _ fb _ x₀
        rw [basePairPrefixSum, box_comm (prefixPartitionSum W _ _), smul_box,
          (indep_product_formulas ind.symm firstInput ((prefixPartitionSum_inFixedPolar_fixed u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          proj_box_eq_of_indep ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) hBoxFixed, stabilizerProj,
          proj_eq_self ((cf _).closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hBoxFixed]
    rw [← pr a₁ b₁ (((((O.lift_up h hG).smul h hG (upperThreshold η l)).controlled_approx_of_same_point _ u₁).slotCompression u₁ hp
        (is_admissible_weight_degree_weight ((isAdmissibleWeight.const 0).smul _))).1 t) hYFixed,
      ← pr ((equivariant_polar_weighted_digit_sum p₂).outputNode _ u₁) ((equivariant_polar_weighted_digit_sum (D := D) p₂).eqv.perm_apply_eq_of_fixes_torsion u₁)
        (((controlled_refl _ _).slotCompression u₁ hp p₂).1 t) (p₁.eqv.perm_apply_eq_of_fixes_torsion u₀), ← sp,
      box_comm (digitWeightedSum D _ _ (evenBasisForm p j 1))]
    exact ((lipschitz_proj ((cf _).closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
