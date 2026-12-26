/- Reading edition
Constructs an equivariant shifted height-transfer site from a ray-fold state by verifying
translation, centering, invariance, Lipschitz, and linking formulas for the shifted matrix
block and offset functional.
-/

module

public import P.Zeta.U.UpperRayFoldStateProperties
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SumProductState

variable {h : LocalExpansionData L} {p : Place2 L} (s : SumProductState h p)

def matrixBlock : IntegralModelData L (𝓞 L) h.W.M p.1.P p.1.kernelIdeal2 :=
  ((h.matrixBlock p).absorb_shift s.point2.pt.1 s.point_to_model_spec.2).comp (chosenEndomorphism (ext_generatedDense h.toExt))
    (copyEndo_preservesDim (ext_generatedDense h.toExt))

def act2 : s.matrixBlock.T.GroupAction2 (finiteRenamingGroup CoordSlot) := shiftedBaseAction s.point_to_model_spec.2 (h.localAction p) copyIndex s.perm_apply_eq_of_fixes_torsion

theorem action_frobenius_lift_comm (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.act2.app g (s.matrixBlock.placeImage S) = s.matrixBlock.placeImage ((h.W.act.hom g).app κ S) := by
  have hΛ := s.point_to_model_spec.2
  have hcp : (chosenEndomorphism (ext_generatedDense h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (copyIndex g)).app κ ((chosenEndomorphism (ext_generatedDense h.toExt)).app κ S) :=
    (exists_copy_endomorphism h.W (ext_generatedDense h.toExt)).choose_spec.2.2 g S
  show (h.localAction p).app (copyIndex g) (rebaseSub hΛ ((h.matrixBlock p).placeImage ((chosenEndomorphism (ext_generatedDense h.toExt)).app κ S))) =
    rebaseSub hΛ ((h.matrixBlock p).placeImage ((chosenEndomorphism (ext_generatedDense h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.action_frobenius_lift_comm p (copyIndex g)]
  have hX : (h.matrixBlock p).placeImage ((chosenEndomorphism (ext_generatedDense h.toExt)).app κ S) ∈ (h.matrixBlock p).T.C κ :=
    ((h.matrixBlock p).pure2 _).1.1
  unfold rebaseSub
  rw [(h.localAction p).inf2 (copyIndex g) ((h.matrixBlock p).T.closure3 κ (pow_mem_lattice hΛ κ)) ((h.matrixBlock p).T.tensorPow_mem _ _ hX),
    (h.localAction p).scale2 (copyIndex g) _ _ hX, act_pow_of_fixed hΛ (h.localAction p) (s.perm_apply_eq_of_fixes_torsion g) κ]

theorem act_iso_map_comm (g : finiteRenamingGroup CoordSlot) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.matrixBlock.T.C κ, s.act2.app g (s.matrixBlock.map25 t S) = s.matrixBlock.map25 t (s.act2.app g S) := by
  intro S hS
  exact h.act_iso_map_comm p (copyIndex g) t S hS

theorem exists_subquotient_orderHom : ∃ (R : FiniteRankModel.{0} (algClosureZMod p.1.P)) (Z : ReductionData6 s.matrixBlock p.1.ι R) (groupAction2 : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) R),
    ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (groupAction2.hom g).app κ (Z.red S) := by
  haveI : p.1.kernelIdeal2.IsMaximal := (ker_isMaximal_and_liesOver_prime (p.1.P : ℕ) p.1.ι).1
  exact exists_equivariant_reduction s.matrixBlock p.1.ι rfl s.act2 (⟨h.W.act, h.W.hActDim⟩ : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M)
    s.action_frobenius_lift_comm s.act_iso_map_comm

def agreeOff (y : h.W.M.F) : ℝ := (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y.center2) s.point2

namespace ShiftedSiteHelpers

theorem centered_of_firstMoment_zero {y : h.W.M.F} (hy : y.mean2 = 0) : y.center2 = y := by
  unfold Filtration2.center2
  rw [hy, neg_zero, Filtration2.translate_zero]

theorem blockEmbedding_translate (y : h.W.M.F) (c : ℝ) :
    (permutingSymmetry h.toExt).φ (y.translate2 c) = ((permutingSymmetry h.toExt).φ y).translate2 c :=
  Filtration2.ext_of_dense dense_univ fun a _ => by
    simp only [permutingSymmetry, copyEmbed, FiniteRankModel.isoTransfer_step, Filtration2.step_translate]

theorem b_blockEmbedding_centered (y : h.W.M.F) (n : (h.stageFactor p).T.toMeasuredLattice.X) :
    (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y.center2) n = (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) n := by
  have e : y.center2 = y.translate2 (-y.mean2) := rfl
  rw [e, blockEmbedding_translate]
  have := (h.stageFactor p).busemann_smul_shift 1 (-y.mean2) ((permutingSymmetry h.toExt).φ y) n
  simpa using this

theorem volume_translateWitt_eq_zero {n : s.matrixBlock.stageFactor.T.toMeasuredLattice.X} (hn : s.matrixBlock.stageFactor.volume3 n = 0) :
    (h.stageFactor p).volume3 (translateWitt s.point_to_model_spec.2 n) = 0 := by
  have hΛ : (h.matrixBlock p).T.toMeasuredLattice.volume3 s.point2.pt.1 = 0 := s.point_to_model_spec.1
  have e : ((h.matrixBlock p).T.absorb_shift s.point2.pt.1 s.point_to_model_spec.2).toMeasuredLattice.volume3 n.pt.1 = 0 := hn
  rw [rebase_volume s.point_to_model_spec.2 n.pt.2, hΛ] at e
  have ht : (translateWitt s.point_to_model_spec.2 n).pt.1 = n.pt.1 := rebaseIsometry_apply_pt s.point_to_model_spec.2 n
  show (h.matrixBlock p).T.toMeasuredLattice.volume3 (translateWitt s.point_to_model_spec.2 n).pt.1 = 0
  calc (h.matrixBlock p).T.toMeasuredLattice.volume3 (translateWitt s.point_to_model_spec.2 n).pt.1 = (h.matrixBlock p).T.toMeasuredLattice.volume3 n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem shifted_b_eq_translateWitt_sub (y : h.W.M.F) {n : s.matrixBlock.stageFactor.T.toMeasuredLattice.X} (hn : s.matrixBlock.stageFactor.volume3 n = 0) :
    s.matrixBlock.stageFactor.b y n = (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) (translateWitt s.point_to_model_spec.2 n) -
      (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) s.point2 := by
  have e1 := comp_b ((h.matrixBlock p).absorb_shift s.point2.pt.1 s.point_to_model_spec.2) (chosenEndomorphism (ext_generatedDense h.toExt))
    (copyEndo_preservesDim (ext_generatedDense h.toExt)) y n
  have e2 := b_rebase_eq_sub s.point_to_model_spec.2 s.point_to_model_spec.1 ((permutingSymmetry h.toExt).φ y) (volume_translateWitt_eq_zero s hn)
  have hSymmApply : (translateWitt s.point_to_model_spec.2).symm (translateWitt s.point_to_model_spec.2 n) = n := (translateWitt s.point_to_model_spec.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.matrixBlock p).absorb_shift s.point2.pt.1 s.point_to_model_spec.2).stageFactor.b ((permutingSymmetry h.toExt).φ y)) hSymmApply.symm

end ShiftedSiteHelpers

theorem joinedRays : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → Filtration2.IsOpposite (h.W.F x) (h.W.F x') →
    ∀ n : s.matrixBlock.stageFactor.T.toMeasuredLattice.X, s.matrixBlock.stageFactor.volume3 n = 0 →
      s.matrixBlock.stageFactor.b (h.W.F x) n + s.matrixBlock.stageFactor.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' hAgree n hn
  rw [ShiftedSiteHelpers.shifted_b_eq_translateWitt_sub s _ hn, ShiftedSiteHelpers.shifted_b_eq_translateWitt_sub s _ hn]
  have h1 := b_opposite_adapted_add_le_zero (h := h) (p := p) hx hx' hAgree _ (ShiftedSiteHelpers.volume_translateWitt_eq_zero s hn)
  have h2 := s.b_opposite_pointToModel_nonneg hx hx' hAgree
  linarith

theorem off_smul (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : s.agreeOff (g • y) = s.agreeOff y := by
  have e1 : (g • y).center2 = g • y.center2 := by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn]
    unfold Filtration2.center2
    rw [h.W.actOn_shift, h.W.degree_actOn]
  have e2 : (permutingSymmetry h.toExt).φ (g • y.center2) = copyIndex g • (permutingSymmetry h.toExt).φ y.center2 :=
    copyEmbed_group_smul _ g y.center2
  have hfix : (h.localAction p).actOnChains (copyIndex g) s.point2 = s.point2 := ImportedChain.ext (Subtype.ext (s.perm_apply_eq_of_fixes_torsion g))
  have := LocalExpansionData.pairing_action_invariant h p (copyIndex g) ((permutingSymmetry h.toExt).φ y.center2) s.point2
  rw [hfix] at this
  unfold agreeOff
  rw [e1, e2, EquivariantModel.smul_eq_actOn]
  exact this

theorem abs_off_sub_le (y y' : h.W.M.F) (hy : y.mean2 = 0) (hy' : y'.mean2 = 0) :
    |s.agreeOff y - s.agreeOff y'| ≤ dist y y' * s.residueCount := by
  unfold agreeOff
  rw [ShiftedSiteHelpers.centered_of_firstMoment_zero hy, ShiftedSiteHelpers.centered_of_firstMoment_zero hy']
  set a := (permutingSymmetry h.toExt).φ y
  set a' := (permutingSymmetry h.toExt).φ y'
  have hl := ((h.stageFactor p).center_properties a a').2.2.2.2 s.point2 ImportedChain.o s.point_to_model_spec.1 (h.stageFactor p).height_origin
  simp only [IndexSet.busemann_origin, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (copyEmbed _ y) (copyEmbed _ y') = dist y y'
    exact (FiniteRankModel.isometry_isoTransfer _ (fun A => copyEndo_preservesDim (ext_generatedDense h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.center2 a'.center2 ≤ dist y y' := by
    have e := Filtration2.dist_sq_eq_truncation_add_degree (h.stageFactor p).mass_eq_one a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.center2) (y := a'.center2), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.mean2 - a'.mean2)]
  have hd : dist s.point2 ImportedChain.o ≤ s.residueCount := s.dist_point_to_model_origin_le_residue_count
  calc _ ≤ dist a.center2 a'.center2 * dist s.point2 ImportedChain.o := hl
    _ ≤ dist y y' * s.residueCount :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem offset_zero : s.agreeOff 0 = 0 := by
  have e : (permutingSymmetry h.toExt).φ (0 : h.W.M.F) = 0 :=
    FiniteRankModel.isoTransfer_zero _ (fun A => copyEndo_preservesDim (ext_generatedDense h.toExt) Unit A)
  have h0 : (h.stageFactor p).b ((permutingSymmetry h.toExt).φ 0) s.point2 = 0 := by
    rw [e]
    exact busemann_zero s.point_to_model_spec.1
  exact (ShiftedSiteHelpers.b_blockEmbedding_centered (p := p) 0 s.point2).trans h0

theorem neg_norm_fixed_proj_mul_count_le_offset (y : h.W.M.F) (hy : y.mean2 = 0) : -(norm2 (fixedProj y) * s.residueCount) ≤ s.agreeOff y := by
  unfold agreeOff
  rw [ShiftedSiteHelpers.centered_of_firstMoment_zero hy]
  exact s.b_blockEmbedding_pointToModel_ge hy

theorem off_eq_off_centered (y : h.W.M.F) : s.agreeOff y = s.agreeOff y.center2 := by
  unfold agreeOff
  rw [Filtration2.truncation_idempotent (h.stageFactor p).mass_eq_one]

theorem exists_volume_zero_point_b_eq_offset_add : ∀ n' : s.matrixBlock.stageFactor.T.toMeasuredLattice.X, s.matrixBlock.stageFactor.volume3 n' = 0 →
    ∃ n : (h.stageFactor p).T.toMeasuredLattice.X, (h.stageFactor p).volume3 n = 0 ∧
      ∀ y : h.W.M.F, (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) n = s.agreeOff y + s.matrixBlock.stageFactor.b y n' := by
  intro n' hn'
  refine ⟨translateWitt s.point_to_model_spec.2 n', ShiftedSiteHelpers.volume_translateWitt_eq_zero s hn', fun y => ?_⟩
  have ho : s.agreeOff y = (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) s.point2 := ShiftedSiteHelpers.b_blockEmbedding_centered (p := p) y s.point2
  rw [ShiftedSiteHelpers.shifted_b_eq_translateWitt_sub s y hn', ho]
  ring

def toReductionData7 : ImportedHeightTransferSite h (permutingSymmetry h.toExt) p where
  matrixBlock := s.matrixBlock
  R := s.exists_subquotient_orderHom.choose
  res := s.exists_subquotient_orderHom.choose_spec.choose
  localAction := s.act2
  action_frobenius_lift_comm := s.action_frobenius_lift_comm
  act_iso_map_comm := s.act_iso_map_comm
  renamingAction := s.exists_subquotient_orderHom.choose_spec.choose_spec.choose
  map_renaming_eq_action := s.exists_subquotient_orderHom.choose_spec.choose_spec.choose_spec
  line := s.joinedRays
  len := s.residueCount
  residue_count_nonneg := s.residue_count_nonneg
  off := s.agreeOff
  off_smul := s.off_smul
  abs_off_sub_le := s.abs_off_sub_le
  offset_zero := s.offset_zero
  neg_norm_fixed_proj_mul_count_le_offset := s.neg_norm_fixed_proj_mul_count_le_offset
  off_eq_off_centered := s.off_eq_off_centered
  link := s.exists_volume_zero_point_b_eq_offset_add

theorem selectedShiftedBase_len : s.toReductionData7.len = s.residueCount := rfl

theorem selectedShiftedBase_matrixBlock : s.toReductionData7.matrixBlock = s.matrixBlock := rfl

theorem translateWitt_shifted_nu (z : h.W.M.F) :
    translateWitt s.point_to_model_spec.2 (s.toReductionData7.nu2 z) = upperRay (h.matrixBlock p) s.point2 ((permutingSymmetry h.toExt).φ z) := by
  rw [upperRay_of_closed s.point_to_model_spec.2]
  exact congrArg (translateWitt s.point_to_model_spec.2) (comp_nu ((h.matrixBlock p).absorb_shift s.point2.pt.1 s.point_to_model_spec.2)
    (chosenEndomorphism (ext_generatedDense h.toExt)) (copyEndo_preservesDim (ext_generatedDense h.toExt)) z)

theorem selectedShiftedBase_b_eq (y : h.W.M.F) {m : s.toReductionData7.X} (hm : s.toReductionData7.volume3 m = 0) :
    s.toReductionData7.b y m = (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference s.point2 ((permutingSymmetry h.toExt).φ y) (translateWitt s.point_to_model_spec.2 m) := by
  exact ShiftedSiteHelpers.shifted_b_eq_translateWitt_sub s y hm

end SumProductState

end ZetaTheory.ScalarExtensionEquiv
