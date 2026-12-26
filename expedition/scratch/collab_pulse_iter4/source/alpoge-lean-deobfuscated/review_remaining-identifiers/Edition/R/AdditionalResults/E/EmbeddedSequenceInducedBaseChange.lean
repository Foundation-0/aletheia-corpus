/- Reading edition
Combines compatibility of stage maps, pullback of centers, and triviality of skipped
centers to establish base change for induced and normalized blowup sequences.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.E.EmbeddedSequenceCenterBaseChange
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.D.DroppedSubschemesUnderEmbeddedBaseChange
import R.AdditionalResults.E.EmbeddedSequenceTotalStageBaseChange
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.T.TrimmingReindexedBlowupPullbacks
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.E.EmbeddedSequenceStageMaps
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequenceBaseChange

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {hOrthPrime : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType hOrthPrime]
  {S : EmbeddedSequenceData k Y hDimY} {S' : EmbeddedSequenceData k' Y' hOrthPrime}

private theorem hom_apply_eq_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem residue_eval_comp_drop (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.stageMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.blowupSequence.dropUnit hσ =
      S'.stepMap3 j ≫ F.stageMap j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.reindexSuccLe j hj
  have key : S.blowupSequence.dropUnit hσ' ≫ S.stepMap3 (F.reindex j) = S.blowupSequence.dropUnit hσ := by
    rw [show S.stepMap3 (F.reindex j) = S.blowupSequence.dropUnit (Nat.le_succ (F.reindex j)) from
        S.blowupSequence.step_eq_transition _, S.blowupSequence.transition_comp]
  have hw := (F.stepCompat2 j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem strict_map_comp_drop (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.strictMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.strictTransition hσ =
      S'.strictStep j ≫ F.strictMap j (le_of_lt hj) := by
  have : Mono (S.strictInclusion (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.strictInclusion (F.reindex j))]
  have e1 : (F.strictMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.strictTransition hσ) ≫
        S.strictInclusion (F.reindex j)
      = S'.strictInclusion (j + 1) ≫ (S'.stepMap3 j ≫ F.stageMap j (le_of_lt hj)) := by
    rw [Category.assoc, S.strictCompose_inclusion, ← Category.assoc, F.strict_map_comp_inclusion,
      Category.assoc, F.residue_eval_comp_drop j hj hσ]
  have e2 : (S'.strictStep j ≫ F.strictMap j (le_of_lt hj)) ≫ S.strictInclusion (F.reindex j)
      = S'.strictInclusion (j + 1) ≫ (S'.stepMap3 j ≫ F.stageMap j (le_of_lt hj)) := by
    rw [Category.assoc, F.strict_map_comp_inclusion, ← Category.assoc, S'.strictStep_comm, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem inr_comp_total_stage_map (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3) :
    (coprod.inr : S'.droppedAccum j ⟶ S'.totalStage j) ≫ F.totalStageMap j hj =
      F.droppedAccumMap j hj ≫
        (coprod.inr : S.droppedAccum (F.reindex j) ⟶ S.totalStage (F.reindex j)) := by
  simp [EmbeddedSequenceBaseChange.totalStageMap]

private theorem total_step_comp_stage_map (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.totalStep j ≫ F.totalStageMap j (le_of_lt hj) =
      F.totalStageMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalCompose hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.strictSubscheme (j + 1) ⟶ S'.totalStage (j + 1)) ≫
          (S'.totalStep j ≫ F.totalStageMap j (le_of_lt hj))
        = S'.strictStep j ≫ F.strictMap j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.inl_totalStep, Category.assoc, F.coprod_inl_totalStageMap]
    have e2 : (coprod.inl : S'.strictSubscheme (j + 1) ⟶ S'.totalStage (j + 1)) ≫
          (F.totalStageMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalCompose hσ)
        = S'.strictStep j ≫ F.strictMap j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.coprod_inl_totalStageMap, Category.assoc, S.inl_totalCompose,
        ← Category.assoc, F.strict_map_comp_drop j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.accum_hom_ext (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.droppedToAccum_inr_totalStageMap (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.droppedToAccum_inr_totalStageMap j (le_of_lt hj) s hlt
      have h2 := S.droppedToAccum_accumCompose (F.reindex_lt_of_lt hlt (le_of_lt hj)) hσ
      have h3 := S.accumCompose_inr_totalCompose hσ
      have hStepEq := S'.accumInl_totalStep_assoc j (F.totalStageMap j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.droppedToAccum_succ s j hlt]
      simp only [Category.assoc]
      rw [hStepEq, h4, h3]
    · subst heq
      have h1 := F.droppedToAccum_inr_totalStageMap (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.droppedToAccum_totalCompose hσ (le_refl (F.reindex s))
          (F.reindexSuccLe s hj), S.strictCompose_refl]
      rw [S'.droppedToAccum_self s]
      simp only [Category.id_comp]
      rw [S'.accumInr_totalStep_assoc s (F.totalStageMap s (le_of_lt hj)),
        F.coprod_inl_totalStageMap, F.dropped_map_comp_inclusion_assoc2 s hj coprod.inl]

private theorem total_center_eq_comap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.length3) :
    S'.totalCenter i = (S.totalCenter (F.reindex i)).comap (F.totalStageMap i hi.le) := by
  apply SchemeGeometry.coprod_ideal_ext
  · have l1 : (S'.totalCenter i).comap
        (coprod.inl : S'.strictSubscheme i ⟶ S'.totalStage i) = S'.closureCenterIdeal i := by
      rw [S'.totalCenter_eq, SchemeGeometry.comp_inl_ker_comap_inl,
        Scheme.IdealSheafData.ker_subschemeι]
    have hComapInl : (S.totalCenter (F.reindex i)).comap
        (coprod.inl : S.strictSubscheme (F.reindex i) ⟶ S.totalStage (F.reindex i))
        = S.closureCenterIdeal (F.reindex i) := by
      rw [S.totalCenter_eq, SchemeGeometry.comp_inl_ker_comap_inl,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.coprod_inl_totalStageMap,
      Scheme.IdealSheafData.comap_comp, hComapInl, ← F.closure_center_ideal_eq_comap i hi]
  · have r1 : (S'.totalCenter i).comap
        (coprod.inr : S'.droppedAccum i ⟶ S'.totalStage i) = ⊤ := by
      rw [S'.totalCenter_eq]
      exact SchemeGeometry.comp_inl_ker_comap_inr_eq_top _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.inr_comp_total_stage_map,
      Scheme.IdealSheafData.comap_comp, S.totalCenter_eq,
      SchemeGeometry.comp_inl_ker_comap_inr_eq_top]
    simp

private theorem skipped_center_comap_eq_top2 (F : EmbeddedSequenceBaseChange S S') (h : S.totalStepsAreBlowups) (i : ℕ)
    (hi : i < S.length3) (hReindexAvoid : ∀ j, j < S'.length3 → F.reindex j ≠ i) :
    ((S.inducedSequence h).center i).comap (pullback.snd F.baseMap8 ((S.inducedSequence h).structureMap2 i)) = ⊤ := by
  rw [SchemeGeometry.EmbeddedSequenceData.inducedSequence_center]
  apply SchemeGeometry.comap_eq_top_of_avoids_support
  intro x hx
  rw [S.totalCenter_eq] at hx
  have hmem : (pullback.snd F.baseMap8 ((S.inducedSequence h).structureMap2 i)) x ∈
      closure (Set.range
        (⇑((S.closureCenterIdeal i).subschemeι ≫
          (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.closureCenterIdeal i).subschemeι ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)))
      ⊆ (⇑(coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) ''
        (↑(S.closureCenterIdeal i).support : Set (S.strictSubscheme i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.closureCenterIdeal i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)
  have hSupportClosed2 : IsClosed (↑(S.closureCenterIdeal i).support : Set (S.strictSubscheme i)) :=
    (S.closureCenterIdeal i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) ''
      (↑(S.closureCenterIdeal i).support : Set (S.strictSubscheme i))) :=
    hce.isClosedMap _ hSupportClosed2
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have hMemCenter : (S.strictInclusion i) a ∈ (↑(S.centerAt2 i).support : Set (S.stageScheme i)) :=
    S.closureCenter_support_subset i ha
  set b := (pullback.fst F.baseMap8 ((S.inducedSequence h).structureMap2 i)) x with hb
  have hPullbackApply := hom_apply_eq_of_eq (pullback.condition (f := F.baseMap8)
    (g := (S.inducedSequence h).structureMap2 i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hPullbackApply
  have hStructInl : ((S.inducedSequence h).structureMap2 i) ((coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) a)
      = (S.strictToY i) a :=
    hom_apply_eq_of_eq (SchemeGeometry.inl_inducedMap S h i) a
  have hCommApply := hom_apply_eq_of_eq F.pullbackSquare.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hCommApply
  have hae := hom_apply_eq_of_eq (S.strictToY_emb i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have hBaseEq : F.baseMap2 (S'.emb b) = (S.blowupSequence.structureMap2 i) ((S.strictInclusion i) a) := by
    rw [← hCommApply, ← hae, ← hStructInl, hax, ← hPullbackApply]
  obtain ⟨z, hzFst, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.strictInclusion i) a) hBaseEq
  have hcs := F.centerCompat i hi (fun j hj => hReindexAvoid j hj)
    (pullback F.baseMap2 (S.blowupSequence.structureMap2 i))
    (pullback.snd F.baseMap2 (S.blowupSequence.structureMap2 i))
    (pullback.fst F.baseMap2 (S.blowupSequence.structureMap2 i))
    ((IsPullback.of_hasPullback F.baseMap2 (S.blowupSequence.structureMap2 i)).flip)
  have hSndMem : (pullback.snd F.baseMap2 (S.blowupSequence.structureMap2 i)) z ∈
      (S.centerAt2 i).support := by
    rw [hz2]; exact hMemCenter
  have hz : z ∈ ((S.centerAt2 i).comap
      (pullback.snd F.baseMap2 (S.blowupSequence.structureMap2 i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hSndMem
  rw [hcs] at hz
  simp at hz
  exact hz

private def inducedStagePullbackIso (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.inducedSequence h').length) :
    (S'.inducedSequence h').obj2 i ≅ pullback F.baseMap8 ((S.inducedSequence h).structureMap2 (F.reindex i)) :=
  ((F.isPullback_totalStageMap h h' i
    (by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi)).flip).isoPullback

private theorem induced_stage_iso_hom_fst (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.inducedSequence h').length) :
    (F.inducedStagePullbackIso h h' i hi).hom ≫ pullback.fst F.baseMap8 ((S.inducedSequence h).structureMap2 (F.reindex i))
      = (S'.inducedSequence h').structureMap2 i :=
  IsPullback.isoPullback_hom_fst _

private theorem induced_stage_iso_hom_snd (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.inducedSequence h').length) :
    (F.inducedStagePullbackIso h h' i hi).hom ≫ pullback.snd F.baseMap8 ((S.inducedSequence h).structureMap2 (F.reindex i))
      = F.totalStageMap i (by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem induced_sequence_base_change (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups) :
    IsReindexedSequencePullback F.baseMap8 (S'.inducedSequence h') (S.inducedSequence h) := by
  refine ⟨F.reindex, fun i hi => F.inducedStagePullbackIso h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi ⊢
    exact F.reindexBound i hi
  · intro i j hj hij
    rw [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hj
    exact F.reindex_strict_mono hij hj
  · rw [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length, SchemeGeometry.EmbeddedSequenceData.inducedSequence_length]
    exact F.reindexEnd
  · intro i hi hns
    have hi' : i < S.length3 := by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi
    have hReindexAvoid : ∀ j, j < S'.length3 → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length], he⟩
    rintro ⟨x, hx⟩
    rw [F.skipped_center_comap_eq_top2 h i hi' hReindexAvoid] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.induced_stage_iso_hom_fst h h' i hi
  · intro i hi hr
    have hi' : i < S'.length3 := by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.induced_stage_iso_hom_fst, Category.assoc,
        BlowupSequence2.pullback_transition_fst, F.induced_stage_iso_hom_fst,
        BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp_structure_map]
    · rw [Category.assoc, F.induced_stage_iso_hom_snd, Category.assoc,
        BlowupSequence2.pullback_transition_snd, ← Category.assoc, F.induced_stage_iso_hom_snd,
        SchemeGeometry.inducedSequence_step, SchemeGeometry.inducedSequence_compose]
      exact F.total_step_comp_stage_map i hi' hr
  · intro i hi
    have hi' : i < S'.length3 := by rwa [SchemeGeometry.EmbeddedSequenceData.inducedSequence_length] at hi
    rw [F.induced_stage_iso_hom_snd, SchemeGeometry.EmbeddedSequenceData.inducedSequence_center, SchemeGeometry.EmbeddedSequenceData.inducedSequence_center]
    exact F.total_center_eq_comap i hi'

theorem normalized_induced_sequence_compat (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups) :
    isPullbackAfterOmittingEmptyCenters F.baseMap8 (S'.inducedSequenceNormalized h') (S.inducedSequenceNormalized h) :=
  (F.induced_sequence_base_change h h').trim_unit_centers

end EmbeddedSequenceBaseChange

end SchemeGeometry

end
