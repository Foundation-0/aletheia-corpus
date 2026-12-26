/- Reading edition
Defines reindexed flat base change for embedded blowup sequences and proves that strict
transforms form pullback squares with flat maps preserving smoothness when the base map is
smooth.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformAwayFromCenter
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.F.FlatPullbackSequenceStageSelection
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {hOrthPrime : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType hOrthPrime]

structure EmbeddedSequenceBaseChange (S : EmbeddedSequenceData k Y hDimY) (S' : EmbeddedSequenceData k' Y' hOrthPrime) where
  baseMap2 : S'.ambient2 ⟶ S.ambient2
  flat2 : AlgebraicGeometry.Flat baseMap2
  baseMap8 : Y' ⟶ Y
  pullbackSquare : IsPullback baseMap8 S'.emb S.emb baseMap2
  reindex : ℕ → ℕ
  stageMap : ∀ j : ℕ, j ≤ S'.length3 → (S'.stageScheme j ⟶ S.stageScheme (reindex j))
  reindexBound : ∀ j : ℕ, j < S'.length3 → reindex j < S.length3
  reindexSuccLe : ∀ j : ℕ, j < S'.length3 → reindex j < reindex (j + 1)
  reindexEnd : reindex S'.length3 = S.length3
  stagePullback : ∀ (j : ℕ) (hj : j ≤ S'.length3),
    IsPullback (stageMap j hj) (S'.blowupSequence.structureMap2 j)
      (S.blowupSequence.structureMap2 (reindex j)) baseMap2
  reindexCompat : ∀ (j : ℕ) (hj : j ≤ S'.length3) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.length3 → reindex j' ≠ m) →
    IsPullback (stageMap j hj ≫ S.blowupSequence.dropUnit hi) (S'.blowupSequence.structureMap2 j)
      (S.blowupSequence.structureMap2 i) baseMap2
  stepCompat2 : ∀ (j : ℕ) (hj : j < S'.length3) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (stageMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.blowupSequence.dropUnit hσ)
      (S'.stepMap3 j) (S.stepMap3 (reindex j)) (stageMap j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.length3),
    S'.centerAt2 j = (S.centerAt2 (reindex j)).comap (stageMap j (Nat.le_of_lt hj))
  centerCompat : ∀ i, i < S.length3 → (∀ j, j < S'.length3 → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.stageScheme i) (p : P ⟶ S'.ambient2),
      IsPullback q p (S.blowupSequence.structureMap2 i) baseMap2 → (S.centerAt2 i).comap q = ⊤

namespace EmbeddedSequenceBaseChange

variable {S : EmbeddedSequenceData k Y hDimY} {S' : EmbeddedSequenceData k' Y' hOrthPrime}

instance instFlatBaseMap (F : EmbeddedSequenceBaseChange S S') :
    AlgebraicGeometry.Flat F.baseMap2 := F.flat2

private theorem strict_mono_of_lt_succ_up_to
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem reindex_strict_mono (F : EmbeddedSequenceBaseChange S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.length3) :
    F.reindex i < F.reindex j :=
  strict_mono_of_lt_succ_up_to (σ := F.reindex) (N := S'.length3)
    F.reindexSuccLe j hj i hij

theorem reindex_le_length (F : EmbeddedSequenceBaseChange S S') {j : ℕ} (hj : j ≤ S'.length3) :
    F.reindex j ≤ S.length3 := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.reindexEnd
  · exact le_of_lt (F.reindexBound j h)

theorem flat_stage_map (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    AlgebraicGeometry.Flat (F.stageMap j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.stagePullback j hj).flip F.flat2

theorem smooth_stage_map (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.Smooth F.baseMap2]
    (j : ℕ) (hj : j ≤ S'.length3) :
    AlgebraicGeometry.Smooth (F.stageMap j hj) := by
  have hsq : IsPullback (F.stageMap j hj) (S'.blowupSequence.structureMap2 j)
      (S.blowupSequence.structureMap2 (F.reindex j)) F.baseMap2 := F.stagePullback j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem reindex_ne_of_lt_first (F : EmbeddedSequenceBaseChange S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.length3) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.reindex_strict_mono h0 (le_of_lt hj))
  omega

theorem reindex_ne_of_between (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.length3) :
    F.reindex j' ≠ m := by
  intro hjLe
  rcases Nat.lt_or_ge j' (j + 1) with hlt | hjLe9
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.reindex_strict_mono h (le_of_lt hj))
      · have hJEq : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst hJEq
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le hjLe9 with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.reindex_strict_mono h (le_of_lt hj'))
    omega

private theorem strict_ideal_comap_across_skipped_steps (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.length3 → F.reindex j' ≠ m) →
      (S.strictIdeal i).comap (F.stageMap j hj ≫ S.blowupSequence.dropUnit hi)
        = (S.strictIdeal (F.reindex j)).comap (F.stageMap j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have hIEq : i = F.reindex j := by omega
      subst hIEq
      rw [S.blowupSequence.transition_refl hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum hReindexAvoid
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.length3 := F.reindex_le_length hj
      have hiS : i + 1 ≤ S.length3 := le_trans hi1 hlen
      have := S.isNoetherian_level (i + 1) hiS
      have hInd8 := ih (i + 1) hi1 (by omega)
        (fun m hm hmBound j' hj' => hReindexAvoid m (by omega) hmBound j' hj')
      have hDropUnitComp : S.blowupSequence.dropUnit hi1 ≫ S.stepMap3 i = S.blowupSequence.dropUnit hi := by
        have h := S.blowupSequence.transition_comp (Nat.le_succ i) hi1
        rw [← S.blowupSequence.step_eq_transition] at h
        exact h
      have htop : (S.centerAt2 i).comap (F.stageMap j hj ≫ S.blowupSequence.dropUnit hi) = ⊤ :=
        F.centerCompat i (by omega) (fun j' hj' => hReindexAvoid i le_rfl (by omega) j' hj')
          (S'.stageScheme j) (F.stageMap j hj ≫ S.blowupSequence.dropUnit hi)
          (S'.blowupSequence.structureMap2 j) (F.reindexCompat j hj i hi hReindexAvoid)
      have hg : ((S.centerAt2 i).comap (S.stepMap3 i)).comap
          (F.stageMap j hj ≫ S.blowupSequence.dropUnit hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, hDropUnitComp]
        exact htop
      have hst := comap_strict_transform_of_center_top (S.stepMap3 i)
        (S.centerAt2 i) (S.strictIdeal i) (F.stageMap j hj ≫ S.blowupSequence.dropUnit hi1) hg
      rw [← hInd8, S.strictIdeal_succ i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        hDropUnitComp]

theorem strict_ideal_eq_comap (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    S'.strictIdeal j = (S.strictIdeal (F.reindex j)).comap (F.stageMap j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have hReindexAvoid : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.length3 → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.reindex_ne_of_lt_first m hm j' hj'
      have hFactorEq19 := strict_ideal_comap_across_skipped_steps F 0 hj (F.reindex 0) 0 h0 (by omega) hReindexAvoid
      have hPullback : IsPullback (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0)
          (S'.blowupSequence.structureMap2 0) (S.blowupSequence.structureMap2 0) F.baseMap2 :=
        F.reindexCompat 0 hj 0 h0 hReindexAvoid
      have hcomm : S'.blowupSequence.isoZero.inv ≫ (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0)
          = F.baseMap2 ≫ S.blowupSequence.isoZero.inv := by
        have h1 := hPullback.w
        rw [S.blowupSequence.stage_map_zero, S'.blowupSequence.stage_map_zero] at h1
        have h2 : (S'.blowupSequence.isoZero.inv ≫ (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0)) ≫
            S.blowupSequence.isoZero.hom
            = (F.baseMap2 ≫ S.blowupSequence.isoZero.inv) ≫ S.blowupSequence.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.blowupSequence.isoZero.hom).mp h2
      have hD : IsPullback F.baseMap2 S'.blowupSequence.isoZero.inv S.blowupSequence.isoZero.inv
          (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.baseMap8 (S'.emb ≫ S'.blowupSequence.isoZero.inv)
          (S.emb ≫ S.blowupSequence.isoZero.inv) (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0) :=
        F.pullbackSquare.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowupSequence.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.blowupSequence.isoZero.inv) :=
        quasi_compact_of_pullback hC
      have : AlgebraicGeometry.Flat (F.stageMap 0 hj ≫ S.blowupSequence.dropUnit h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) hPullback.flip inferInstance
      rw [← hFactorEq19, S'.strictIdeal_zero, S.strictIdeal_zero]
      exact ker_eq_comap_of_flat_pullback hC
  | succ n ih =>
      intro hj
      have hn : n < S'.length3 := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.length3 := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindexSuccLe n hn
      have hlen : F.reindex (n + 1) ≤ S.length3 := F.reindex_le_length hj
      have hInd8 := ih hnle
      have hCenterEq : S'.centerAt2 n
          = (S.centerAt2 (F.reindex n)).comap (F.stageMap n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.stageMap n hnle) := F.flat_stage_map n hnle
      have := S.isNoetherian_level (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.isNoetherian_level (n + 1) hj
      have hst := strictTransform_comap_flat
        (S.stepMap3 (F.reindex n)) (F.stageMap n hnle) (S'.stepMap3 n)
        (F.stageMap (n + 1) hj ≫ S.blowupSequence.dropUnit hσ)
        (F.stepCompat2 n hn hσ) (S.centerAt2 (F.reindex n))
        (S.strictIdeal (F.reindex n))
        (S.blowupSequence.step_center_spec (F.reindex n) (F.reindexBound n hn))
      have hSkipped : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.length3 → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.reindex_ne_of_between n hn m (by omega) h2 j' hj'
      have hFactorEq19 := strict_ideal_comap_across_skipped_steps F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) hSkipped
      rw [← hFactorEq19, S.strictIdeal_succ (F.reindex n), hst, ← hInd8, ← hCenterEq]
      exact S'.strictIdeal_succ n

private theorem iso_of_mutual_factorization
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem kernel_subscheme_iso_of_closed
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have hKerSubscheme : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq hKerSubscheme.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq hKerSubscheme
  exact iso_of_mutual_factorization g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem exists_pullback_of_ker_eq
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (hIndexJ : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst hIndexJ
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := kernel_subscheme_iso_of_closed (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem exists_strict_subscheme_pullback (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    ∃ g : S'.strictSubscheme j ⟶ S.strictSubscheme (F.reindex j),
      g ≫ S.strictInclusion (F.reindex j) = S'.strictInclusion j ≫ F.stageMap j hj ∧
        IsPullback g (S'.strictInclusion j) (S.strictInclusion (F.reindex j)) (F.stageMap j hj) := by
  have hIndexJ : S'.strictIdeal j
      = Scheme.Hom.ker (pullback.fst (F.stageMap j hj)
          (S.strictIdeal (F.reindex j)).subschemeι) := F.strict_ideal_eq_comap j hj
  exact exists_pullback_of_ker_eq (F.stageMap j hj)
    (S.strictIdeal (F.reindex j)) (S'.strictIdeal j) hIndexJ

def strictMap (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    S'.strictSubscheme j ⟶ S.strictSubscheme (F.reindex j) :=
  (F.exists_strict_subscheme_pullback j hj).choose

theorem strict_map_comp_inclusion (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    F.strictMap j hj ≫ S.strictInclusion (F.reindex j) = S'.strictInclusion j ≫ F.stageMap j hj :=
  (F.exists_strict_subscheme_pullback j hj).choose_spec.1

theorem strict_map_is_pullback (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    IsPullback (F.strictMap j hj) (S'.strictInclusion j) (S.strictInclusion (F.reindex j))
      (F.stageMap j hj) :=
  (F.exists_strict_subscheme_pullback j hj).choose_spec.2

theorem flat_strict_map (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    AlgebraicGeometry.Flat (F.strictMap j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.strict_map_is_pullback j hj).flip (F.flat_stage_map j hj)

theorem smooth_strict_map (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.Smooth F.baseMap2]
    (j : ℕ) (hj : j ≤ S'.length3) :
    AlgebraicGeometry.Smooth (F.strictMap j hj) := by
  have : AlgebraicGeometry.Smooth (F.stageMap j hj) := F.smooth_stage_map j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.strict_map_is_pullback j hj).flip inferInstance

end EmbeddedSequenceBaseChange

def ofBlowupSequencePullback (S : EmbeddedSequenceData k Y hDimY) (S' : EmbeddedSequenceData k' Y' hOrthPrime)
    (f : S'.ambient2 ⟶ S.ambient2) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : isPullbackAfterOmittingEmptyCenters f S'.blowupSequence S.blowupSequence) :
    EmbeddedSequenceBaseChange S S' where
  baseMap2 := f
  flat2 := inferInstance
  baseMap8 := b
  pullbackSquare := hb
  reindex := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose
  stageMap := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose
  reindexBound := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.1
  reindexSuccLe := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.1
  reindexEnd := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.1
  stagePullback := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.2.1
  reindexCompat := (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.2.2.1
  stepCompat2 :=
    (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  centerCompat :=
    (isPullbackAfterOmittingEmptyCenters.exists_stage_selection f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end SchemeGeometry

end
