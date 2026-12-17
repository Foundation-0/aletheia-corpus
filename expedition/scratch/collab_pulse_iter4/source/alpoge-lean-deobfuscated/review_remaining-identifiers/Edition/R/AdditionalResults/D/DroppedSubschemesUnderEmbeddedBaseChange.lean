/- Reading edition
Shows that dropped subschemes form pullback squares under embedded sequence base change
for reduced schemes, identifies the retained opens and proves emptiness over skipped
stages.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.F.FlatPullbackOfComponentVanishingIdeals
import R.AdditionalResults.I.IrreducibleComponentPreimagesUnderFlatMaps
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

private theorem exists_subscheme_comap_pullback2 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have hKerEq : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, huComp⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hKerEq.ge, IsClosedImmersion.lift_fac _ _ hKerEq.ge⟩
  obtain ⟨v, hvComp⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hKerEq.le, IsClosedImmersion.lift_fac _ _ hKerEq.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, hvComp, huComp, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, huComp, hvComp, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, huComp]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) huComp rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {hOrthPrime : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType hOrthPrime]

namespace EmbeddedSequenceData

theorem strict_subscheme_noetherian_space3 (S : EmbeddedSequenceData k Y hDimY) (i : ℕ) (hi : i ≤ S.length3) :
    TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) := by
  have : AlgebraicGeometry.IsNoetherian (S.stageScheme i) := S.isNoetherian_level i hi
  exact S.noetherianSpace_strictSubscheme i inferInstance

theorem strict_subscheme_reduced (S : EmbeddedSequenceData k Y hDimY) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.length3) : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
  S.isReduced_strictSubscheme (fun j hj => S.isNoetherian_level j hj) i hi

end EmbeddedSequenceData

namespace EmbeddedSequenceBaseChange

variable {S : EmbeddedSequenceData k Y hDimY} {S' : EmbeddedSequenceData k' Y' hOrthPrime}

theorem strict_mem_center_iff (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3)
    (y : ↥(S'.strictSubscheme j)) :
    (S'.strictInclusion j) y ∈ (↑(S'.centerAt2 j).support : Set ↥(S'.stageScheme j)) ↔
      (S.strictInclusion (F.reindex j)) ((F.strictMap j hj.le) y) ∈
        (↑(S.centerAt2 (F.reindex j)).support : Set ↥(S.stageScheme (F.reindex j))) := by
  have hcomp : (S.strictInclusion (F.reindex j)) ((F.strictMap j hj.le) y)
      = (F.stageMap j hj.le) ((S'.strictInclusion j) y) :=
    congrArg (fun f : S'.strictSubscheme j ⟶ S.stageScheme (F.reindex j) => f y)
      (F.strict_map_comp_inclusion j hj.le)
  rw [F.center_eq j hj, SchemeGeometry.support_comap_eq_preimage2, Set.mem_preimage, hcomp]

theorem components_in_center_union_preimage (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3) :
    S'.componentsInCenterUnion j =
      (fun x : ↥(S'.strictSubscheme j) => (F.strictMap j hj.le) x) ⁻¹'
        S.componentsInCenterUnion (F.reindex j) := by
  have := F.flat_strict_map j hj.le
  have hFProp := F.strict_mem_center_iff j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.strictSubscheme (F.reindex j)) => (S.strictInclusion (F.reindex j)) z) ⁻¹'
        (↑(S.centerAt2 (F.reindex j)).support : Set ↥(S.stageScheme (F.reindex j)))) := by
    rw [← SchemeGeometry.support_comap_eq_preimage2]
    exact ((S.centerAt2 (F.reindex j)).comap (S.strictInclusion (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.componentsInCenterUnion_eq j, S.componentsInCenterUnion_eq (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', hxNotMem⟩
    rw [S'.mem_componentsInCenter] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.strictSubscheme j) => (F.strictMap j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.mem_componentsInCenter]
      refine ⟨SchemeGeometry.closure_image_component_of_flat _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (hFProp y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, hxNotMem, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.mem_componentsInCenter] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', hCMem, hxNotMem, hxMemC⟩ :=
      (SchemeGeometry.mem_component_iff_of_flat (F.strictMap j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, hxNotMem⟩
    rw [S'.mem_componentsInCenter]
    refine ⟨hCMem, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (hFProp y).2 ?_
    have hgy : (F.strictMap j hj.le) y ∈ C := by
      rw [← hxMemC]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem dropped_closed_eq_preimage (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3) :
    (↑(S'.droppedClosed j) : Set ↥(S'.strictSubscheme j)) =
      (fun x : ↥(S'.strictSubscheme j) => (F.strictMap j hj.le) x) ⁻¹'
        (↑(S.droppedClosed (F.reindex j)) : Set ↥(S.strictSubscheme (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.strictSubscheme j) :=
    S'.strict_subscheme_noetherian_space3 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme (F.reindex j)) :=
    S.strict_subscheme_noetherian_space3 (F.reindex j) (F.reindex_le_length hj.le)
  rw [S'.droppedClosed_eq_union j, S.droppedClosed_eq_union (F.reindex j), F.components_in_center_union_preimage j hj]

theorem dropped_ideal_eq_comap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    S'.droppedIdeal j = (S.droppedIdeal (F.reindex j)).comap (F.strictMap j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.strictSubscheme j) :=
    S'.strict_subscheme_noetherian_space3 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme (F.reindex j)) :=
    S.strict_subscheme_noetherian_space3 (F.reindex j) (F.reindex_le_length hj.le)
  have := S'.strict_subscheme_reduced j hj.le
  have := S.strict_subscheme_reduced (F.reindex j) (F.reindex_le_length hj.le)
  have := F.flat_strict_map j hj.le
  have hS : S.componentsInCenter (F.reindex j) ⊆
      irreducibleComponents ↥(S.strictSubscheme (F.reindex j)) :=
    fun C hC => ((S.mem_componentsInCenter (F.reindex j) C).1 hC).1
  have hImageEq : (↑(S.droppedClosed (F.reindex j)) : Set ↥(S.strictSubscheme (F.reindex j)))
      = ⋃₀ S.componentsInCenter (F.reindex j) := by
    rw [S.droppedClosed_eq_union (F.reindex j)]
    exact S.componentsInCenterUnion_eq (F.reindex j)
  have hZ' : (↑(S'.droppedClosed j) : Set ↥(S'.strictSubscheme j))
      = ⇑(F.strictMap j hj.le).base ⁻¹' (⋃₀ S.componentsInCenter (F.reindex j)) := by
    have h := F.dropped_closed_eq_preimage j hj
    rw [S.droppedClosed_eq_union (F.reindex j), S.componentsInCenterUnion_eq (F.reindex j)] at h
    exact h
  rw [S'.droppedIdeal_eq j, S.droppedIdeal_eq (F.reindex j)]
  exact (comap_vanishing_ideal_components (F.strictMap j hj.le)
    (S := S.componentsInCenter (F.reindex j)) (Z := S.droppedClosed (F.reindex j))
    (Z' := S'.droppedClosed j) hS hImageEq hZ').symm

theorem exists_dropped_map_pullback (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    ∃ g : S'.droppedSubscheme j ⟶ S.droppedSubscheme (F.reindex j),
      g ≫ S.droppedInclusion (F.reindex j) = S'.droppedInclusion j ≫ F.strictMap j hj.le ∧
        IsPullback g (S'.droppedInclusion j) (S.droppedInclusion (F.reindex j)) (F.strictMap j hj.le) := by
  have key : ∀ J : (S'.strictSubscheme j).IdealSheafData,
      J = (S.droppedIdeal (F.reindex j)).comap (F.strictMap j hj.le) →
      ∃ g : J.subscheme ⟶ (S.droppedIdeal (F.reindex j)).subscheme,
        g ≫ (S.droppedIdeal (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.strictMap j hj.le ∧
          IsPullback g J.subschemeι (S.droppedIdeal (F.reindex j)).subschemeι
            (F.strictMap j hj.le) := by
    rintro J rfl
    exact exists_subscheme_comap_pullback2 _ _
  exact key (S'.droppedIdeal j) (F.dropped_ideal_eq_comap j hj)

def droppedMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    S'.droppedSubscheme j ⟶ S.droppedSubscheme (F.reindex j) :=
  (F.exists_dropped_map_pullback j hj).choose

theorem dropped_map_comp_inclusion (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    F.droppedMap j hj ≫ S.droppedInclusion (F.reindex j) =
      S'.droppedInclusion j ≫ F.strictMap j hj.le :=
  (F.exists_dropped_map_pullback j hj).choose_spec.1

theorem dropped_map_comp_inclusion_assoc2 (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) {Z : Scheme.{u}}
    (h : S.strictSubscheme (F.reindex j) ⟶ Z) :
    F.droppedMap j hj ≫ S.droppedInclusion (F.reindex j) ≫ h =
      S'.droppedInclusion j ≫ F.strictMap j hj.le ≫ h := by
  rw [← Category.assoc, F.dropped_map_comp_inclusion j hj, Category.assoc]

theorem dropped_map_is_pullback (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    IsPullback (F.droppedMap j hj) (S'.droppedInclusion j) (S.droppedInclusion (F.reindex j))
      (F.strictMap j hj.le) :=
  (F.exists_dropped_map_pullback j hj).choose_spec.2

theorem kept_open_eq_preimage (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3) :
    S'.keptOpen j = (F.strictMap j hj.le) ⁻¹ᵁ (S.keptOpen (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.keptOpen j) : Set ↥(S'.strictSubscheme j))
      = (↑(S'.droppedClosed j) : Set ↥(S'.strictSubscheme j))ᶜ := S'.coe_keptOpen j
  have h2 : (↑((F.strictMap j hj.le) ⁻¹ᵁ (S.keptOpen (F.reindex j)))
        : Set ↥(S'.strictSubscheme j))
      = (fun x : ↥(S'.strictSubscheme j) => (F.strictMap j hj.le) x) ⁻¹'
        (↑(S.keptOpen (F.reindex j)) : Set ↥(S.strictSubscheme (F.reindex j))) := rfl
  rw [h1, h2, S.coe_keptOpen (F.reindex j), Set.preimage_compl,
    F.dropped_closed_eq_preimage j hj]

theorem is_empty_over_skipped_dropped_stage (F : EmbeddedSequenceBaseChange S S') (s : ℕ) (hs : s < S.length3)
    (hReindexAvoid : ∀ j, j < S'.length3 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.droppedSubscheme s) (p : P ⟶ S'.ambient2)
    (hcomm : q ≫ S.droppedInclusion s ≫ S.strictInclusion s ≫ S.blowupSequence.structureMap2 s = p ≫ F.baseMap2) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme s) :=
    S.strict_subscheme_noetherian_space3 s hs.le
  constructor
  intro x
  have hCompEq : (q ≫ S.droppedInclusion s ≫ S.strictInclusion s) ≫ S.blowupSequence.structureMap2 s = p ≫ F.baseMap2 := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.blowupSequence.structureMap2 s) F.baseMap2
  have hcomap := F.centerCompat s hs hReindexAvoid
    (pullback (S.blowupSequence.structureMap2 s) F.baseMap2)
    (pullback.fst (S.blowupSequence.structureMap2 s) F.baseMap2)
    (pullback.snd (S.blowupSequence.structureMap2 s) F.baseMap2) hpb
  have hwf : hpb.lift _ _ hCompEq ≫ pullback.fst (S.blowupSequence.structureMap2 s) F.baseMap2
      = q ≫ S.droppedInclusion s ≫ S.strictInclusion s := hpb.lift_fst _ _ hCompEq
  have hFstApp : (pullback.fst (S.blowupSequence.structureMap2 s) F.baseMap2) ((hpb.lift _ _ hCompEq) x)
      = (S.strictInclusion s) ((S.droppedInclusion s) (q x)) :=
    congrArg (fun f : P ⟶ S.stageScheme s => f x) hwf
  have hfl : (S.droppedInclusion s) (q x) ∈ S.componentsInCenterUnion s := by
    have h1 : (S.droppedInclusion s) (q x) ∈ (↑(S.droppedIdeal s).support : Set ↥(S.strictSubscheme s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.droppedIdeal_eq s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.droppedClosed s)).le h1
    rw [S.droppedClosed_eq_union s] at h2
    exact h2
  have hmem : (S.strictInclusion s) ((S.droppedInclusion s) (q x)) ∈
      (↑(S.centerAt2 s).support : Set ↥(S.stageScheme s)) :=
    S.image_components_subset_center s ⟨_, hfl, rfl⟩
  have hLiftMem : (hpb.lift _ _ hCompEq) x ∈ (↑((S.centerAt2 s).comap
      (pullback.fst (S.blowupSequence.structureMap2 s) F.baseMap2)).support
        : Set ↥(pullback (S.blowupSequence.structureMap2 s) F.baseMap2)) := by
    rw [SchemeGeometry.support_comap_eq_preimage2, Set.mem_preimage, hFstApp]
    exact hmem
  rw [hcomap] at hLiftMem
  simp at hLiftMem

end EmbeddedSequenceBaseChange

end SchemeGeometry

end
