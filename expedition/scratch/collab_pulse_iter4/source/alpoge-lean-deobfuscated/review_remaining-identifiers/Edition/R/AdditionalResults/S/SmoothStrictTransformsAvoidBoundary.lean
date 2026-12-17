/- Reading edition
Uses smoothness of component images and agreement of ideals along components to show that
strict transforms of smooth affine inputs avoid every boundary divisor throughout
principalization.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.V.VanishingIdealsAndLocalNormalCrossings
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IrreducibleComponentsDisjointness
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.S.SeparationOfComponentsInBlowupCenters
import R.AdditionalResults.C.CenterConditionPointSeparation
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.V.VanishingIdealCenterAxioms
import R.AdditionalResults.V.VanishingIdealRestrictionAndOrder
import R.AdditionalResults.V.VanishingIdealLocalAgreementLaws
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.P.PrincipalizationStageNormalCrossings
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SmoothSchemeComponentsDisjoint
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.P.PrincipalizationSupportAndStrictTransforms
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace IdentityPullback

def ambientStructureMap2 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) (t : ℕ) :
    (embeddingPrincipalization k Y hDimY D A).obj2 t ⟶ Spec (CommRingCat.of k) :=
  (embeddingPrincipalization k Y hDimY D A).stageStructureMap2 t

theorem ambient_structure_map_def (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) (t : ℕ) :
    ambientStructureMap2 k Y hDimY D A t = (embeddingPrincipalization k Y hDimY D A).stageStructureMap2 t :=
  rfl

theorem component_subset_center_union {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : EmbeddedSequenceData k Y hDimY) (t : ℕ)
    {C : Set ↥(S.strictSubscheme t)} (hC : C ∈ S.componentsInCenter t) :
    C ⊆ S.componentsInCenterUnion t := by
  rw [EmbeddedSequenceData.componentsInCenterUnion_eq]
  exact Set.subset_sUnion_of_mem hC

theorem closed_immersion_iso_of_ker_eq {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, hPsiComp⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, hPhiComp⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, hPhiComp, hPsiComp, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, hPsiComp, hPhiComp, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, hPsiComp⟩

theorem ker_pullback_open_immersion {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := SchemeGeometry.quasi_compact_of_pullback H
  exact SchemeGeometry.ker_eq_comap_of_flat_pullback H

private theorem smooth_of_iso_comp {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem smooth_comp_of_iso_over {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine smooth_of_iso_comp e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem ker_radical_of_reduced_source {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem ideal_not_contains_component {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : SchemeGeometry.ControlledBlowupSequence p I E) (hI : SchemeGeometry.SupportContainsNoComponent I) :
    ∀ i : ℕ, i ≤ s.toBlowupSequence2.length → SchemeGeometry.SupportContainsNoComponent (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toBlowupSequence2.isoZero.hom := by
      rw [s.boundary5, SchemeGeometry.BlowupSequence2.stage_map_zero]
    rw [h0]
    exact SchemeGeometry.support_avoids_components_comap_iso s.toBlowupSequence2.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toBlowupSequence2.length := hi
    have hIdealLe : (s.toBlowupSequence2.center i).comap (s.toBlowupSequence2.stepMap2 i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toBlowupSequence2.stepMap2 i) := by
      have h2 := s.idealStep i hi'
      rw [SchemeGeometry.exceptional_ideal_eq_comap] at h2
      rw [pow_one]
      exact h2
    exact SchemeGeometry.controlled_transform_avoids_components SchemeGeometry.divisor_support_avoids_components
      (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i)
      (s.toBlowupSequence2.step_center_spec i hi') 1 (s.ideal i) (s.ideal (i + 1)) hIdealLe
      (ih (Nat.le_of_succ_le hi))

theorem center_meeting_smooth_component_absurd {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (hStageHyp2 : SchemeGeometry.CenterCondition W p I 1 Mem Z)
    (T : Set ↥W) (hComponentClosed : IsClosed T) (hIrreducible3 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (hSmooth35 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, hComponentClosed⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (hAgree : ∀ z ∈ T, IdealsAgreeNear I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, hComponentClosed⟩ : TopologicalSpace.Closeds ↥W)) z)
    (hxSupport4 : x ∈ (Z.support : Set ↥W)) : False := by
  have hResult := vanishing_ideal_center_condition
    (hStageHyp2.comap_open_immersion (⊤ : W.Opens).ι)
  refine point_contradiction_of_open_separation vanishing_ideal_is_local vanishing_ideal_smooth_center_axioms p I Z 1 Mem
    ⟨T, ξ, x, hComponentClosed, hIrreducible3, hξ, hx⟩ ⊤ ?_ hResult hp rfl ?_ hcomp hxi hdisj ?_ hxSupport4
  · simp
  · rw [vanishing_ideal_assignment_apply]
    exact hSmooth35
  · intro z hz
    rw [vanishing_ideal_assignment_apply]
    exact hAgree z hz

private theorem smooth_strict_subscheme_zero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (S : EmbeddedSequenceData k Y hDimY) (hSmooth31 : AlgebraicGeometry.Smooth hDimY) :
    AlgebraicGeometry.Smooth (S.strictInclusion 0 ≫ S.levelStructureMap 0) := by
  have : AlgebraicGeometry.Smooth hDimY := hSmooth31
  have hKerEq : AlgebraicGeometry.Scheme.Hom.ker (S.strictInclusion 0)
      = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.blowupSequence.isoZero.inv) := by
    rw [EmbeddedSequenceData.strictInclusion_eq, Scheme.IdealSheafData.ker_subschemeι,
      EmbeddedSequenceData.strictIdeal_zero]
  obtain ⟨e, he⟩ :=
    closed_immersion_iso_of_ker_eq (S.strictInclusion 0) (S.emb ≫ S.blowupSequence.isoZero.inv) hKerEq
  have hIsoComp : S.blowupSequence.isoZero.inv ≫ S.levelStructureMap 0 = S.ambientStructureMap := by
    rw [EmbeddedSequenceData.levelStructureMap_eq, SchemeGeometry.BlowupSequence2.stage_map_zero,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have key : e.hom ≫ hDimY = S.strictInclusion 0 ≫ S.levelStructureMap 0 := by
    rw [← he]
    simp only [Category.assoc]
    rw [hIsoComp, S.compEq]
  rw [← key]
  infer_instance

private theorem smooth_strict_succ_of_avoids_center {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (S : EmbeddedSequenceData k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (i : ℕ) (hi' : i < S.length3)
    (ih' : AlgebraicGeometry.Smooth (S.strictInclusion i ≫ S.levelStructureMap i))
    (hClosed4 : ∀ y : ↥(S.strictSubscheme (i + 1)),
      (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base y) ∉
        ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) :
    AlgebraicGeometry.Smooth (S.strictInclusion (i + 1) ≫ S.levelStructureMap (i + 1)) := by
  have := ih'
  have hReduced : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
    EmbeddedSequenceData.isReduced_strictSubscheme S hN i (Nat.le_of_lt hi')
  have hReducedSucc : AlgebraicGeometry.IsReduced (S.strictSubscheme (i + 1)) :=
    EmbeddedSequenceData.isReduced_strictSubscheme S hN (i + 1) hi'
  set U : (S.stageScheme (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.stepMap3 i).base).obj (S.centerComplement i) with hMemU14
  have hSubset57 : (U : Set ↥(S.stageScheme (i + 1))) ⊆
      ⇑(S.stepMap3 i).base ⁻¹'
        ((S.centerComplement i : (S.stageScheme i).Opens) : Set ↥(S.stageScheme i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.stepMap3 i) :=
    EmbeddedSequenceData.open_immersion_step_off_center S i hi' U hSubset57
  have hRangeSub : Set.range ⇑(S.strictInclusion (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.mem_center_complement_iff i _).mpr (hClosed4 y)
  set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.strictInclusion (i + 1)) hRangeSub with hjDef
  have hj : j ≫ U.ι = S.strictInclusion (i + 1) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
    rw [hj]; infer_instance
  have : AlgebraicGeometry.IsClosedImmersion j :=
    AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
  have hbase : ∀ y : ↥(S.strictSubscheme (i + 1)),
      U.ι.base (j.base y) = (S.strictInclusion (i + 1)).base y := by
    intro y
    rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
  have hStepMem : ∀ y : ↥(S.strictSubscheme (i + 1)),
      (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base y)
        = (S.strictInclusion i).base ((S.strictStep i).base y) := by
    intro y
    have h : (S.strictStep i ≫ S.strictInclusion i).base y
        = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base y := by
      rw [S.strictStep_comm i]
    exact h.symm
  set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.stepMap3 i).base ⁻¹'
      (((S.strictIdeal i).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
        Set ↥(S.stageScheme i)) with hpre
  have hPreClosed : IsClosed pre := by
    rw [hpre]
    exact (S.strictIdeal i).support.2.preimage
      (U.ι ≫ S.stepMap3 i).base.hom.continuous
  have hIdealKer : S.strictIdeal i = AlgebraicGeometry.Scheme.Hom.ker (S.strictInclusion i) := by
    rw [EmbeddedSequenceData.strictInclusion_eq, Scheme.IdealSheafData.ker_subschemeι]
  have h1 : Scheme.IdealSheafData.vanishingIdeal
      ((S.strictIdeal i).support) = S.strictIdeal i := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, hIdealKer]
    exact ker_radical_of_reduced_source (S.strictInclusion i)
  have hComapEq : (S.strictIdeal i).comap (U.ι ≫ S.stepMap3 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
    calc (S.strictIdeal i).comap (U.ι ≫ S.stepMap3 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            ((S.strictIdeal i).support)).comap (U.ι ≫ S.stepMap3 i) := by rw [h1]
      _ = Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
          vanishing_ideal_comap_open_immersion (U.ι ≫ S.stepMap3 i) _ _ rfl
  have hRangeEq : Set.range ⇑j.base = pre := by
    rw [hpre]
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (U.ι ≫ S.stepMap3 i).base (j.base y)
          = (S.stepMap3 i).base (U.ι.base (j.base y)) from rfl, hbase y, hStepMem y,
        ← Scheme.IdealSheafData.range_subschemeι (S.strictIdeal i)]
      exact ⟨(S.strictStep i).base y, rfl⟩
    · intro hz
      have hzMemU : U.ι.base z ∈ ((U : (S.stageScheme (i + 1)).Opens) :
          Set ↥(S.stageScheme (i + 1))) := by
        rw [← Scheme.Opens.range_ι U]
        exact ⟨z, rfl⟩
      have hnc : (S.stepMap3 i).base (U.ι.base z) ∉
          (((S.centerAt2 i).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
            Set ↥(S.stageScheme i)) :=
        (S.mem_center_complement_iff i _).mp (hSubset57 hzMemU)
      have hStepMem2 : (S.stepMap3 i).base (U.ι.base z) ∈
          (((S.strictIdeal i).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
            Set ↥(S.stageScheme i)) := hz
      have hRangeClosure : Set.range ⇑(S.strictInclusion (i + 1)).base
          = closure (⇑(S.stepMap3 i).base ⁻¹'
              ((((S.strictIdeal i).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
                  Set ↥(S.stageScheme i)) \
                (((S.centerAt2 i).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
                  Set ↥(S.stageScheme i)))) :=
        EmbeddedSequenceData.strict_range_eq_closure_preimage S hN i hi'
      have hx : U.ι.base z ∈ Set.range ⇑(S.strictInclusion (i + 1)).base := by
        rw [hRangeClosure]
        exact subset_closure ⟨hStepMem2, hnc⟩
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      apply U.ι.isOpenEmbedding.injective
      rw [hbase w, hw]
  have hVanishRange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
        = pre := by
    rw [SchemeGeometry.range_subscheme_inclusion_eq_support,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  obtain ⟨e, he⟩ := SchemeGeometry.reduced_closed_iso_of_range_eq j
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
    (hRangeEq.trans hVanishRange.symm)
  have hCenterSmooth : AlgebraicGeometry.Smooth
      ((S.strictIdeal i).subschemeι ≫ S.levelStructureMap i) := by
    rw [← EmbeddedSequenceData.strictInclusion_eq]
    exact ih'
  have hAux3 := smooth_subscheme_comap_open
    (U.ι ≫ S.stepMap3 i) (S.strictIdeal i) (S.levelStructureMap i) hCenterSmooth
  rw [hComapEq] at hAux3
  have hMapComp : S.stepMap3 i ≫ S.levelStructureMap i = S.levelStructureMap (i + 1) := by
    rw [EmbeddedSequenceData.levelStructureMap_eq, EmbeddedSequenceData.levelStructureMap_eq, ← Category.assoc,
      ← SchemeGeometry.BlowupSequence2.stage_map_succ]
  have hgoal : S.strictInclusion (i + 1) ≫ S.levelStructureMap (i + 1)
      = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hPreClosed⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
          ≫ ((U.ι ≫ S.stepMap3 i) ≫ S.levelStructureMap i)) := by
    rw [← hj, ← hMapComp, ← he]
    simp only [Category.assoc]
  rw [hgoal]
  have := hAux3
  infer_instance

private theorem ideal_agrees_on_strict_components
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (hClosedCmp : ∀ C₁ C₂ : Set ↥((D.toEmbeddedData A).strictSubscheme 0),
      C₁ ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) →
      C₂ ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.toEmbeddedData A).strictSubscheme s),
        (D.toEmbeddedData A).AvoidsCenters s (((D.toEmbeddedData A).strictInclusion s).base y)) →
      t ≤ (D.toEmbeddedData A).length3 →
      ∀ C : Set ↥((D.toEmbeddedData A).strictSubscheme t),
        C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme t) →
        ∀ hClosed29 : IsClosed (⇑((D.toEmbeddedData A).strictInclusion t).base '' C),
        ∀ x : ↥((D.toEmbeddedData A).stageScheme t),
          x ∈ ⇑((D.toEmbeddedData A).strictInclusion t).base '' C →
          IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.toEmbeddedData A).strictInclusion t).base '' C, hClosed29⟩ :
                TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ _ C hC hClosed29 x hx
    classical
    have hNoetherianStage : TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedData A).strictSubscheme 0) :=
      (D.toEmbeddedData A).strict_subscheme_noetherian_space (embedded_models_noetherian D A) 0
        (Nat.zero_le _)
    have hClosedEmbed := (D.toEmbeddedData A).strict_inclusion_closed_embedding 0
    have hRangeClosed : IsClosed (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base) := hClosedEmbed.isClosed_range
    have hAux2 := initial_ideal_eq_vanishing_ideal D A hRangeClosed
    obtain ⟨errorSet, hSetEq⟩ : ∃ B : Set ↥((D.toEmbeddedData A).stageScheme 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) \ {C}),
          ⇑((D.toEmbeddedData A).strictInclusion 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have hErrClosed : IsClosed errorSet := by
      rw [hSetEq]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        hClosedEmbed.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ errorSetᶜ := by
      intro hmem
      rw [hSetEq] at hmem
      obtain ⟨C'', hCMem, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, hzMem2, hz⟩ := hxim
      obtain ⟨w, hwClosure, hw⟩ := hx
      have hzw : z = w := hClosedEmbed.injective (hz.trans hw.symm)
      rw [hzw] at hzMem2
      have hNonzero : C'' ≠ C := fun h => hCMem.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (hClosedCmp C'' C hCMem.1 hC hNonzero) hzMem2 hwClosure
    have hInterEq : (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base) ∩ errorSetᶜ
        = (⇑((D.toEmbeddedData A).strictInclusion 0).base '' C) ∩ errorSetᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [hSetEq]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, hwClosure, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [hAux2]
    exact vanishing_ideals_agree_near _ _ ⟨errorSetᶜ, hErrClosed.isOpen_compl⟩ _ hxU hInterEq
  | succ i ih =>
    intro hClosed4 hi C hC hClosed29 x hx
    classical
    have hN := embedded_models_noetherian D A
    have hi' : i < (D.toEmbeddedData A).length3 := Nat.lt_of_succ_le hi
    have hilt : i < (embeddingPrincipalization k Y hDimY D A).length := hi'
    obtain ⟨η, hGeneric⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', hCPrimeComponent, hClosureEq3, _⟩ :=
      (D.toEmbeddedData A).strict_step_generic_point_image hN i hi' C hC η hGeneric
    have hImageClosed : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C') :=
      ((D.toEmbeddedData A).strict_inclusion_closed_embedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hCPrimeComponent)
    obtain ⟨y, hyMem, hxy⟩ := hx
    have hInLocus : (D.toEmbeddedData A).AvoidsCenters (i + 1) x := by
      rw [← hxy]
      exact hClosed4 (i + 1) le_rfl y
    have hnot := (((D.toEmbeddedData A).avoids_centers_succ_iff i x).mp hInLocus).1
    have hxImage : ((D.toEmbeddedData A).stepMap3 i).base x ∈
        ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' :=
      EmbeddedSequenceData.step_mem_image_of_generic_map (D.toEmbeddedData A) i C η hGeneric
        C' hClosureEq3 x ⟨y, hyMem, hxy⟩
    obtain ⟨V, hxV, hVSpec⟩ := (ideals_agree_near_iff _ _ _).mp
      (ih (fun s hs => hClosed4 s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' hCPrimeComponent hImageClosed _ hxImage)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.toEmbeddedData A).stageScheme i).Opens, V' = V := ⟨V, rfl⟩
    have hxV3 : ((D.toEmbeddedData A).stepMap3 i).base x ∈ V' := by
      rw [hV']; exact hxV
    have hComapEq3 : ((embeddingPrincipalization k Y hDimY D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap V'.ι := by
      rw [hV']; exact hVSpec
    obtain ⟨U, hUSpec⟩ : ∃ U : ((D.toEmbeddedData A).stageScheme (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.toEmbeddedData A).stepMap3 i).base).obj
          (V' ⊓ (D.toEmbeddedData A).centerComplement i) := ⟨_, rfl⟩
    have hSubset57 : (U : Set ↥((D.toEmbeddedData A).stageScheme (i + 1))) ⊆
        ⇑((D.toEmbeddedData A).stepMap3 i).base ⁻¹'
          (((D.toEmbeddedData A).centerComplement i : ((D.toEmbeddedData A).stageScheme i).Opens) :
            Set ↥((D.toEmbeddedData A).stageScheme i)) := by
      rw [hUSpec]
      intro z hz
      exact hz.2
    have hNotMem : ∀ z : ↥U, ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base z) ∉
        (((D.toEmbeddedData A).centerAt2 i).support :
          Set ↥((D.toEmbeddedData A).stageScheme i)) := by
      intro z
      exact hSubset57 z.2
    have hxU : x ∈ U := by
      rw [hUSpec]
      exact ⟨hxV3, ((D.toEmbeddedData A).mem_center_complement_iff i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
      EmbeddedSequenceData.open_immersion_step_off_center (D.toEmbeddedData A) i hi' U hSubset57
    have hComapTop : ((embeddingPrincipalization k Y hDimY D A).exceptionalIdeal2 i).comap U.ι = ⊤ := by
      refine SchemeGeometry.comap_eq_top_of_disjoint_support _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(embeddingPrincipalization k Y hDimY D A).exceptional_eq_comap i] at hmem
      exact absurd (map_mem_support_of_mem_comap
        ((embeddingPrincipalization k Y hDimY D A).stepMap2 i) _ z hmem) (hSubset57 hz)
    have hSuccComap : ((embeddingPrincipalization k Y hDimY D A).ideal (i + 1)).comap U.ι
        = ((embeddingPrincipalization k Y hDimY D A).ideal i).comap
            (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
      restrict_factor_eq_comap _ U _ _ _
        ((embeddingPrincipalization k Y hDimY D A).idealStep i hilt) hComapTop
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.toEmbeddedData A).stepMap3 i).base).obj V' := by
      rw [hUSpec]
      intro z hz
      exact hz.1
    have hStepComap : ((embeddingPrincipalization k Y hDimY D A).ideal i).comap
          (U.ι ≫ (D.toEmbeddedData A).stepMap3 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap
            (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_eq_on_open
        ((D.toEmbeddedData A).stepMap3 i) V' U hle _ _ hComapEq3
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap
          (U.ι ≫ (D.toEmbeddedData A).stepMap3 i)
        = Scheme.IdealSheafData.vanishingIdeal
            (SchemeGeometry.closedPreimage U.ι
              (⟨⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C, hClosed29⟩ :
                TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme (i + 1)))) := by
      refine SchemeGeometry.vanishing_ideal_comap_of_preimage_eq
        (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base z
          = ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base z) := rfl
      have hiff := EmbeddedSequenceData.step_mem_image_iff_off_center
        (D.toEmbeddedData A) hN i hi' C η hGeneric C' hClosureEq3 (U.ι.base z) (hNotMem z)
      constructor
      · intro hz
        have hzImage2 : U.ι.base z ∈ ⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C := hz
        have hz2 : ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base z)
            ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := hiff.mpr hzImage2
        have hz3 : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base z
            ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have hzImage2 : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base z
            ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := hz
        have hz2 : ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base z)
            ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := by
          rw [← hcb]; exact hzImage2
        exact hiff.mp hz2
    refine (ideals_agree_near_iff _ _ _).mpr ⟨U, hxU, ?_⟩
    exact hSuccComap.trans (hStepComap.trans (hLHS.trans
      (SchemeGeometry.vanishing_ideal_comap_open_immersion U.ι
        (⟨⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C, hClosed29⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme (i + 1)))).symm))

private theorem smooth_strict_component_image
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (t : ℕ) (ht : t ≤ (D.toEmbeddedData A).length3)
    (hSmooth3 : AlgebraicGeometry.Smooth
      ((D.toEmbeddedData A).strictInclusion t ≫ ambientStructureMap2 k Y hDimY D A t))
    (C : Set ↥((D.toEmbeddedData A).strictSubscheme t))
    (hC : C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme t))
    (hClosed29 : IsClosed (⇑((D.toEmbeddedData A).strictInclusion t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData A).strictInclusion t).base '' C, hClosed29⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme t))).subschemeι ≫
        ambientStructureMap2 k Y hDimY D A t) := by
  have := hSmooth3
  have hStructMapEq : (D.toEmbeddedData A).levelStructureMap t = ambientStructureMap2 k Y hDimY D A t := rfl
  have hFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toEmbeddedData A).strictInclusion t ≫ ambientStructureMap2 k Y hDimY D A t) := by
    have h1 := (D.toEmbeddedData A).locallyOfFiniteType_strictStructureMap t ht
    rw [SchemeGeometry.EmbeddedSequenceData.strictStructureMap_eq, hStructMapEq] at h1
    exact h1
  have hclopen : IsClopen C :=
    SchemeGeometry.isClopen_irreducibleComponent_of_smooth
      ((D.toEmbeddedData A).strictInclusion t ≫ ambientStructureMap2 k Y hDimY D A t) C hC
  have hsub := SchemeGeometry.smooth_vanishingIdeal_clopen
      ((D.toEmbeddedData A).strictInclusion t ≫ ambientStructureMap2 k Y hDimY D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).strictSubscheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedData A).strictInclusion t).base '' C, hClosed29⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedData A).strictSubscheme t))).subschemeι ≫
          (D.toEmbeddedData A).strictInclusion t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedData A).strictInclusion t).base '' C, hClosed29⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, SchemeGeometry.range_subscheme_inclusion_eq_support,
      SchemeGeometry.range_subscheme_inclusion_eq_support,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := SchemeGeometry.reduced_closed_iso_of_range_eq _ _ hrange
  exact smooth_comp_of_iso_over e _ _ _ _ he hsub

private theorem strict_component_point_avoids_center
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (t : ℕ) (ht : t < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (hSmooth3 : AlgebraicGeometry.Smooth
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t))
    (hClosed4 : ∀ s, s ≤ t →
      ∀ y : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme s),
      (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).AvoidsCenters s
        (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion s).base y))
    (hClosedCmp : ∀ C₁ C₂ :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hfr : C ∉ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenter t)
    (z : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)) (hz : z ∈ C) :
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base z ∉
      (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t).support :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t)) := by
  classical
  intro hmem
  have hClosedEmbed := (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strict_inclusion_closed_embedding t
  have hClosed29 : IsClosed
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) :=
    hClosedEmbed.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have hAgree := ideal_agrees_on_strict_components D (principalizationAlgorithm hres hRadical8) hClosedCmp t hClosed4
    (le_of_lt ht) C hC hClosed29
  have hComponentSpec := smooth_strict_component_image D
    (principalizationAlgorithm hres hRadical8) t (le_of_lt ht) hSmooth3 C hC hClosed29
  have hSmoothStruct : AlgebraicGeometry.Smooth
      (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) := by
    rw [ambient_structure_map_def]
    exact ControlledBlowupSequence.smooth_stage_structure_map
      (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)) t (le_of_lt ht)
  have hspec := (InductiveBuilder.iterateSucc_data_certified (resolutionComponents hres) hB
      (schemeDimNat D.ambient2)).cert
      (initialProblem k D.ambient2 D.ambientStructureMap (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (initialProblem_isStandard k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.kernel_eq [] D.evalCompat)
      (le_of_eq (initialProblem_dim k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have hStageHyp2 : SchemeGeometry.CenterCondition
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t)
      (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t)
      ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t) 1
      (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
        (E.support :
          Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)))
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t) := hspec
  have hgen : IsGenericPoint
      (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base η)
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) :=
    SchemeGeometry.generic_point_image_closed_embedding hClosedEmbed hη
  have hirr : IsIrreducible
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) :=
    hC.1.image _ hClosedEmbed.continuous.continuousOn
  have hImageSub3 :
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) ⊆
      ((((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t).support) :
        Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)) := by
    refine subset_support_of_local_agreement vanishing_ideal_is_local _ _ _ hClosed29 ?_
    intro x hx
    rw [vanishing_ideal_assignment_apply]
    exact hAgree x hx
  have hnz : SchemeGeometry.SupportContainsNoComponent
      ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t) :=
    ideal_not_contains_component (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8))
      D.kernel_eq t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t),
      ¬ E ⊆ (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) := by
    intro E hE hELe
    exact (SchemeGeometry.support_contains_no_component_iff _).1 hnz E hE (hELe.trans hImageSub3)
  have hxi : ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base η ∉
      ((((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t).support) :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t)) :=
    (D.toEmbeddedData
      (principalizationAlgorithm hres hRadical8)).generic_point_avoids_center t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C)
      (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
        (E.support :
          Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, hwClosure, rfl⟩ ha
    obtain ⟨E, hE, haMemE⟩ := Set.mem_iUnion₂.mp ha
    exact boundary_point_not_avoiding_centers D (principalizationAlgorithm hres hRadical8) t
      (le_of_lt ht) E hE _ haMemE (hClosed4 t le_rfl w)
  exact center_meeting_smooth_component_absurd
    (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) hSmoothStruct
    ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t)
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t)
    (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
      (E.support :
        Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)))
    hStageHyp2
    (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) hClosed29 hirr
    (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base η)
    (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base z)
    hgen ⟨z, hz, rfl⟩ hComponentSpec hcomp hxi hdisj hAgree hmem

theorem smooth_input_strict_point_condition
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (y : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)) :
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).AvoidsCenters t
      (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base y) := by
  classical
  have := hSmooth31
  have hN := embedded_models_noetherian D (principalizationAlgorithm hres hRadical8)
  have hSmoothZero : AlgebraicGeometry.Smooth
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion 0 ≫
        (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).levelStructureMap 0) :=
    smooth_strict_subscheme_zero (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) hSmooth31
  have hClosedCmp : ∀ C₁ C₂ :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ hNonzero
    exact SchemeGeometry.smooth_components_disjoint k _ _ hSmoothZero C₁ h₁ C₂ h₂ hNonzero
  have main : ∀ s : ℕ, s ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3 →
      AlgebraicGeometry.Smooth
        ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion s ≫
          (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).levelStructureMap s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme r),
        (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).AvoidsCenters r
          (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hSmoothZero, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).avoids_centers_zero _
    | succ i ih =>
      intro hi
      have hi' : i < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3 :=
        Nat.lt_of_succ_le hi
      obtain ⟨hSmoothPrev, hRestIH⟩ := ih (Nat.le_of_succ_le hi)
      have hSmoothComp : AlgebraicGeometry.Smooth
          ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion i ≫
            ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) i) := hSmoothPrev
      have hForallStrictPt : ∀ w :
          ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme (i + 1)),
          (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).AvoidsCenters (i + 1)
            (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion (i + 1)).base w) := by
        intro w
        have hCompMem : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober hCompMem.1 (isClosed_of_mem_irreducibleComponents _ hCompMem)
        obtain ⟨C', hCPrimeComponent, hClosureEq3, hfr⟩ :=
          (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strict_step_generic_point_image hN i hi'
            (irreducibleComponent w) hCompMem η₁ hη₁
        have hcont : Continuous
            ⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i).base :=
          ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i).base.hom.continuous
        have hClosureSingle : closure ({η₁} :
            Set ↥((D.toEmbeddedData
              (principalizationAlgorithm hres hRadical8)).strictSubscheme (i + 1))) ⊆
            ⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i).base ⁻¹'
              closure ({((D.toEmbeddedData
                  (principalizationAlgorithm hres hRadical8)).strictStep i).base η₁} :
                Set ↥((D.toEmbeddedData
                  (principalizationAlgorithm hres hRadical8)).strictSubscheme i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v hvEq
          have hv' : v = η₁ := hvEq
          subst hv'
          exact subset_closure rfl
        have hwClosure : w ∈ closure ({η₁} :
            Set ↥((D.toEmbeddedData
              (principalizationAlgorithm hres hRadical8)).strictSubscheme (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have hStepBase : ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i).base w
            ∈ C' := by
          have hmm := hClosureSingle hwClosure
          rw [Set.mem_preimage, hClosureEq3] at hmm
          exact hmm
        have hInclBase : ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion i).base
            (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i).base w)
            = ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stepMap3 i).base
                (((D.toEmbeddedData
                  (principalizationAlgorithm hres hRadical8)).strictInclusion (i + 1)).base w) := by
          have h : (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep i) ≫
              ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion i)).base w
              = (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion (i + 1)) ≫
                ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stepMap3 i)).base w := by
            rw [(D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictStep_comm i]
          simpa using h
        refine ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).avoids_centers_succ_iff i _).mpr
          ⟨?_, ?_⟩
        · rw [← hInclBase]
          exact strict_component_point_avoids_center hres hB hRadical8 D i hi'
            hSmoothComp hRestIH hClosedCmp C' hCPrimeComponent hfr _ hStepBase
        · rw [← hInclBase]
          exact hRestIH i le_rfl _
      refine ⟨smooth_strict_succ_of_avoids_center (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) hN i hi'
        hSmoothPrev ?_, ?_⟩
      · intro w
        exact (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).avoids_centers_succ_iff i _).mp
          (hForallStrictPt w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | hControl4
        · exact hRestIH r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr hControl4
          exact hForallStrictPt w
  exact (main t ht).2 t le_rfl y

theorem smooth_input_strict_avoids_boundary
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (y : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (E : ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t).IdealSheafData)
    (hE : E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t) :
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base y ∉
      (E.support :
        Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)) := by
  intro hx
  exact boundary_point_not_avoiding_centers D (principalizationAlgorithm hres hRadical8) t ht E hE _ hx
    (smooth_input_strict_point_condition hres hB hRadical8 D hSmooth31 t ht y)

end IdentityPullback

end SchemeGeometry

end
