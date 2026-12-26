/- Reading edition
Establishes smoothness of the successive subschemes, separates their irreducible
components, and compares the stage ideal locally with each component’s vanishing ideal.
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
import R.AdditionalResults.S.SmoothStrictTransformsAvoidBoundary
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

private theorem smooth_subscheme_at_all_stages
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) :
    ∀ i, i ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3 →
      AlgebraicGeometry.Smooth
        ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion i ≫
          (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).levelStructureMap i) := by
  have : AlgebraicGeometry.Smooth hDimY := hSmooth31
  have hN := embedded_models_noetherian D (principalizationAlgorithm hres hRadical8)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.toEmbeddedData (principalizationAlgorithm hres hRadical8) with hStab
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
  | succ i ih =>
      intro hi
      set S := D.toEmbeddedData (principalizationAlgorithm hres hRadical8) with hStab
      have hi' : i < S.length3 := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have hReduced : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
        EmbeddedSequenceData.isReduced_strictSubscheme S hN i (Nat.le_of_lt hi')
      have hReducedSucc : AlgebraicGeometry.IsReduced (S.strictSubscheme (i + 1)) :=
        EmbeddedSequenceData.isReduced_strictSubscheme S hN (i + 1) hi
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
        exact (S.mem_center_complement_iff i _).mpr
          ((S.avoids_centers_succ_iff i _).mp (smooth_input_strict_point_condition hres hB hRadical8 D hSmooth31 (i + 1) hi y)).1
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
      have hAux2 := smooth_subscheme_comap_open
        (U.ι ≫ S.stepMap3 i) (S.strictIdeal i) (S.levelStructureMap i) hCenterSmooth
      rw [hComapEq] at hAux2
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
      have := hAux2
      infer_instance

theorem smooth_subscheme_over_field
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3) :
    AlgebraicGeometry.Smooth
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) := by
  have hP : (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).levelStructureMap t
      = ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t := rfl
  rw [← hP]
  exact smooth_subscheme_at_all_stages hres hB hRadical8 D hSmooth31 t ht

theorem disjoint_distinct_stage_components
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    {C₁ C₂ : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hNonzero : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  SchemeGeometry.smooth_components_disjoint k _ _
    (smooth_subscheme_over_field hres hB hRadical8 D hSmooth31 t ht) C₁ h₁ C₂ h₂ hNonzero

theorem isClopen_stage_component
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    {C : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)) :
    IsClopen C := by
  have hNoetherian2 : TopologicalSpace.NoetherianSpace
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t) :=
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strict_subscheme_noetherian_space
      (embedded_models_noetherian D (principalizationAlgorithm hres hRadical8)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra hNonzero
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (disjoint_distinct_stage_components hres hB hRadical8 D hSmooth31 t ht h₁ h₂ hNonzero) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t)))) :=
    SchemeGeometry.sUnion_components_open_of_disjoint hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem smooth_component_image_subscheme
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (C : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hClosed29 : IsClosed
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C, hClosed29⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedData
                (principalizationAlgorithm hres hRadical8)).stageScheme t))).subschemeι ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) := by
  have hclopen : IsClopen C :=
    isClopen_stage_component hres hB hRadical8 D hSmooth31 t ht hC
  have hInclSmooth : AlgebraicGeometry.Smooth
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) :=
    smooth_subscheme_over_field hres hB hRadical8 D hSmooth31 t ht
  have hMapEq : (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).levelStructureMap t
      = ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t := rfl
  have hInclLocFinType : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) := by
    have h1 :=
      (D.toEmbeddedData
        (principalizationAlgorithm hres hRadical8)).locallyOfFiniteType_strictStructureMap t ht
    rw [SchemeGeometry.EmbeddedSequenceData.strictStructureMap_eq, hMapEq] at h1
    exact h1
  have hsub := SchemeGeometry.smooth_vanishingIdeal_clopen
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t ≫
        ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedData
              (principalizationAlgorithm hres hRadical8)).strictSubscheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C, hClosed29⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedData
              (principalizationAlgorithm hres hRadical8)).stageScheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedData
                  (principalizationAlgorithm hres hRadical8)).strictSubscheme t))).subschemeι ≫
          (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
                C, hClosed29⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedData
                  (principalizationAlgorithm hres hRadical8)).stageScheme t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, SchemeGeometry.range_subscheme_inclusion_eq_support,
      SchemeGeometry.range_subscheme_inclusion_eq_support,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := SchemeGeometry.reduced_closed_iso_of_range_eq _ _ hrange
  exact smooth_comp_of_iso_over e _ _ _ _ he hsub

private theorem ideal_agrees_on_component_of_compat
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (hNextStage : ∀ (s : ℕ), s ≤ (D.toEmbeddedData A).length3 →
      ∀ y : ↥((D.toEmbeddedData A).strictSubscheme s),
        (D.toEmbeddedData A).AvoidsCenters s (((D.toEmbeddedData A).strictInclusion s).base y))
    (hComponentCompat : ∀ (s : ℕ), s ≤ (D.toEmbeddedData A).length3 →
      ∀ C₁ C₂ : Set ↥((D.toEmbeddedData A).strictSubscheme s),
        C₁ ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme s) →
        C₂ ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.toEmbeddedData A).length3 →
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
    intro _ C hC hClosed29 x hx
    classical
    have hNoetherian2 : TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedData A).strictSubscheme 0) :=
      (D.toEmbeddedData A).strict_subscheme_noetherian_space (embedded_models_noetherian D A) 0
        (Nat.zero_le _)
    have hClosedEmbed := (D.toEmbeddedData A).strict_inclusion_closed_embedding 0
    have hRangeClosed : IsClosed (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base) := hClosedEmbed.isClosed_range
    have hAux := initial_ideal_eq_vanishing_ideal D A hRangeClosed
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
      exact Set.disjoint_left.mp
        (hComponentCompat 0 (Nat.zero_le _) C'' C hCMem.1 hC hNonzero) hzMem2 hwClosure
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
    rw [hAux]
    exact vanishing_ideals_agree_near _ _ ⟨errorSetᶜ, hErrClosed.isOpen_compl⟩ _ hxU hInterEq
  | succ i ih =>
    intro hi C hC hClosed29 x hx
    classical
    have hN := embedded_models_noetherian D A
    have hi' : i < (D.toEmbeddedData A).length3 := Nat.lt_of_succ_le hi
    have hilt : i < (embeddingPrincipalization k Y hDimY D A).length := hi'
    obtain ⟨η, hGeneric⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', hCMem2, hCSub, _⟩ :=
      (D.toEmbeddedData A).strict_step_generic_point_image hN i hi' C hC η hGeneric
    have hImageClosed : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C') :=
      ((D.toEmbeddedData A).strict_inclusion_closed_embedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hCMem2)
    obtain ⟨y, hyMem, hxy⟩ := hx
    have hInLocus : (D.toEmbeddedData A).AvoidsCenters (i + 1) x := by
      rw [← hxy]
      exact hNextStage (i + 1) hi y
    have hnot := (((D.toEmbeddedData A).avoids_centers_succ_iff i x).mp hInLocus).1
    have hxImage : ((D.toEmbeddedData A).stepMap3 i).base x ∈
        ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' :=
      EmbeddedSequenceData.step_mem_image_of_generic_map (D.toEmbeddedData A) i C η hGeneric
        C' hCSub x ⟨y, hyMem, hxy⟩
    obtain ⟨V, hxV, hIdealEq⟩ := (ideals_agree_near_iff _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' hCMem2 hImageClosed _ hxImage)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.toEmbeddedData A).stageScheme i).Opens, V' = V := ⟨V, rfl⟩
    have hxV3 : ((D.toEmbeddedData A).stepMap3 i).base x ∈ V' := by
      rw [hV']; exact hxV
    have hComapEq3 : ((embeddingPrincipalization k Y hDimY D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap V'.ι := by
      rw [hV']; exact hIdealEq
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
        (D.toEmbeddedData A) hN i hi' C η hGeneric C' hCSub (U.ι.base z) (hNotMem z)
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

theorem ideal_agrees_on_component_image
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (C : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hClosed29 : IsClosed
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C))
    (x : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t))
    (hx : x ∈ ⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C) :
    IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base '' C, hClosed29⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t))) x :=
  ideal_agrees_on_component_of_compat D (principalizationAlgorithm hres hRadical8)
    (fun s hs y => smooth_input_strict_point_condition hres hB hRadical8 D hSmooth31 s hs y)
    (fun s hs componentLeft componentRight h₁ h₂ hNonzero =>
      disjoint_distinct_stage_components hres hB hRadical8 D hSmooth31 s hs h₁ h₂ hNonzero)
    t ht C hC hClosed29 x hx

theorem mem_component_union_of_mem_center
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    (y : ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t))
    (hy : ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base y ∈
      ((((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t).support) :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t))) :
    y ∈ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenterUnion t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact hDimY := inferInstance
  refine component_subset_center_union
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) t ?_ mem_irreducibleComponent
  rw [EmbeddedSequenceData.mem_componentsInCenter]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have hComponent : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have hComponentNotMem : irreducibleComponent y ∉
      (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenter t := by
    intro hmem
    exact hsub
      (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).mem_componentsInCenter t
        (irreducibleComponent y)).1 hmem).2
  have hClosed29 : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ hComponent
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hComponent.1 hClosed29
  have hClosedEmbed : Topology.IsClosedEmbedding
      ⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base :=
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strict_inclusion_closed_embedding t
  have hComponentImageClosed : IsClosed (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
      irreducibleComponent y) := hClosedEmbed.isClosedMap _ hClosed29
  have hComponentImageIrreducible : IsIrreducible
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
        irreducibleComponent y) := hComponent.1.image _ hClosedEmbed.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ξ)
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
        irreducibleComponent y) :=
    SchemeGeometry.generic_point_image_closed_embedding hClosedEmbed hξ
  have hxi : ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ξ ∉
      ((((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t).support) :
        Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t)) :=
    (D.toEmbeddedData
      (principalizationAlgorithm hres hRadical8)).generic_point_avoids_center t
      (irreducibleComponent y) hComponent hComponentNotMem ξ hξ
  have hComponentImagePoints : ∀ x ∈
        (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
          irreducibleComponent y),
      IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
              irreducibleComponent y, hComponentImageClosed⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t))) x := by
    intro x hx
    exact ideal_agrees_on_component_image hres hB hRadical8 D hSmooth31 t (le_of_lt ht)
      (irreducibleComponent y) hComponent hComponentImageClosed x hx
  have hComponentImage : (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
        irreducibleComponent y) ⊆
      ((((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t).support) :
        Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)) := by
    refine subset_support_of_local_agreement vanishing_ideal_is_local _ _ _ hComponentImageClosed ?_
    intro x hx
    rw [vanishing_ideal_assignment_apply]
    exact hComponentImagePoints x hx
  have hnz : SchemeGeometry.SupportContainsNoComponent
      ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t) :=
    ideal_not_contains_component (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8))
      D.kernel_eq t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t),
      ¬ E ⊆ (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
        irreducibleComponent y) := by
    intro E hE hLe
    exact (SchemeGeometry.support_contains_no_component_iff _).1 hnz E hE (hLe.trans hComponentImage)
  have hdisj : Disjoint
      (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
        (E.support :
          Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, hEMem⟩ := Set.mem_iUnion₂.mp ha
    exact smooth_input_strict_avoids_boundary hres hB hRadical8 D hSmooth31 t (le_of_lt ht) z E hE hEMem
  have hspec := (InductiveBuilder.iterateSucc_data_certified (resolutionComponents hres) hB
      (schemeDimNat D.ambient2)).cert
      (initialProblem k D.ambient2 D.ambientStructureMap (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (initialProblem_isStandard k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.kernel_eq [] D.evalCompat)
      (le_of_eq (initialProblem_dim k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have hSpace : SchemeGeometry.CenterCondition
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).stageScheme t)
      (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t)
      ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t) 1
      (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
        (E.support :
          Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)))
      ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t) := hspec
  have hp : AlgebraicGeometry.Smooth
      (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) := by
    rw [ambient_structure_map_def]
    exact ControlledBlowupSequence.smooth_stage_structure_map
      (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)) t (le_of_lt ht)
  exact center_meeting_smooth_component_absurd
    (ambientStructureMap2 k Y hDimY D (principalizationAlgorithm hres hRadical8) t) hp
    ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal t)
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).centerAt2 t)
    (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary t,
      (E.support :
        Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 t)))
    hSpace
    (⇑((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ''
      irreducibleComponent y)
    hComponentImageClosed hComponentImageIrreducible
    (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base ξ)
    (((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictInclusion t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (smooth_component_image_subscheme hres hB hRadical8 D hSmooth31 t (le_of_lt ht)
      (irreducibleComponent y) hComponent hComponentImageClosed)
    hcomp hxi hdisj hComponentImagePoints hy

end IdentityPullback

end SchemeGeometry

end
