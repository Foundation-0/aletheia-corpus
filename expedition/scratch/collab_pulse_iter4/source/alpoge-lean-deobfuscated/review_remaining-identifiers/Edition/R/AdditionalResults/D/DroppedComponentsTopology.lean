/- Reading edition
Proves irreducible sets lie in one member of finite closed covers, irreducibility pulls
back along closed embeddings, and dropped components are components whose union is the
image of a closed embedding.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.S.SeparationOfComponentsInBlowupCenters
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem irreducible_subset_union_closed {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem irreducible_subset_finset_sUnion {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (hClosed4 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert hClosed4 hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ hSubset4
    obtain ⟨x, hx⟩ := hs.1
    have hx' := hSubset4 hx
    simp at hx'
  · intro a G _ ih hAllClosed hSubset4
    have haClosed : IsClosed a := hAllClosed a (Finset.mem_insert_self a G)
    have hGClosed : ∀ Z ∈ G, IsClosed Z := fun Z hDataZ => hAllClosed Z (Finset.mem_insert_of_mem hDataZ)
    have hUnionClosed : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z hDataZ => hGClosed Z hDataZ)
    have hsSubUnion : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := hSubset4 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases irreducible_subset_union_closed hs haClosed hUnionClosed hsSubUnion with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, hDataZ, hsSubZ⟩ := ih hGClosed hh
      exact ⟨Z, Finset.mem_insert_of_mem hDataZ, hsSubZ⟩

theorem exists_closed_containing_irreducible {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (hClosed4 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, hDataZ, hsSubZ2⟩ :=
    irreducible_subset_finset_sUnion hs hF.toFinset
      (fun Z hDataZ => hClosed4 Z (hF.mem_toFinset.mp hDataZ))
      (by
        intro y hy
        obtain ⟨Z, hZMem, hyMemZ⟩ := hsub hy
        refine ⟨Z, ?_, hyMemZ⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using hZMem)
  exact ⟨Z, hF.mem_toFinset.mp hDataZ, hsSubZ2⟩

private theorem exists_open_preimage_closed_embedding {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem preirreducible_preimage_closed_embedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hRange29 : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu hvOpen htMeetU htMeetV
  obtain ⟨U, hU, hUPreimage⟩ := exists_open_preimage_closed_embedding hf hu
  obtain ⟨V, hV, hVPreimage⟩ := exists_open_preimage_closed_embedding hf hvOpen
  obtain ⟨x, hxt, hxu⟩ := htMeetU
  obtain ⟨y, hyt, hyv⟩ := htMeetV
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [hUPreimage]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [hVPreimage]; exact hyv
    exact hy'
  obtain ⟨z, hzt, hzU, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, hyt, hyV⟩
  obtain ⟨w, rfl⟩ := hRange29 hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := hzU
    rw [hUPreimage] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [hVPreimage] at hw
    exact hw

theorem irreducible_preimage_closed_embedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hRange29 : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, preirreducible_preimage_closed_embedding hf hRange29 ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := hRange29 hz
  exact ⟨w, hz⟩

theorem components_in_center_are_components (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenter i ⊆
      irreducibleComponents ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i) := by
  intro C hC
  exact (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).mem_componentsInCenter i C).mp hC).1

theorem dropped_inclusion_closed_embedding (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedIdeal i).subschemeι

theorem range_dropped_inclusion_eq_sUnion (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3) :
    Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base =
      ⋃₀ ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenter i) := by
  have hNoetherian2 : TopologicalSpace.NoetherianSpace
      ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i) :=
    EmbeddedSequenceData.strict_subscheme_noetherian_space ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A)
      (IdentityPullback.embedded_models_noetherian (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base =
      (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedIdeal i).support :
        Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedIdeal i)
  rw [h1, AffineSpaceEmbedding.droppedIdeal_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    AffineSpaceEmbedding.droppedClosed_eq_union, AffineSpaceEmbedding.componentsInCenterUnion_eq]

theorem alg_final_strict_ideal_top (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgFinalStrictIdealTop A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  show (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictIdeal
      (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3 = ⊤
  have htop : (IdentityPullback.embeddingPrincipalization k Y hDimY (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A).ideal
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A).length3 = ⊤ := by
    have h := hA.mainStep2 k (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambient2
      (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambientStructureMap
      (AlgebraicGeometry.Scheme.Hom.ker (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).emb)
      (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).kernel_eq
      ([] : List (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambient2.IdealSheafData)
      (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).evalCompat
    rw [ControlledBlowupSequence.final_ideal_def] at h
    exact h
  have hno : ∀ C : Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3),
      C ∉ irreducibleComponents ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have hMapImageClosed : IsClosed (⇑(((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A).strictInclusion
        ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A).length3).base '' C) :=
      (EmbeddedSequenceData.strict_inclusion_closed_embedding
        ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, hSpecRight⟩ := IdentityPullback.generic_component_ideal_order_one (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A).length3 le_rfl C hC ξ hξ hMapImageClosed
    rw [htop] at hSpecRight
    have hZeroEqOne : (0 : ℕ∞) = 1 := (order_at_top _).symm.trans hSpecRight
    simp at hZeroEqOne
  have : IsEmpty ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme
      (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictIdeal
      (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3).support :
      Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hsupp

theorem alg_dropped_components_off_boundary (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgDroppedComponentsOffBoundary A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _ i hi j hj C hC hCProp
  have hle : i ≤ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3 := le_of_lt hi
  have hNoetherian2 : TopologicalSpace.NoetherianSpace
      ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i) :=
    EmbeddedSequenceData.strict_subscheme_noetherian_space ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A)
      (IdentityPullback.embedded_models_noetherian (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base :=
    dropped_inclusion_closed_embedding A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i
  have hrange : Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base =
      ⋃₀ ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenter i) :=
    range_dropped_inclusion_eq_sUnion A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i hi
  have hComponentsSubset : (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenter i ⊆
      irreducibleComponents ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i) :=
    components_in_center_are_components A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i
  have hfin : ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenter i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset hComponentsSubset
  have hCIrred : IsIrreducible C := hC.1
  have hImageIrreducible2 :
      IsIrreducible (⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base '' C) :=
    hCIrred.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, hC0Mem, hImageSubsetComponent⟩ :=
    exists_closed_containing_irreducible hImageIrreducible2 hfin
      (fun Z hDataZ => isClosed_of_mem_irreducibleComponents _ (hComponentsSubset hDataZ))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have hComponentMem2 : C₀ ∈ irreducibleComponents
      ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictSubscheme i) := hComponentsSubset hC0Mem
  have hComponentSubsetRange :
      C₀ ⊆ Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem hC0Mem
  have hpre : IsIrreducible
      (⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base ⁻¹' C₀) :=
    irreducible_preimage_closed_embedding hfemb hComponentSubsetRange hComponentMem2.1
  have hSubPreimage : C ⊆ ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base ⁻¹' C₀ :=
    fun z hz => hImageSubsetComponent ⟨z, hz, rfl⟩
  have hPreimageSub : ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre hSubPreimage
  have hImageEq : ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base '' C = C₀ := by
    refine Set.Subset.antisymm hImageSubsetComponent ?_
    intro z hz
    obtain ⟨w, rfl⟩ := hComponentSubsetRange hz
    exact ⟨w, hPreimageSub hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hComponentMem2.1 (isClosed_of_mem_irreducibleComponents _ hComponentMem2)
  have hXiMemImage : ξ ∈ ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base '' C := by
    rw [hImageEq]
    exact hξ.mem
  obtain ⟨w, hwMem, hw⟩ := hXiMemImage
  have hmem : ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base ξ ∈
      ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i ≫
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base '' C := by
    refine ⟨w, hwMem, ?_⟩
    show ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base
        (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base w) =
      ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base ξ
    rw [hw]
  have hx := hCProp hmem
  have hImportedBound := EmbeddedSequenceData.strict_generic_avoids_centers
    ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A)
    (IdentityPullback.embedded_models_noetherian (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A) i hle
    C₀ hComponentMem2 ξ hξ
  exact IdentityPullback.boundary_point_not_avoiding_centers (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A i hle
    (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).boundary2 i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx hImportedBound

end SchemeGeometry

end
