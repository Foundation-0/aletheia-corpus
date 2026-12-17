/- Reading edition
Relates density to generic points, tracks component generic points through embeddings and
successive stages, and establishes the corresponding affine resolution property.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.D.DroppedComponentsTopology
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem dense_of_mem_component_generic_points {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hClosed4 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr hClosed4
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have hClosureEq3 : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [hClosureEq3]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem generic_point_mem_dense_open {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (hDense11 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, hyMemC, hyU⟩ := component_inter_dense_nonempty hDense11 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have hClosureEq3 : closure ({η} : Set X) = C := hη
    rw [hClosureEq3]
    exact hyMemC
  obtain ⟨z, hzMemU, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ hzMemU

theorem generic_point_image_of_closed_image {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (hClosed4 : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have hClosureEq3 : closure ({η} : Set X) = C := hη
  have hEtaMem12 : η ∈ C := by
    rw [← hClosureEq3]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact hClosed4.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, hEtaMem12, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← hClosureEq3]
    exact hcont

theorem generic_point_closed_embedding_union {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (hUnion3 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have hClosureEq3 : closure ({η} : Set X) = C := hη
  have hEtaMem12 : η ∈ C := by
    rw [← hClosureEq3]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [hUnion3]
    exact ⟨η, rfl⟩
  obtain ⟨Z, hZComponent2, hDataZ⟩ := hmem
  refine ⟨Z, hZComponent2, ?_⟩
  have hZComponent : Z ∈ irreducibleComponents W := hF Z hZComponent2
  have hZClosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZComponent
  have hZSubsetRange : Z ⊆ Set.range f := by
    intro w hw
    rw [← hUnion3]
    exact ⟨Z, hZComponent2, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    irreducible_preimage_closed_embedding hf hZSubsetRange hZComponent.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← hClosureEq3]
    exact (hZClosed.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hDataZ)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have hImageEq : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset hZSubsetRange]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    generic_point_image_of_closed_image hf.continuous hη (by rw [hImageEq]; exact hZClosed)
  rwa [hImageEq] at hgen

theorem generic_point_open_embedding {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have hClosureEq3 : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have hImageEtaMem : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have hInterRangeNonempty : (E ∩ Set.range f).Nonempty := ⟨f η, hImageEtaMem, ⟨η, rfl⟩⟩
    have hESubClosure : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range hInterRangeNonempty
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have hEtaMemPreimage : η ∈ f ⁻¹' E := hImageEtaMem
    have hClosurePreimageIrreducible : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure hEtaMemPreimage⟩, hpre.closure⟩
    have hCSubClosure : C ⊆ closure (f ⁻¹' E) := by
      rw [← hClosureEq3]
      exact closure_mono (Set.singleton_subset_iff.mpr hEtaMemPreimage)
    have hClosureSubC : closure (f ⁻¹' E) ⊆ C := hC.2 hClosurePreimageIrreducible hCSubClosure
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨hwMemE, x, rfl⟩
      exact ⟨x, hClosureSubC (subset_closure hwMemE), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← hClosureEq3]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := hESubClosure
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem isOpenImmersion_initial_subscheme {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    AlgebraicGeometry.IsOpenImmersion S.strictZeroToY := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) :=
    (Limits.coprod.rightUnitor (S.strictSubscheme 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.strictZeroToY := by
    rw [AffineSpaceEmbedding.strictZeroToY_eq]
    infer_instance
  infer_instance

private theorem generic_point_maps_to_initial_stage {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.IsReduced Y]
    (S : AffineSpaceEmbedding k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (n : ℕ) :
    n ≤ S.length3 → ∀ (C : Set ↥(S.strictSubscheme n)),
      C ∈ irreducibleComponents ↥(S.strictSubscheme n) → ∀ η : ↥(S.strictSubscheme n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.strictSubscheme 0),
        IsGenericPoint ((S.strictCompose n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.length3 := hn
    obtain ⟨C', hC', hCSpec, -⟩ :=
      EmbeddedSequenceData.strict_step_generic_point_image S.toEmbeddedData (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, hDSpec5⟩ := ih (le_of_lt hm) C' hC' ((S.strictStep m).base η) hCSpec
    exact ⟨D, hD, hDSpec5⟩

theorem affine_resolution_generic_points (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgDroppedSmoothLocusDense A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := noetherian_of_finite_type hDimY
  apply dense_of_mem_component_generic_points
  intro C hC η hη
  obtain ⟨Z, hDataZ, hZSpec8⟩ :=
    generic_point_closed_embedding_union
      (dropped_inclusion_closed_embedding A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i)
      (components_in_center_are_components A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i)
      (range_dropped_inclusion_eq_sUnion A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i hi).symm hC hη
  have hZc := components_in_center_are_components A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i hDataZ
  obtain ⟨D, hD, hDSpec5⟩ :=
    generic_point_maps_to_initial_stage (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
      (fun j hj =>
        affine_embedding_level_noetherian (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) j hj)
      i (le_of_lt hi) Z hZc _ hZSpec8
  have := isOpenImmersion_initial_subscheme (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
  obtain ⟨E, hE, hESpec8⟩ :=
    generic_point_open_embedding
      (Scheme.Hom.isOpenEmbedding
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictZeroToY)
      hD hDSpec5
  have hSmoothDense : Dense ((hDimY.smoothLocus : Set ↥Y)) := hDimY.dense_smoothLocus_of_perfectField
  have hmem := generic_point_mem_dense_open
    (U := (hDimY.smoothLocus : Set ↥Y)) (hDimY.smoothLocus).isOpen hSmoothDense hE hESpec8
  rw [Set.mem_preimage, AffineSpaceEmbedding.droppedToY_eq]
  exact hmem

end SchemeGeometry

end
