/- Reading edition
Establishes the center conditions, smoothness of ambient stages, and boundary conditions
for sequences constructed from affine embeddings in characteristic zero.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem stage_center_conditions {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    S.CentersNormalCrossings := by
  intro i hi
  exact S.principalization2.component_union_has_normal_crossings i hi

private theorem smooth_ambient_stages {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    ∀ i, i ≤ S.length3 → AlgebraicGeometry.Smooth (S.levelStructureMap i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.ambientStructureMap := S.ambientSmooth
      rw [AffineSpaceEmbedding.levelStructureMap_eq, BlowupSequence2.stage_map_zero]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.length3 := hn
      have hSmooth : AlgebraicGeometry.Smooth (S.blowupSequence.structureMap2 n ≫ S.ambientStructureMap) :=
        ih (Nat.le_of_lt hlt)
      have hNormalCrossings4 : CenterHasNormalCrossings (S.blowupSequence.structureMap2 n ≫ S.ambientStructureMap) (S.blowupSequence.center n)
          (S.principalization2.boundary n) := S.principalization2.component_union_has_normal_crossings n hlt
      have hb : isBlowup (S.blowupSequence.stepMap2 n) (S.blowupSequence.center n) :=
        S.blowupSequence.step_center_spec n hlt
      have hres := smooth_blowup_of_normal_crossings hNormalCrossings4 hb
      rw [AffineSpaceEmbedding.levelStructureMap_eq, BlowupSequence2.stage_map_succ, Category.assoc]
      exact hres

private theorem stage_boundary_conditions {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    S.BoundariesSnc := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.levelStructureMap 0) :=
        smooth_ambient_stages S 0 (Nat.zero_le _)
      have h0 : S.boundary2 0 = ([] : List (S.stageScheme 0).IdealSheafData) := by
        rw [AffineSpaceEmbedding.boundary_eq, ControlledBlowupSequence.boundary_zero]
        rfl
      rw [h0]
      exact simple_normal_crossings_nil_of_smooth (S.levelStructureMap 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.length3 := hn
      have : AlgebraicGeometry.IsNoetherian (S.stageScheme (n + 1)) :=
        affine_embedding_level_noetherian S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (n + 1)) := inferInstance
      have hE : IsSimpleNormalCrossings (S.blowupSequence.structureMap2 n ≫ S.ambientStructureMap)
          (S.principalization2.boundary n) := ih (Nat.le_of_lt hlt)
      have hNormalCrossings4 : CenterHasNormalCrossings (S.blowupSequence.structureMap2 n ≫ S.ambientStructureMap) (S.blowupSequence.center n)
          (S.principalization2.boundary n) := S.principalization2.component_union_has_normal_crossings n hlt
      have hb : isBlowup (S.blowupSequence.stepMap2 n) (S.blowupSequence.center n) :=
        S.blowupSequence.step_center_spec n hlt
      have hres := simple_normal_crossings_blowup
        (S.blowupSequence.structureMap2 n ≫ S.ambientStructureMap) (S.blowupSequence.stepMap2 n)
        (S.blowupSequence.center n) (S.principalization2.boundary n) hb hE hNormalCrossings4
      rw [AffineSpaceEmbedding.levelStructureMap_eq, BlowupSequence2.stage_map_succ, Category.assoc,
        AffineSpaceEmbedding.boundary_eq, S.principalization2.boundaryStep n hlt]
      exact hres

theorem affine_resolution_center_conditions (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgCentersNormalCrossings A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  exact stage_center_conditions (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)

theorem affine_resolution_stage_smoothness (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgLevelsSmooth A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  exact smooth_ambient_stages (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)

theorem affine_resolution_boundary_conditions (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgBoundariesSnc A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  exact stage_boundary_conditions (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)

end SchemeGeometry

end
