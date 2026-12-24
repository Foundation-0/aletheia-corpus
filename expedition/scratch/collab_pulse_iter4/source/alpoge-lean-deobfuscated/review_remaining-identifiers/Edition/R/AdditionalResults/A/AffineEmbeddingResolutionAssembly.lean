/- Reading edition
Lists smoothness, density, boundary and normal crossings conditions on an affine space
embedding sequence, then combines them via coproduct gluing lemmas to show the induced
blowup sequence resolves the affine variety.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceIsomorphismAwayFromCenters
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.V.VanishingIdealsAndLocalNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  (S : AffineSpaceEmbedding k Y hDimY)

def levelStructureMap (i : ℕ) : S.stageScheme i ⟶ Spec (CommRingCat.of k) :=
  S.blowupSequence.structureMap2 i ≫ S.ambientStructureMap

@[simp] theorem levelStructureMap_eq (i : ℕ) :
    S.levelStructureMap i = S.blowupSequence.structureMap2 i ≫ S.ambientStructureMap := rfl

def boundary2 (i : ℕ) : List (S.stageScheme i).IdealSheafData := S.principalization2.boundary i

theorem boundary_eq (i : ℕ) : S.boundary2 i = S.principalization2.boundary i := rfl

def strictCompose (i : ℕ) : S.strictSubscheme i ⟶ S.strictSubscheme 0 :=
  Nat.rec (motive := fun j => S.strictSubscheme j ⟶ S.strictSubscheme 0) (𝟙 _)
    (fun j ih => S.strictStep j ≫ ih) i

@[simp] theorem strictCompose_zero : S.strictCompose 0 = 𝟙 (S.strictSubscheme 0) := rfl

@[simp] theorem strictCompose_succ (i : ℕ) :
    S.strictCompose (i + 1) = S.strictStep i ≫ S.strictCompose i := rfl

def strictZeroToY : S.strictSubscheme 0 ⟶ Y :=
  (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom

theorem strictZeroToY_eq :
    S.strictZeroToY = (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom := rfl

theorem strictZeroToY_comp : S.strictZeroToY ≫ hDimY = S.strictInclusion 0 ≫ S.levelStructureMap 0 := by
  have hClosedEmbed : S.emb ≫ S.ambientStructureMap = hDimY := S.compEq
  have hz : S.blowupSequence.structureMap2 0 = S.blowupSequence.isoZero.hom :=
    BlowupSequence2.stage_map_zero S.blowupSequence
  have hspec := S.totalStageZeroIso_spec
  calc S.strictZeroToY ≫ hDimY
      = (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom ≫ hDimY := by
        rw [strictZeroToY_eq, Category.assoc]
    _ = ((coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom ≫
          (S.emb ≫ S.blowupSequence.isoZero.inv)) ≫
          (S.blowupSequence.isoZero.hom ≫ S.ambientStructureMap) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hClosedEmbed]
    _ = S.strictInclusion 0 ≫ S.levelStructureMap 0 := by
        rw [hspec, levelStructureMap_eq, hz]

def droppedToY (i : ℕ) : S.droppedSubscheme i ⟶ Y :=
  S.droppedInclusion i ≫ S.strictCompose i ≫ S.strictZeroToY

theorem droppedToY_eq (i : ℕ) :
    S.droppedToY i = S.droppedInclusion i ≫ S.strictCompose i ≫ S.strictZeroToY := rfl

def FinalStrictIdealTop : Prop := S.strictIdeal S.length3 = ⊤

def DroppedSmooth : Prop :=
  ∀ i, i < S.length3 →
    AlgebraicGeometry.Smooth (S.droppedInclusion i ≫ S.strictInclusion i ≫ S.levelStructureMap i)

def DroppedSmoothLocusDense : Prop :=
  ∀ i, i < S.length3 →
    Dense ((S.droppedToY i).base ⁻¹' (hDimY.smoothLocus : Set ↥Y))

def InducedSingularCompatible (h : S.totalStepsAreBlowups) : Prop :=
  (S.inducedSequence h).centersSupportedOver ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def DroppedClopenInCenter : Prop :=
  ∀ i, i < S.length3 →
    ∃ (T : (S.centerAt2 i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.centerAt2 i).subscheme))) ∧
      ∃ e : S.droppedSubscheme i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.centerAt2 i).subschemeι = S.droppedInclusion i ≫ S.strictInclusion i

def DroppedComponentsOffBoundary : Prop :=
  ∀ i, i < S.length3 → ∀ (j : ℕ) (hj : j < (S.boundary2 i).length),
    ∀ C ∈ irreducibleComponents ↥(S.droppedSubscheme i),
      ¬ ((S.droppedInclusion i ≫ S.strictInclusion i).base '' C ⊆
        ((((S.boundary2 i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
          Set ↥(S.stageScheme i)))

def DroppedSingularEqBoundary : Prop :=
  ∀ i, i < S.length3 →
    (S.droppedToY i).base ⁻¹' ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.droppedInclusion i ≫ S.strictInclusion i).base ⁻¹'
        (⋃ D ∈ S.boundary2 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i)))

def CentersNormalCrossings : Prop :=
  ∀ i, i < S.length3 → CenterHasNormalCrossings (S.levelStructureMap i) (S.centerAt2 i) (S.boundary2 i)

def LevelsSmooth : Prop :=
  ∀ i, i ≤ S.length3 → AlgebraicGeometry.Smooth (S.levelStructureMap i)

def BoundariesSnc : Prop :=
  ∀ i, i ≤ S.length3 → IsSimpleNormalCrossings (S.levelStructureMap i) (S.boundary2 i)

theorem inl_comp_inducedMap (h : S.totalStepsAreBlowups) (j : ℕ) :
    (coprod.inl : S.strictSubscheme j ⟶ S.totalStage j) ≫ (S.inducedSequence h).structureMap2 j =
      S.strictCompose j ≫ S.strictZeroToY := by
  induction j with
  | zero =>
    have h0 : (S.inducedSequence h).structureMap2 0 = S.totalStageZeroIso.hom :=
      BlowupSequence2.stage_map_zero (S.inducedSequence h)
    rw [h0, S.strictCompose_zero, Category.id_comp, S.strictZeroToY_eq]
  | succ j ih =>
    have hDropEq2 : (S.inducedSequence h).dropUnit (Nat.le_succ j) = S.totalStep j := by
      rw [BlowupSequence2.transition_eq_tower_map]
      exact S.totalTower_map_succ j
    have hd := (S.inducedSequence h).transition_comp_structure_map (Nat.le_succ j)
    rw [hDropEq2] at hd
    have e1 : (coprod.inl : S.strictSubscheme (j + 1) ⟶ S.totalStage (j + 1)) ≫
          (S.inducedSequence h).structureMap2 (j + 1)
        = ((coprod.inl : S.strictSubscheme (j + 1) ⟶ S.totalStage (j + 1)) ≫ S.totalStep j)
            ≫ (S.inducedSequence h).structureMap2 j :=
      ((Category.assoc (coprod.inl : S.strictSubscheme (j + 1) ⟶ S.totalStage (j + 1))
            (S.totalStep j) ((S.inducedSequence h).structureMap2 j)).trans
        (congrArg (fun f : S.totalStage (j + 1) ⟶ Y =>
          (coprod.inl : S.strictSubscheme (j + 1) ⟶ S.totalStage (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.strictSubscheme (j + 1) ⟶ S.totalStage (j + 1)) ≫ S.totalStep j)
            ≫ (S.inducedSequence h).structureMap2 j
        = (S.strictStep j ≫ (coprod.inl : S.strictSubscheme j ⟶ S.totalStage j))
            ≫ (S.inducedSequence h).structureMap2 j :=
      congrArg (fun g : S.strictSubscheme (j + 1) ⟶ S.totalStage j =>
        g ≫ (S.inducedSequence h).structureMap2 j) (S.inl_comp_totalStep j)
    have hStrictStepInl : (S.strictStep j ≫ (coprod.inl : S.strictSubscheme j ⟶ S.totalStage j))
                 ≫ (S.inducedSequence h).structureMap2 j
        = S.strictStep j ≫ ((coprod.inl : S.strictSubscheme j ⟶ S.totalStage j)
            ≫ (S.inducedSequence h).structureMap2 j) :=
      Category.assoc _ _ _
    have hStrictStepComp : S.strictStep j ≫ ((coprod.inl : S.strictSubscheme j ⟶ S.totalStage j)
                 ≫ (S.inducedSequence h).structureMap2 j)
        = S.strictStep j ≫ (S.strictCompose j ≫ S.strictZeroToY) :=
      congrArg (fun g : S.strictSubscheme j ⟶ Y => S.strictStep j ≫ g) ih
    have hStrictStepComm : S.strictStep j ≫ (S.strictCompose j ≫ S.strictZeroToY)
        = S.strictCompose (j + 1) ≫ S.strictZeroToY := by
      rw [S.strictCompose_succ j, Category.assoc]
    exact e1.trans (e2.trans (hStrictStepInl.trans (hStrictStepComp.trans hStrictStepComm)))

end AffineSpaceEmbedding

def AlgFinalStrictIdealTop (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).FinalStrictIdealTop

def AlgDroppedSmooth (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedSmooth

def AlgDroppedSmoothLocusDense (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedSmoothLocusDense

def AlgInducedSingularCompatible (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hEmbeddingData : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).InducedSingularCompatible (hEmbeddingData k Y hDimY)

def AlgDroppedClopenInCenter (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedClopenInCenter

def AlgDroppedComponentsOffBoundary (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedComponentsOffBoundary

def AlgDroppedSingularEqBoundary (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedSingularEqBoundary

def AlgCentersNormalCrossings (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).CentersNormalCrossings

def AlgLevelsSmooth (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).LevelsSmooth

def AlgBoundariesSnc (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).BoundariesSnc

private theorem smooth_from_initial {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem preimage_comp2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem dense_of_isEmpty {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem isSnc_of_isEmpty {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : hasSimpleNormalCrossings D := fun x => (hX.false x).elim

private theorem smooth_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem dense_preimage_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem isSnc_pullback_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : hasSimpleNormalCrossings (preimageVanishingIdeal g W)) :
    hasSimpleNormalCrossings (preimageVanishingIdeal f W) := by
  rw [h]
  exact hg

private theorem dense_of_coprod_dense {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU hNonempty
  obtain ⟨z, hz⟩ := hNonempty
  by_cases hInRange2 : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := hInRange2
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, hMemInter3⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, hMemInter3⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [range_inr_eq_compl_range_inl]
      exact hInRange2
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, hMemInter3⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, hMemInter3⟩

private theorem dense_preimage_coprod {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine dense_of_coprod_dense _ ?_ ?_
  · rwa [preimage_comp2] at hA
  · rwa [preimage_comp2] at hB

private theorem dense_preimage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine dense_preimage_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem isSnc_pullback_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : hasSimpleNormalCrossings (preimageVanishingIdeal a W)) (hb : hasSimpleNormalCrossings (preimageVanishingIdeal b W)) :
    hasSimpleNormalCrossings (preimageVanishingIdeal (coprod.desc a b) W) := by
  refine hasSimpleNormalCrossings.of_coproduct_summands (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem smooth_coprod_of_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact smooth_of_empty_source _
  exact smooth_of_eq hdesc.symm (smooth_coprod_desc _ _ hA' hP)

private theorem dense_coprod_of_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact dense_preimage_coprod g W (dense_of_isEmpty _) hP

private theorem isSnc_coprod_of_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : hasSimpleNormalCrossings (preimageVanishingIdeal ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    hasSimpleNormalCrossings (preimageVanishingIdeal g W) :=
  hasSimpleNormalCrossings.of_coproduct_summands g W (isSnc_of_isEmpty hA _) hP

private theorem smooth_eqToHom_comp {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isProper_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem dense_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isSnc_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : hasSimpleNormalCrossings (preimageVanishingIdeal g W)) :
    hasSimpleNormalCrossings (preimageVanishingIdeal (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem image_irreducibleComponent_of_homeo {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have hCSubsetImage : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have hMaxRes := hmax hb' hCSubsetImage
  intro x hx
  exact ⟨f x, hMaxRes ⟨x, hx, rfl⟩, hgf x⟩

private theorem support_list_prod2 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [ideal_sheaf_prod_nil]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [ideal_sheaf_prod_cons]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem support_comap2 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem isProper_sequence_maps (hProper : BlowupProperness.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : BlowupSequence2 X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.structureMap2 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [BlowupSequence2.stage_map_zero s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.obj2 n) :=
        noetherian_model_over s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.structureMap2 n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.stepMap2 n) :=
        hProper _ _ _ _ (s.step_center_spec n hlt)
      have h1 : s.stepMap2 n ≫ s.structureMap2 n = s.structureMap2 (n + 1) := by
        rw [BlowupSequence2.step_eq_transition]
        exact s.transition_comp_structure_map (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem strictCompose_structureMap {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    ∀ i : ℕ, S.strictCompose i ≫ S.strictInclusion 0 ≫ S.levelStructureMap 0 = S.strictInclusion i ≫ S.levelStructureMap i := by
  intro i
  induction i with
  | zero => rw [S.strictCompose_zero, Category.id_comp]
  | succ j ih =>
      have h2 : S.stepMap3 j ≫ S.blowupSequence.structureMap2 j = S.blowupSequence.structureMap2 (j + 1) := by
        rw [show S.stepMap3 j = S.blowupSequence.stepMap2 j from rfl, BlowupSequence2.step_eq_transition]
        exact S.blowupSequence.transition_comp_structure_map (Nat.le_succ j)
      have h1 : S.stepMap3 j ≫ S.levelStructureMap j = S.levelStructureMap (j + 1) := by
        rw [S.levelStructureMap_eq j, S.levelStructureMap_eq (j + 1), ← Category.assoc, h2]
      calc S.strictCompose (j + 1) ≫ S.strictInclusion 0 ≫ S.levelStructureMap 0
          = S.strictStep j ≫ (S.strictCompose j ≫ S.strictInclusion 0 ≫ S.levelStructureMap 0) := by
            rw [S.strictCompose_succ j, Category.assoc]
        _ = S.strictStep j ≫ S.strictInclusion j ≫ S.levelStructureMap j := by rw [ih]
        _ = (S.strictStep j ≫ S.strictInclusion j) ≫ S.levelStructureMap j := by rw [Category.assoc]
        _ = (S.strictInclusion (j + 1) ≫ S.stepMap3 j) ≫ S.levelStructureMap j := by rw [S.strictStep_comm]
        _ = S.strictInclusion (j + 1) ≫ (S.stepMap3 j ≫ S.levelStructureMap j) := by rw [Category.assoc]
        _ = S.strictInclusion (j + 1) ≫ S.levelStructureMap (j + 1) := by rw [h1]

private theorem droppedToY_comp {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (i : ℕ) :
    S.droppedToY i ≫ hDimY = S.droppedInclusion i ≫ S.strictInclusion i ≫ S.levelStructureMap i := by
  rw [S.droppedToY_eq i, Category.assoc, Category.assoc, S.strictZeroToY_comp,
    strictCompose_structureMap S i]

private theorem coprod_inr_reassoc {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (hWitness : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← hWitness, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem isSnc_dropped_singular {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (S : AffineSpaceEmbedding k Y hDimY)
    (hCenterPresentation : S.DroppedClopenInCenter) (hComponentOff : S.DroppedComponentsOffBoundary)
    (hDroppedSingular : S.DroppedSingularEqBoundary) (hLevelData : S.CentersNormalCrossings) (hCenterData : S.BoundariesSnc)
    (hLevelSmooth : S.LevelsSmooth) (hCenterBoundary : RestrictedBoundaryRadicalProperty.{u})
    (i : ℕ) (hi : i < S.length3) :
    hasSimpleNormalCrossings (preimageVanishingIdeal (S.droppedToY i) (nonSmoothLocus hDimY)) := by
  obtain ⟨T, hT, e, he⟩ := hCenterPresentation i hi
  have : AlgebraicGeometry.Smooth (S.levelStructureMap i) := hLevelSmooth i (le_of_lt hi)
  have hOpenImmInv : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.droppedSubscheme i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have hInvComm : e.inv ≫ (S.droppedInclusion i ≫ S.strictInclusion i) = T.ι ≫ (S.centerAt2 i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.droppedInclusion i ≫ S.strictInclusion i).base (e.inv.base x)
        = (T.ι ≫ (S.centerAt2 i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.stageScheme i => f.base x) hInvComm
    simpa using hh
  have hIrredCompT : ∀ D ∈ S.boundary2 i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.centerAt2 i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.droppedSubscheme i) :=
      image_irreducibleComponent_of_homeo e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have hImageComp : (S.droppedInclusion i ≫ S.strictInclusion i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.centerAt2 i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := hComponentOff i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [hImageComp]; exact hsub)
  have hStageRes := hCenterBoundary k (S.stageScheme i) (S.levelStructureMap i) (S.boundary2 i) (S.centerAt2 i)
      (hCenterData i (le_of_lt hi)) (hLevelData i hi) T hT hIrredCompT
  have hpre : ∀ W : Set ↥(S.stageScheme i),
      (T.ι ≫ (S.centerAt2 i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.droppedInclusion i ≫ S.strictInclusion i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have hBoundarySupport : (((((S.boundary2 i).prod.comap
        (T.ι ≫ (S.centerAt2 i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.centerAt2 i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundary2 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i))) := by
    rw [support_comap2, support_list_prod2]
  have hrp : preimageVanishingIdeal (e.inv ≫ S.droppedToY i) (nonSmoothLocus hDimY)
      = ((S.boundary2 i).prod.comap (T.ι ≫ (S.centerAt2 i).subschemeι)).radical := by
    refine preimage_ideal_eq_radical_of_support _ _ _ ?_
    rw [hBoundarySupport, hpre, ← hDroppedSingular i hi, preimage_comp2]
  refine hasSimpleNormalCrossings.of_open_cover2 (preimageVanishingIdeal (S.droppedToY i) (nonSmoothLocus hDimY))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => hOpenImmInv) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [preimage_ideal_comap_open_immersion e.inv (S.droppedToY i) (nonSmoothLocus hDimY), hrp]
    exact hStageRes

private theorem smooth_accum {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY)
    (G : ∀ j, S.droppedAccum j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.droppedToY j))
    (hDroppedSmooth : S.DroppedSmooth) :
    ∀ j, j ≤ S.length3 → AlgebraicGeometry.Smooth (G j ≫ hDimY) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact smooth_from_initial (G 0 ≫ hDimY)
  | succ j ih =>
      intro hj
      have hj' : j < S.length3 := hj
      have e1 : G (j + 1) ≫ hDimY
          = coprod.desc (G j ≫ hDimY) (S.droppedToY j ≫ hDimY) :=
        (congrArg (fun t : S.droppedAccum (j + 1) ⟶ Y => t ≫ hDimY) (hG j)).trans
          (coprod.desc_comp hDimY (G j) (S.droppedToY j))
      refine smooth_of_eq e1 ?_
      refine smooth_coprod_desc _ _ (ih (le_of_lt hj')) ?_
      exact smooth_of_eq (droppedToY_comp S j) (hDroppedSmooth j hj')

private theorem dense_accum_smoothLocus {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY)
    (G : ∀ j, S.droppedAccum j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.droppedToY j))
    (hDroppedDense : S.DroppedSmoothLocusDense) :
    ∀ j, j ≤ S.length3 → Dense ((G j).base ⁻¹' (hDimY.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.droppedAccum 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact dense_of_isEmpty _
  | succ j ih =>
      intro hj
      have hj' : j < S.length3 := hj
      refine dense_preimage_of_eq (hG j) _ ?_
      exact dense_preimage_coprod_desc _ _ _ (ih (le_of_lt hj')) (hDroppedDense j hj')

private theorem isSnc_accum_singular {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (S : AffineSpaceEmbedding k Y hDimY) (G : ∀ j, S.droppedAccum j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.droppedToY j))
    (hCenterPresentation : S.DroppedClopenInCenter) (hComponentOff : S.DroppedComponentsOffBoundary)
    (hDroppedSingular : S.DroppedSingularEqBoundary) (hLevelData : S.CentersNormalCrossings) (hCenterData : S.BoundariesSnc)
    (hLevelSmooth : S.LevelsSmooth) (hCenterBoundary : RestrictedBoundaryRadicalProperty.{u}) :
    ∀ j, j ≤ S.length3 → hasSimpleNormalCrossings (preimageVanishingIdeal (G j) (nonSmoothLocus hDimY)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact isSnc_of_isEmpty (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (preimageVanishingIdeal (G 0) (nonSmoothLocus hDimY))
  | succ j ih =>
      intro hj
      have hj' : j < S.length3 := hj
      refine isSnc_pullback_of_eq (hG j) _ ?_
      exact isSnc_pullback_coprod_desc _ _ _ (ih (le_of_lt hj'))
        (isSnc_dropped_singular S hCenterPresentation hComponentOff hDroppedSingular hLevelData hCenterData hLevelSmooth
          hCenterBoundary j hj')

private theorem isResolution_induced {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (S : AffineSpaceEmbedding k Y hDimY) (h : S.totalStepsAreBlowups)
    (hProjectiveData : S.FinalStrictIdealTop) (hDroppedSmooth : S.DroppedSmooth) (hDroppedDense : S.DroppedSmoothLocusDense)
    (hAlgorithmCompat : S.InducedSingularCompatible h) (hCenterPresentation : S.DroppedClopenInCenter)
    (hComponentOff : S.DroppedComponentsOffBoundary) (hDroppedSingular : S.DroppedSingularEqBoundary)
    (hLevelData : S.CentersNormalCrossings) (hLevelSmooth : S.LevelsSmooth) (hCenterData : S.BoundariesSnc)
    (hCenterBoundary : RestrictedBoundaryRadicalProperty.{u}) (hProper : BlowupProperness.{u}) :
    IsResolutionSequence k Y hDimY (S.inducedSequenceNormalized h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := noetherian_of_finite_type hDimY
  have hInducedStrMap : ∀ j : ℕ, S.totalStep j ≫ (S.inducedSequence h).structureMap2 j
      = (S.inducedSequence h).structureMap2 (j + 1) := by
    intro j
    have hDropEq2 : (S.inducedSequence h).dropUnit (Nat.le_succ j) = S.totalStep j := by
      rw [BlowupSequence2.transition_eq_tower_map]
      exact S.totalTower_map_succ j
    have hd := (S.inducedSequence h).transition_comp_structure_map (Nat.le_succ j)
    rw [hDropEq2] at hd
    exact hd
  have hDroppedInlComp : ∀ j : ℕ, S.droppedInclusion j ≫ ((coprod.inl : S.strictSubscheme j ⟶ S.totalStage j) ≫
      (S.inducedSequence h).structureMap2 j) = S.droppedToY j := by
    intro j
    rw [S.inl_comp_inducedMap h j]
    exact (S.droppedToY_eq j).symm
  have hInrComp : ∀ j : ℕ,
      ((coprod.inr : S.droppedAccum (j + 1) ⟶ S.totalStage (j + 1)) ≫
          (S.inducedSequence h).structureMap2 (j + 1))
        = coprod.desc ((coprod.inr : S.droppedAccum j ⟶ S.totalStage j) ≫
            (S.inducedSequence h).structureMap2 j) (S.droppedToY j) := fun j =>
    coprod_inr_reassoc (S.droppedInclusion j) (S.totalStep j) ((S.inducedSequence h).structureMap2 (j + 1))
      ((S.inducedSequence h).structureMap2 j) (S.droppedToY j) (coprod.inr_desc _ _) (hInducedStrMap j) (hDroppedInlComp j)
  have hFinalEmpty : IsEmpty ↥(S.strictSubscheme S.length3) := by
    have h2 : Set.range ⇑(S.strictInclusion S.length3)
        = (((S.strictIdeal S.length3).support : TopologicalSpace.Closeds ↥(S.stageScheme S.length3)) :
          Set ↥(S.stageScheme S.length3)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.strictIdeal S.length3).support : TopologicalSpace.Closeds ↥(S.stageScheme S.length3)) :
        Set ↥(S.stageScheme S.length3)) = ∅ := by
      have h1 : S.strictIdeal S.length3 = ⊤ := hProjectiveData
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.inducedSequenceNormalized h).finalMap
      = eqToHom (BlowupSequence2.trim_unit_centers_top (S.inducedSequence h)) ≫ (S.inducedSequence h).finalMap :=
    BlowupSequence2.trim_unit_centers_top_map (S.inducedSequence h)
  have hFinalStrMapEq : (S.inducedSequence h).finalMap = (S.inducedSequence h).structureMap2 S.length3 :=
    BlowupSequence2.top_map_eq_stage_map_length (S.inducedSequence h)
  have hInrSmooth : AlgebraicGeometry.Smooth
      (((coprod.inr : S.droppedAccum S.length3 ⟶ S.totalStage S.length3) ≫
        (S.inducedSequence h).structureMap2 S.length3) ≫ hDimY) :=
    smooth_accum S
      (fun j => (coprod.inr : S.droppedAccum j ⟶ S.totalStage j) ≫ (S.inducedSequence h).structureMap2 j)
      hInrComp hDroppedSmooth S.length3 le_rfl
  have hInrDense : Dense ((((coprod.inr : S.droppedAccum S.length3 ⟶ S.totalStage S.length3) ≫
      (S.inducedSequence h).structureMap2 S.length3)).base ⁻¹' (hDimY.smoothLocus : Set ↥Y)) :=
    dense_accum_smoothLocus S
      (fun j => (coprod.inr : S.droppedAccum j ⟶ S.totalStage j) ≫ (S.inducedSequence h).structureMap2 j)
      hInrComp hDroppedDense S.length3 le_rfl
  have hInrSpec : hasSimpleNormalCrossings (preimageVanishingIdeal
      ((coprod.inr : S.droppedAccum S.length3 ⟶ S.totalStage S.length3) ≫
        (S.inducedSequence h).structureMap2 S.length3) (nonSmoothLocus hDimY)) :=
    isSnc_accum_singular S
      (fun j => (coprod.inr : S.droppedAccum j ⟶ S.totalStage j) ≫ (S.inducedSequence h).structureMap2 j)
      hInrComp hCenterPresentation hComponentOff hDroppedSingular hLevelData hCenterData hLevelSmooth hCenterBoundary S.length3 le_rfl
  have hSmoothFinalComp : AlgebraicGeometry.Smooth ((S.inducedSequence h).structureMap2 S.length3 ≫ hDimY) := by
    refine smooth_coprod_of_empty_left (A := S.strictSubscheme S.length3) (P := S.droppedAccum S.length3)
      ((S.inducedSequence h).structureMap2 S.length3 ≫ hDimY) hFinalEmpty ?_
    exact smooth_of_eq (Category.assoc _ _ _).symm hInrSmooth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, hFinalStrMapEq]
    refine smooth_eqToHom_comp _ _ _ ?_
    exact hSmoothFinalComp
  · rw [htop, hFinalStrMapEq]
    exact isProper_eqToHom_comp _ _
      (isProper_sequence_maps hProper (S.inducedSequence h) S.length3 le_rfl)
  · exact isIso_smooth_locus_of_center_support hDimY _ (BlowupSequence2.trim_unit_centers_preserves_support _ hAlgorithmCompat)
  · rw [htop, hFinalStrMapEq]
    refine dense_eqToHom_comp _ _ _ ?_
    exact dense_coprod_of_empty_left (A := S.strictSubscheme S.length3) (P := S.droppedAccum S.length3)
      _ _ hFinalEmpty hInrDense
  · exact BlowupSequence2.trim_unit_centers_preserves_support _ hAlgorithmCompat
  · rw [htop, hFinalStrMapEq]
    refine isSnc_eqToHom_comp _ _ _ ?_
    exact isSnc_coprod_of_empty_left (A := S.strictSubscheme S.length3)
      (P := S.droppedAccum S.length3) _ _ hFinalEmpty hInrSpec

theorem isResolution_of_algorithm_hypotheses (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hEmbeddingData : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hProjectiveData : AlgFinalStrictIdealTop A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hDroppedSmooth : AlgDroppedSmooth A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hDroppedDense : AlgDroppedSmoothLocusDense A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hAlgorithmCompat : AlgInducedSingularCompatible A hClosedEmbed hNormalCrossings2 hSmooth31 hEmbeddingData)
    (hCenterPresentation : AlgDroppedClopenInCenter A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hComponentOff : AlgDroppedComponentsOffBoundary A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hDroppedSingular : AlgDroppedSingularEqBoundary A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hLevelData : AlgCentersNormalCrossings A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hLevelSmooth : AlgLevelsSmooth A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hCenterData : AlgBoundariesSnc A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hCenterBoundary : RestrictedBoundaryRadicalProperty.{u}) (hProper : BlowupProperness.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      IsResolutionSequence k Y hDimY
        ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).inducedSequenceNormalized (hEmbeddingData k Y hDimY)) := by
  intro k _ _ Y hDimY _ _ _ _
  exact isResolution_induced (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
    (hEmbeddingData k Y hDimY) (hProjectiveData k Y hDimY) (hDroppedSmooth k Y hDimY) (hDroppedDense k Y hDimY) (hAlgorithmCompat k Y hDimY)
    (hCenterPresentation k Y hDimY) (hComponentOff k Y hDimY) (hDroppedSingular k Y hDimY) (hLevelData k Y hDimY) (hLevelSmooth k Y hDimY)
    (hCenterData k Y hDimY) hCenterBoundary hProper

end SchemeGeometry

end
