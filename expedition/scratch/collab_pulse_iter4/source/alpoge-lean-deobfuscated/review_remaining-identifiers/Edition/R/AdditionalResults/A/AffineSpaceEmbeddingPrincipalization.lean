/- Reading edition
Embeds an affine finite type scheme into affine space, applies a principalization
algorithm to its defining ideal, and transfers the resulting blowups to the scheme via
strict transforms and dropped components.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

structure AffineSpaceEmbedding (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] : Type (u + 1) where
  algorithm2 : PrincipalizationAlgorithm.{u}
  dim : ℕ
  emb : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin dim))
  embClosed : AlgebraicGeometry.IsClosedImmersion emb
  embProperty : SupportContainsNoComponent (Scheme.Hom.ker emb)
  compEq : emb ≫ affineSpaceProjection k (ULift.{u} (Fin dim)) = hDimY
  ambientSmooth : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin dim)))
  ambientProperty : IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u} (Fin dim)))
      ([] : List (affineSpaceOverField k (ULift.{u} (Fin dim))).IdealSheafData)

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  (S : AffineSpaceEmbedding k Y hDimY)

abbrev ambient2 : Scheme.{u} := affineSpaceOverField k (ULift.{u} (Fin S.dim))

abbrev ambientStructureMap : S.ambient2 ⟶ Spec (CommRingCat.of k) :=
  affineSpaceProjection k (ULift.{u} (Fin S.dim))

def principalization2 : ControlledBlowupSequence S.ambientStructureMap (Scheme.Hom.ker S.emb)
    ([] : List S.ambient2.IdealSheafData) :=
  haveI := S.ambientSmooth
  S.algorithm2 k S.ambient2 S.ambientStructureMap (Scheme.Hom.ker S.emb) S.embProperty []
    S.ambientProperty

def blowupSequence : BlowupSequence2 S.ambient2 := S.principalization2.toBlowupSequence2

abbrev length3 : ℕ := S.blowupSequence.length

abbrev stageScheme (i : ℕ) : Scheme.{u} := S.blowupSequence.obj2 i

abbrev stepMap3 (i : ℕ) : S.stageScheme (i + 1) ⟶ S.stageScheme i := S.blowupSequence.stepMap2 i

abbrev centerAt2 (i : ℕ) : (S.stageScheme i).IdealSheafData := S.blowupSequence.center i

def strictIdeal (i : ℕ) : (S.stageScheme i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.stageScheme j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.blowupSequence.isoZero.inv))
    (fun j ih => strictTransformIdeal (S.stepMap3 j) (S.centerAt2 j) ih) i

@[simp] theorem strictIdeal_zero :
    S.strictIdeal 0 = Scheme.Hom.ker (S.emb ≫ S.blowupSequence.isoZero.inv) := rfl

@[simp] theorem strictIdeal_succ (i : ℕ) :
    S.strictIdeal (i + 1) =
      strictTransformIdeal (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i) := rfl

abbrev strictSubscheme (i : ℕ) : Scheme.{u} := (S.strictIdeal i).subscheme

abbrev strictInclusion (i : ℕ) : S.strictSubscheme i ⟶ S.stageScheme i := (S.strictIdeal i).subschemeι

theorem noetherianSpace_strictSubscheme2 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.stageScheme i)] :
    TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
  noetherian_space_subscheme (S.strictIdeal i)

theorem exists_strict_lift (i : ℕ) :
    ∃ f : S.strictSubscheme (i + 1) ⟶ S.strictSubscheme i,
      f ≫ S.strictInclusion i = S.strictInclusion (i + 1) ≫ S.stepMap3 i := by
  have hle : S.strictIdeal i ≤ (S.strictIdeal (i + 1)).map (S.stepMap3 i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.strictIdeal i) (S.stepMap3 i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.stepMap3 i)
      (comap_le_strict_transform (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i))
  exact ⟨(S.strictIdeal (i + 1)).subschemeMap (S.strictIdeal i) (S.stepMap3 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def strictStep (i : ℕ) : S.strictSubscheme (i + 1) ⟶ S.strictSubscheme i := (S.exists_strict_lift i).choose

theorem strictStep_comm (i : ℕ) :
    S.strictStep i ≫ S.strictInclusion i = S.strictInclusion (i + 1) ≫ S.stepMap3 i :=
  (S.exists_strict_lift i).choose_spec

def componentsInCenter (i : ℕ) : Set (Set ↥(S.strictSubscheme i)) :=
  {C | C ∈ irreducibleComponents ↥(S.strictSubscheme i) ∧
    (S.strictInclusion i).base '' C ⊆ ((S.centerAt2 i).support : Set ↥(S.stageScheme i))}

theorem mem_componentsInCenter (i : ℕ) (C : Set ↥(S.strictSubscheme i)) :
    C ∈ S.componentsInCenter i ↔
      C ∈ irreducibleComponents ↥(S.strictSubscheme i) ∧
        (S.strictInclusion i).base '' C ⊆ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := Iff.rfl

def componentsInCenterUnion (i : ℕ) : Set ↥(S.strictSubscheme i) := ⋃₀ (S.componentsInCenter i)

theorem componentsInCenterUnion_eq (i : ℕ) : S.componentsInCenterUnion i = ⋃₀ (S.componentsInCenter i) := rfl

theorem isClosed_componentsInCenterUnion (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)] :
    IsClosed (S.componentsInCenterUnion i) := by
  have hfin : (irreducibleComponents ↥(S.strictSubscheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.componentsInCenter i ⊆ irreducibleComponents ↥(S.strictSubscheme i) := fun C hC =>
    ((S.mem_componentsInCenter i C).mp hC).1
  have hFinite : (S.componentsInCenter i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.componentsInCenter i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion hFinite
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def droppedClosed (i : ℕ) : TopologicalSpace.Closeds ↥(S.strictSubscheme i) :=
  ⟨closure (S.componentsInCenterUnion i), isClosed_closure⟩

theorem droppedClosed_eq_union (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)] :
    (S.droppedClosed i : Set ↥(S.strictSubscheme i)) = S.componentsInCenterUnion i := by
  show closure (S.componentsInCenterUnion i) = S.componentsInCenterUnion i
  exact (S.isClosed_componentsInCenterUnion i).closure_eq

def droppedIdeal (i : ℕ) : (S.strictSubscheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.droppedClosed i)

theorem droppedIdeal_eq (i : ℕ) :
    S.droppedIdeal i = Scheme.IdealSheafData.vanishingIdeal (S.droppedClosed i) := rfl

abbrev droppedSubscheme (i : ℕ) : Scheme.{u} := (S.droppedIdeal i).subscheme

abbrev droppedInclusion (i : ℕ) : S.droppedSubscheme i ⟶ S.strictSubscheme i := (S.droppedIdeal i).subschemeι

def keptOpen (i : ℕ) : (S.strictSubscheme i).Opens := (S.droppedClosed i).compl

theorem coe_keptOpen (i : ℕ) :
    ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) =
      (S.droppedClosed i : Set ↥(S.strictSubscheme i))ᶜ := rfl

def centerOnStrict (i : ℕ) : (S.strictSubscheme i).IdealSheafData :=
  (S.centerAt2 i).comap (S.strictInclusion i)

theorem centerOnStrict_eq (i : ℕ) :
    S.centerOnStrict i = (S.centerAt2 i).comap (S.strictInclusion i) := rfl

def closureCenterIdeal (i : ℕ) : (S.strictSubscheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫ (S.keptOpen i).ι)

theorem closureCenterIdeal_eq (i : ℕ) :
    S.closureCenterIdeal i =
      Scheme.Hom.ker
        (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
          (S.keptOpen i).ι) := rfl

def droppedAccum (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.droppedSubscheme j) i

@[simp] theorem droppedAccum_zero : S.droppedAccum 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem droppedAccum_succ (i : ℕ) :
    S.droppedAccum (i + 1) = (S.droppedAccum i ⨿ S.droppedSubscheme i) := rfl

abbrev totalStage (i : ℕ) : Scheme.{u} := S.strictSubscheme i ⨿ S.droppedAccum i

def totalStep (i : ℕ) : S.totalStage (i + 1) ⟶ S.totalStage i :=
  coprod.desc (S.strictStep i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.droppedAccum i ⟶ S.totalStage i)
        (S.droppedInclusion i ≫ coprod.inl) :
      S.droppedAccum i ⨿ S.droppedSubscheme i ⟶ S.totalStage i)

theorem inl_comp_totalStep (i : ℕ) :
    (coprod.inl : S.strictSubscheme (i + 1) ⟶ S.totalStage (i + 1)) ≫ S.totalStep i =
      S.strictStep i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) := by
  exact coprod.inl_desc _ _

def totalCenter (i : ℕ) : (S.totalStage i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.closureCenterIdeal i).subschemeι ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i))

theorem totalCenter_eq (i : ℕ) :
    S.totalCenter i =
      Scheme.Hom.ker
        ((S.closureCenterIdeal i).subschemeι ≫
          (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) := rfl

private theorem exists_coprod_bot_iso {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem exists_iso_kerSubscheme_of_closedImmersion {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have hKerClosedImmersion : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have hMono : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem exists_totalStageZero_iso :
    ∃ e : S.totalStage 0 ≅ Y,
      (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ e.hom ≫
          (S.emb ≫ S.blowupSequence.isoZero.inv) = S.strictInclusion 0 := by
  have := S.embClosed
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.blowupSequence.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := exists_iso_kerSubscheme_of_closedImmersion (S.emb ≫ S.blowupSequence.isoZero.inv)
  exact exists_coprod_bot_iso (Scheme.Hom.ker (S.emb ≫ S.blowupSequence.isoZero.inv))
    (S.emb ≫ S.blowupSequence.isoZero.inv) e0 he0

def totalStageZeroIso : S.totalStage 0 ≅ Y := S.exists_totalStageZero_iso.choose

theorem totalStageZeroIso_spec :
    (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom ≫
        (S.emb ≫ S.blowupSequence.isoZero.inv) = S.strictInclusion 0 :=
  S.exists_totalStageZero_iso.choose_spec

def totalTower : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.totalStep i).op)).leftOp

theorem totalTower_obj (i : ℕ) : S.totalTower.obj (Opposite.op i) = S.totalStage i := rfl

theorem totalTower_map_succ (i : ℕ) :
    S.totalTower.map (homOfLE (Nat.le_succ i)).op = S.totalStep i := by
  show ((Functor.ofSequence fun j => (S.totalStep j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.totalStep i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def totalStepsAreBlowups : Prop :=
  ∀ i, i < S.length3 → isBlowup (S.totalTower.map (homOfLE (Nat.le_succ i)).op) (S.totalCenter i)

def inducedSequence (h : S.totalStepsAreBlowups) : BlowupSequence2 Y where
  length := S.length3
  expTower := S.totalTower
  isoZero := S.totalStageZeroIso
  center := S.totalCenter
  stepSpec := h

@[simp] theorem inducedSequence_length (h : S.totalStepsAreBlowups) : (S.inducedSequence h).length = S.length3 := rfl

@[simp] theorem inducedSequence_tower (h : S.totalStepsAreBlowups) : (S.inducedSequence h).expTower = S.totalTower := rfl

theorem inducedSequence_isoZero (h : S.totalStepsAreBlowups) : (S.inducedSequence h).isoZero = S.totalStageZeroIso := rfl

@[simp] theorem inducedSequence_center (h : S.totalStepsAreBlowups) (i : ℕ) :
    (S.inducedSequence h).center i = S.totalCenter i := rfl

def inducedSequenceNormalized (h : S.totalStepsAreBlowups) : BlowupSequence2 Y := (S.inducedSequence h).trimUnitCenters

end AffineSpaceEmbedding

def AffineSpaceEmbedding.ofEmbeddingHypotheses (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY] :
    AffineSpaceEmbedding k Y hDimY where
  algorithm2 := A
  dim := (hClosedEmbed k Y hDimY).choose
  emb := (hClosedEmbed k Y hDimY).choose_spec.choose
  embClosed := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.1
  embProperty := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.2.1
  compEq := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.2.2
  ambientSmooth := hSmooth31 k ((hClosedEmbed k Y hDimY).choose)
  ambientProperty := hNormalCrossings2 k ((hClosedEmbed k Y hDimY).choose)

def affineTotalStepsAreBlowups (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).totalStepsAreBlowups

def affineResolutionAlgorithm (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (h : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31) : AffineBlowupSequenceRule.{u} := by
  intro k _ _ Y hDimY _ _ _ _
  exact (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).inducedSequenceNormalized (h k Y hDimY)

end SchemeGeometry

end
