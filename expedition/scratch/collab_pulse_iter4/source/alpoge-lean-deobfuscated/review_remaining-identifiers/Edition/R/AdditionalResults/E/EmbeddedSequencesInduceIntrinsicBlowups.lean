/- Reading edition
Builds, from an embedding of an affine scheme into a smooth ambient space with a blowup
sequence, strict transforms with dropped components collected in coproducts, yielding an
induced blowup sequence when each step is a blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

structure EmbeddedSequenceData (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] : Type (u + 1) where
  ambient2 : Scheme.{u}
  ambientStructureMap : ambient2 ⟶ Spec (CommRingCat.of k)
  fieldInst : AlgebraicGeometry.IsAffine ambient2
  evalSmul : AlgebraicGeometry.Smooth ambientStructureMap
  evalAdd : AlgebraicGeometry.LocallyOfFiniteType ambientStructureMap
  evalMul : AlgebraicGeometry.QuasiCompact ambientStructureMap
  emb : Y ⟶ ambient2
  kerTrivial : AlgebraicGeometry.IsClosedImmersion emb
  compEq : emb ≫ ambientStructureMap = hDimY
  blowupSequence : BlowupSequence2 ambient2

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

instance instIsAffineAmbient (T : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.IsAffine T.ambient2 := T.fieldInst

instance instSmoothAmbient (T : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.Smooth T.ambientStructureMap := T.evalSmul

instance instLocallyOfFiniteTypeAmbient (T : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.LocallyOfFiniteType T.ambientStructureMap :=
  T.evalAdd

instance instQuasiCompactAmbient (T : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.QuasiCompact T.ambientStructureMap := T.evalMul

instance instIsClosedImmersionEmb (T : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.kerTrivial

variable (T : EmbeddedSequenceData k Y hDimY)

abbrev length3 : ℕ := T.blowupSequence.length

abbrev stageScheme (i : ℕ) : Scheme.{u} := T.blowupSequence.obj2 i

abbrev stepMap3 (i : ℕ) : T.stageScheme (i + 1) ⟶ T.stageScheme i := T.blowupSequence.stepMap2 i

abbrev centerAt2 (i : ℕ) : (T.stageScheme i).IdealSheafData := T.blowupSequence.center i

def strictIdeal (i : ℕ) : (T.stageScheme i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.stageScheme j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.blowupSequence.isoZero.inv))
    (fun j ih => strictTransformIdeal (T.stepMap3 j) (T.centerAt2 j) ih) i

@[simp] theorem strictIdeal_zero :
    T.strictIdeal 0 = Scheme.Hom.ker (T.emb ≫ T.blowupSequence.isoZero.inv) := rfl

@[simp] theorem strictIdeal_succ (i : ℕ) :
    T.strictIdeal (i + 1) =
      strictTransformIdeal (T.stepMap3 i) (T.centerAt2 i) (T.strictIdeal i) := rfl

abbrev strictSubscheme (i : ℕ) : Scheme.{u} := (T.strictIdeal i).subscheme

abbrev strictInclusion (i : ℕ) : T.strictSubscheme i ⟶ T.stageScheme i := (T.strictIdeal i).subschemeι

theorem comap_le_strictIdeal_succ (i : ℕ) :
    (T.strictIdeal i).comap (T.stepMap3 i) ≤ T.strictIdeal (i + 1) :=
  comap_le_strict_transform _ _ _

theorem exists_strict_lift (i : ℕ) :
    ∃ f : T.strictSubscheme (i + 1) ⟶ T.strictSubscheme i,
      f ≫ T.strictInclusion i = T.strictInclusion (i + 1) ≫ T.stepMap3 i := by
  have hle : T.strictIdeal i ≤ (T.strictIdeal (i + 1)).map (T.stepMap3 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.comap_le_strictIdeal_succ i)
  exact ⟨(T.strictIdeal (i + 1)).subschemeMap (T.strictIdeal i) (T.stepMap3 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.strictIdeal (i + 1)) (T.strictIdeal i)
      (T.stepMap3 i) hle⟩

def strictStep (i : ℕ) : T.strictSubscheme (i + 1) ⟶ T.strictSubscheme i := (T.exists_strict_lift i).choose

theorem strictStep_comm (i : ℕ) :
    T.strictStep i ≫ T.strictInclusion i = T.strictInclusion (i + 1) ≫ T.stepMap3 i :=
  (T.exists_strict_lift i).choose_spec

def componentsInCenter (i : ℕ) : Set (Set ↥(T.strictSubscheme i)) :=
  {C | C ∈ irreducibleComponents ↥(T.strictSubscheme i) ∧
    (T.strictInclusion i).base '' C ⊆ ((T.centerAt2 i).support : Set ↥(T.stageScheme i))}

theorem mem_componentsInCenter (i : ℕ) (C : Set ↥(T.strictSubscheme i)) :
    C ∈ T.componentsInCenter i ↔
      C ∈ irreducibleComponents ↥(T.strictSubscheme i) ∧
        (T.strictInclusion i).base '' C ⊆ ((T.centerAt2 i).support : Set ↥(T.stageScheme i)) := Iff.rfl

def componentsInCenterUnion (i : ℕ) : Set ↥(T.strictSubscheme i) := ⋃₀ (T.componentsInCenter i)

theorem componentsInCenterUnion_eq (i : ℕ) : T.componentsInCenterUnion i = ⋃₀ (T.componentsInCenter i) := rfl

theorem isClosed_componentsInCenterUnion (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.strictSubscheme i)] :
    IsClosed (T.componentsInCenterUnion i) := by
  have hIrredCompFin : (irreducibleComponents ↥(T.strictSubscheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.componentsInCenter i ⊆ irreducibleComponents ↥(T.strictSubscheme i) :=
    fun C hC => ((T.mem_componentsInCenter i C).mp hC).1
  have hfin : (T.componentsInCenter i).Finite := hIrredCompFin.subset hsub
  rw [T.componentsInCenterUnion_eq i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def droppedClosed (i : ℕ) : TopologicalSpace.Closeds ↥(T.strictSubscheme i) :=
  ⟨closure (T.componentsInCenterUnion i), isClosed_closure⟩

theorem droppedClosed_eq_union (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.strictSubscheme i)] :
    (T.droppedClosed i : Set ↥(T.strictSubscheme i)) = T.componentsInCenterUnion i := by
  show closure (T.componentsInCenterUnion i) = T.componentsInCenterUnion i
  exact (T.isClosed_componentsInCenterUnion i).closure_eq

def droppedIdeal (i : ℕ) : (T.strictSubscheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.droppedClosed i)

theorem droppedIdeal_eq (i : ℕ) :
    T.droppedIdeal i = Scheme.IdealSheafData.vanishingIdeal (T.droppedClosed i) := rfl

abbrev droppedSubscheme (i : ℕ) : Scheme.{u} := (T.droppedIdeal i).subscheme

abbrev droppedInclusion (i : ℕ) : T.droppedSubscheme i ⟶ T.strictSubscheme i := (T.droppedIdeal i).subschemeι

def keptOpen (i : ℕ) : (T.strictSubscheme i).Opens := (T.droppedClosed i).compl

theorem coe_keptOpen (i : ℕ) :
    ((T.keptOpen i : (T.strictSubscheme i).Opens) : Set ↥(T.strictSubscheme i)) =
      (T.droppedClosed i : Set ↥(T.strictSubscheme i))ᶜ := rfl

def centerOnStrict (i : ℕ) : (T.strictSubscheme i).IdealSheafData :=
  (T.centerAt2 i).comap (T.strictInclusion i)

theorem centerOnStrict_eq (i : ℕ) :
    T.centerOnStrict i = (T.centerAt2 i).comap (T.strictInclusion i) := rfl

def closureCenterIdeal (i : ℕ) : (T.strictSubscheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.centerOnStrict i).comap (T.keptOpen i).ι).subschemeι ≫ (T.keptOpen i).ι)

theorem closureCenterIdeal_eq (i : ℕ) :
    T.closureCenterIdeal i =
      Scheme.Hom.ker
        (((T.centerOnStrict i).comap (T.keptOpen i).ι).subschemeι ≫
          (T.keptOpen i).ι) := rfl

def droppedAccum (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.droppedSubscheme j) i

@[simp] theorem droppedAccum_zero : T.droppedAccum 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem droppedAccum_succ (i : ℕ) :
    T.droppedAccum (i + 1) = (T.droppedAccum i ⨿ T.droppedSubscheme i) := rfl

abbrev totalStage (i : ℕ) : Scheme.{u} := T.strictSubscheme i ⨿ T.droppedAccum i

def totalStep (i : ℕ) : T.totalStage (i + 1) ⟶ T.totalStage i :=
  coprod.desc (T.strictStep i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
        (T.droppedInclusion i ≫ coprod.inl) :
      T.droppedAccum i ⨿ T.droppedSubscheme i ⟶ T.totalStage i)

theorem inl_comp_totalStep (i : ℕ) :
    (coprod.inl : T.strictSubscheme (i + 1) ⟶ T.totalStage (i + 1)) ≫ T.totalStep i =
      T.strictStep i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i) := by
  exact coprod.inl_desc (T.strictStep i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i))
    (coprod.desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
      (T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)) :
      T.droppedAccum i ⨿ T.droppedSubscheme i ⟶ T.totalStage i)

theorem inrInl_comp_totalStep (i : ℕ) :
    (coprod.inl : T.droppedAccum i ⟶ T.droppedAccum (i + 1)) ≫
        (coprod.inr : T.droppedAccum (i + 1) ⟶ T.totalStage (i + 1)) ≫ T.totalStep i =
      (coprod.inr : T.droppedAccum i ⟶ T.totalStage i) := by
  have h : (coprod.inr : T.droppedAccum (i + 1) ⟶ T.totalStage (i + 1)) ≫ T.totalStep i =
      (coprod.desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
          (T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)) :
        T.droppedAccum i ⨿ T.droppedSubscheme i ⟶ T.totalStage i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.droppedAccum (i + 1) ⟶ T.totalStage i =>
        (coprod.inl : T.droppedAccum i ⟶ T.droppedAccum (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
      (T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)))

theorem inrInr_comp_totalStep (i : ℕ) :
    (coprod.inr : T.droppedSubscheme i ⟶ T.droppedAccum (i + 1)) ≫
        (coprod.inr : T.droppedAccum (i + 1) ⟶ T.totalStage (i + 1)) ≫ T.totalStep i =
      T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i) := by
  have h1 : (coprod.inr : T.droppedAccum (i + 1) ⟶ T.totalStage (i + 1)) ≫ T.totalStep i =
      (coprod.desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
          (T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)) :
        T.droppedAccum i ⨿ T.droppedSubscheme i ⟶ T.totalStage i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.droppedSubscheme i ⟶ T.droppedAccum i ⨿ T.droppedSubscheme i) ≫
      (coprod.desc (coprod.inr : T.droppedAccum i ⟶ T.totalStage i)
          (T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)) :
        T.droppedAccum i ⨿ T.droppedSubscheme i ⟶ T.totalStage i) =
      T.droppedInclusion i ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.droppedAccum (i + 1) ⟶ T.totalStage i =>
        (coprod.inr : T.droppedSubscheme i ⟶ T.droppedAccum (i + 1)) ≫ f) h1)
    h2

def totalCenter (i : ℕ) : (T.totalStage i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.closureCenterIdeal i).subschemeι ≫ (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i))

theorem totalCenter_eq (i : ℕ) :
    T.totalCenter i =
      Scheme.Hom.ker
        ((T.closureCenterIdeal i).subschemeι ≫
          (coprod.inl : T.strictSubscheme i ⟶ T.totalStage i)) := rfl

private theorem exists_kerSubscheme_iso {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem exists_coprod_initial_iso {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem exists_totalStageZero_iso :
    ∃ e : T.totalStage 0 ≅ Y,
      (coprod.inl : T.strictSubscheme 0 ⟶ T.totalStage 0) ≫ e.hom ≫
          (T.emb ≫ T.blowupSequence.isoZero.inv) = T.strictInclusion 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.blowupSequence.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := exists_kerSubscheme_iso
    (T.emb ≫ T.blowupSequence.isoZero.inv)
  have hB : IsInitial (T.droppedAccum 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    exists_coprod_initial_iso (A := T.strictSubscheme 0) (B := T.droppedAccum 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.blowupSequence.isoZero.inv)) he

def totalStageZeroIso : T.totalStage 0 ≅ Y := T.exists_totalStageZero_iso.choose

theorem totalStageZeroIso_spec :
    (coprod.inl : T.strictSubscheme 0 ⟶ T.totalStage 0) ≫ T.totalStageZeroIso.hom ≫
        (T.emb ≫ T.blowupSequence.isoZero.inv) = T.strictInclusion 0 :=
  T.exists_totalStageZero_iso.choose_spec

def totalTower : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.totalStep i).op)).leftOp

theorem totalTower_obj (i : ℕ) : T.totalTower.obj (Opposite.op i) = T.totalStage i := rfl

theorem totalTower_map_succ (i : ℕ) :
    T.totalTower.map (homOfLE (Nat.le_succ i)).op = T.totalStep i := by
  show ((Functor.ofSequence (fun j => (T.totalStep j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.totalStep i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def totalStepsAreBlowups : Prop :=
  ∀ i, i < T.length3 → isBlowup (T.totalTower.map (homOfLE (Nat.le_succ i)).op) (T.totalCenter i)

def inducedSequence (h : T.totalStepsAreBlowups) : BlowupSequence2 Y where
  length := T.length3
  expTower := T.totalTower
  isoZero := T.totalStageZeroIso
  center := T.totalCenter
  stepSpec := h

@[simp] theorem inducedSequence_length (h : T.totalStepsAreBlowups) : (T.inducedSequence h).length = T.length3 := rfl

@[simp] theorem inducedSequence_tower (h : T.totalStepsAreBlowups) : (T.inducedSequence h).expTower = T.totalTower := rfl

theorem inducedSequence_isoZero (h : T.totalStepsAreBlowups) : (T.inducedSequence h).isoZero = T.totalStageZeroIso := rfl

@[simp] theorem inducedSequence_center (h : T.totalStepsAreBlowups) (i : ℕ) :
    (T.inducedSequence h).center i = T.totalCenter i := rfl

def inducedSequenceNormalized (h : T.totalStepsAreBlowups) : BlowupSequence2 Y := (T.inducedSequence h).trimUnitCenters

end EmbeddedSequenceData

private theorem locallyOfFiniteType_affineSpace (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (affineSpaceProjection k (ULift.{u} (Fin n))) := by
  unfold affineSpaceProjection
  infer_instance

private theorem quasiCompact_affineSpace (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (affineSpaceProjection k (ULift.{u} (Fin n))) := by
  unfold affineSpaceProjection
  infer_instance

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

def toEmbeddedData (S : AffineSpaceEmbedding k Y hDimY) : EmbeddedSequenceData k Y hDimY where
  ambient2 := S.ambient2
  ambientStructureMap := S.ambientStructureMap
  fieldInst := inferInstance
  evalSmul := S.ambientSmooth
  evalAdd := locallyOfFiniteType_affineSpace k S.dim
  evalMul := quasiCompact_affineSpace k S.dim
  emb := S.emb
  kerTrivial := S.embClosed
  compEq := S.compEq
  blowupSequence := S.blowupSequence

theorem toEmbeddedData_ambient (S : AffineSpaceEmbedding k Y hDimY) :
    S.toEmbeddedData.ambient2 = S.ambient2 := rfl

theorem toEmbeddedData_emb (S : AffineSpaceEmbedding k Y hDimY) :
    S.toEmbeddedData.emb = S.emb := rfl

theorem toEmbeddedData_sequence (S : AffineSpaceEmbedding k Y hDimY) :
    S.toEmbeddedData.blowupSequence = S.blowupSequence := rfl

theorem toEmbeddedData_stage (S : AffineSpaceEmbedding k Y hDimY) (i : ℕ) :
    S.toEmbeddedData.stageScheme i = S.stageScheme i := rfl

theorem toEmbeddedData_strictIdeal (S : AffineSpaceEmbedding k Y hDimY) (i : ℕ) :
    S.toEmbeddedData.strictIdeal i = S.strictIdeal i := rfl

theorem toEmbeddedData_totalStepsAreBlowups_iff (S : AffineSpaceEmbedding k Y hDimY) :
    S.toEmbeddedData.totalStepsAreBlowups ↔ S.totalStepsAreBlowups := Iff.rfl

theorem toEmbeddedData_inducedSequence (S : AffineSpaceEmbedding k Y hDimY) (h : S.totalStepsAreBlowups) :
    S.toEmbeddedData.inducedSequence ((toEmbeddedData_totalStepsAreBlowups_iff S).mpr h) = S.inducedSequence h := rfl

theorem toEmbeddedData_inducedSequenceNormalized (S : AffineSpaceEmbedding k Y hDimY) (h : S.totalStepsAreBlowups) :
    S.toEmbeddedData.inducedSequenceNormalized ((toEmbeddedData_totalStepsAreBlowups_iff S).mpr h) = S.inducedSequenceNormalized h := by
  show (S.toEmbeddedData.inducedSequence ((toEmbeddedData_totalStepsAreBlowups_iff S).mpr h)).trimUnitCenters
      = (S.inducedSequence h).trimUnitCenters
  exact congrArg BlowupSequence2.trimUnitCenters (toEmbeddedData_inducedSequence S h)

end AffineSpaceEmbedding

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

def toEmbeddedData (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) : EmbeddedSequenceData k Y hDimY where
  ambient2 := D.ambient2
  ambientStructureMap := D.ambientStructureMap
  fieldInst := D.fieldInst
  evalSmul := D.evalSmul
  evalAdd := D.evalAdd
  evalMul := D.evalMul
  emb := D.emb
  kerTrivial := D.kerTrivial
  compEq := D.comp_eq
  blowupSequence :=
    (A k D.ambient2 D.ambientStructureMap (Scheme.Hom.ker D.emb) D.kernel_eq
      ([] : List D.ambient2.IdealSheafData) D.evalCompat).toBlowupSequence2

theorem toEmbeddedData_ambient (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedData A).ambient2 = D.ambient2 := rfl

theorem toEmbeddedData_emb (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedData A).emb = D.emb := rfl

theorem toEmbeddedData_sequence (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedData A).blowupSequence =
      (A k D.ambient2 D.ambientStructureMap (Scheme.Hom.ker D.emb) D.kernel_eq
        ([] : List D.ambient2.IdealSheafData) D.evalCompat).toBlowupSequence2 := rfl

end EmbeddingDatum

def inducesBlowups (A : PrincipalizationAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y hDimY),
    (D.toEmbeddedData A).totalStepsAreBlowups

def inducedReducedAlgorithm (A : PrincipalizationAlgorithm.{u}) (h : inducesBlowups A) : EmbeddedBlowupAlgorithm.{u} := by
  intro k _ _ Y hDimY _ _ _ _ D
  exact (D.toEmbeddedData A).inducedSequenceNormalized (h k Y hDimY D)

theorem inducedReducedAlgorithm_apply (A : PrincipalizationAlgorithm.{u}) (h : inducesBlowups A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y hDimY) :
    inducedReducedAlgorithm A h k Y hDimY D = (D.toEmbeddedData A).inducedSequenceNormalized (h k Y hDimY D) := rfl

def affineEmbeddingDatum (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY] :
    EmbeddingDatum k Y hDimY where
  ambient2 := affineSpaceOverField k (ULift.{u} (Fin (hClosedEmbed k Y hDimY).choose))
  ambientStructureMap := affineSpaceProjection k (ULift.{u} (Fin (hClosedEmbed k Y hDimY).choose))
  emb := (hClosedEmbed k Y hDimY).choose_spec.choose
  fieldInst := inferInstance
  evalSmul := hSmooth31 k ((hClosedEmbed k Y hDimY).choose)
  evalAdd :=
    locallyOfFiniteType_affineSpace k ((hClosedEmbed k Y hDimY).choose)
  evalMul :=
    quasiCompact_affineSpace k ((hClosedEmbed k Y hDimY).choose)
  kerTrivial := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.1
  kernel_eq := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.2.1
  comp_eq := (hClosedEmbed k Y hDimY).choose_spec.choose_spec.2.2
  evalCompat := hNormalCrossings2 k ((hClosedEmbed k Y hDimY).choose)

theorem affineEmbeddingDatum_toEmbeddedData (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY] :
    (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A =
      (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData := rfl

def affineEmbeddingFamily (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    EmbeddingSelector.{u} := by
  intro k _ _ Y hDimY _ _ _ _
  exact affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY

theorem affineEmbeddingFamily_apply (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    affineEmbeddingFamily hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY = affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY := rfl

theorem inducedReducedAlgorithm_affine_eq (A : PrincipalizationAlgorithm.{u}) (h : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hw : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    inducedReducedAlgorithm A h k Y hDimY (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) =
      affineResolutionAlgorithm A hClosedEmbed hNormalCrossings2 hSmooth31 hw k Y hDimY := by
  have hT := affineEmbeddingDatum_toEmbeddedData A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY
  have key : ∀ (T₁ T₂ : EmbeddedSequenceData k Y hDimY), T₁ = T₂ →
      ∀ (h₁ : T₁.totalStepsAreBlowups) (h₂ : T₂.totalStepsAreBlowups),
        T₁.inducedSequenceNormalized h₁ = T₂.inducedSequenceNormalized h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc inducedReducedAlgorithm A h k Y hDimY (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
      = ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData A).inducedSequenceNormalized
          (h k Y hDimY (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)) :=
        inducedReducedAlgorithm_apply A h k Y hDimY (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
    _ = ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData).inducedSequenceNormalized
          ((AffineSpaceEmbedding.toEmbeddedData_totalStepsAreBlowups_iff
            (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)).mpr (hw k Y hDimY)) :=
        key _ _ hT _ _
    _ = (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).inducedSequenceNormalized (hw k Y hDimY) :=
        AffineSpaceEmbedding.toEmbeddedData_inducedSequenceNormalized (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY)
          (hw k Y hDimY)
    _ = affineResolutionAlgorithm A hClosedEmbed hNormalCrossings2 hSmooth31 hw k Y hDimY := rfl

end SchemeGeometry

end
