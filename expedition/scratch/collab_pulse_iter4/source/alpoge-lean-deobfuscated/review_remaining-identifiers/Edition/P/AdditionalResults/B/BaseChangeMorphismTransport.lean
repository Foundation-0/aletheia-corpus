/- Reading edition
Uses the morphism attached to an algebraic point map to transport points over arbitrary
field embeddings, proving additivity, compatibility with field maps, and compatibility
with Galois twists.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.G.GeometricBaseChangePointLifts
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure

namespace Hypotheses.GeometricBaseChange

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F}

theorem eq_of_eq_on_rational_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of AlgNumbers) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def pointOfSpecMap (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMap2 a) : CoordinateFamily A a :=
  pointOfHom (Over.homMk m h)

theorem ext_of_points {f g : baseChangedScheme A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : GeometricPoint2 A, pointToPullback (RingHom.id AlgNumbers) (id_comp_algebra_map K) P ≫ f = pointToPullback (RingHom.id AlgNumbers) (id_comp_algebra_map K) P ≫ g) : f = g := by
  refine eq_of_eq_on_rational_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = pointToPullback (RingHom.id AlgNumbers) (id_comp_algebra_map K) (pointOfSpecMap (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [point_lift_fst]; rfl) (by rw [point_lift_snd, specMap_id2, hs])
  rw [e]
  exact H _

variable {φ φ' : GeometricPoint2 A →+ GeometricPoint2 B}

noncomputable def pointMapMorphism (h : IsAlgebraicPointMap φ) : baseChangedScheme A ⟶ B.X.left := h.choose

@[reassoc] theorem morphism_comp_structure (h : IsAlgebraicPointMap φ) :
    pointMapMorphism h ≫ B.X.hom = pullback.snd _ _ ≫ specMap2 (algebraMap F AlgNumbers) := h.choose_spec.1

theorem basePoint_comp_morphism (h : IsAlgebraicPointMap φ) (P : GeometricPoint2 A) : pointToPullback (RingHom.id AlgNumbers) (id_comp_algebra_map K) P ≫ pointMapMorphism h = (φ P).schemeHom :=
  (h.choose_spec.2 P _ (point_lift_fst _ _ _) (by rw [point_lift_snd, specMap_id2])).symm

noncomputable def transportPoint (h : IsAlgebraicPointMap φ) (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P : CoordinateFamily A a) : CoordinateFamily B b :=
  pointOfSpecMap (pointToPullback e ha P ≫ pointMapMorphism h) (by
    rw [Category.assoc, morphism_comp_structure, point_lift_snd_assoc, PointMorphisms.specMap_comp, hb])

theorem transportPoint_id (h : IsAlgebraicPointMap φ) (P : GeometricPoint2 A) : transportPoint h (RingHom.id AlgNumbers) (id_comp_algebra_map K) (id_comp_algebra_map F) P = φ P :=
  CoordinateFamily.ext (basePoint_comp_morphism h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers))

noncomputable def val (h : IsAlgebraicPointMap φ) (x : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X) :
    Over.mk (t ≫ specMap2 (algebraMap F AlgNumbers)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ pointMapMorphism h) ((Category.assoc _ _ _).trans (by
    rw [morphism_comp_structure, pullback.lift_snd_assoc]; rfl))

theorem comp_val_eq_transportPoint (h : IsAlgebraicPointMap φ) {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap2 e)
    (x : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X) :
    overHomOfComp t hb s hs ≫ val t h x =
      (transportPoint h e ha hb (pointOfHom (overHomOfComp t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ pointMapMorphism h = pointToPullback _ _ _ ≫ pointMapMorphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, point_lift_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, point_lift_snd, hs]

theorem val_mul4 [LocallyOfFiniteType t] [IsReduced T] (h : IsAlgebraicPointMap φ)
    (x y : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine eq_of_eq_on_rational_sections t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMap2 (RingHom.id AlgNumbers) := by rw [hs, specMap_id2]
  have k : overHomOfComp t (id_comp_algebra_map F) s hs' ≫ val t h (x * y) =
      overHomOfComp t (id_comp_algebra_map F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, comp_val_eq_transportPoint t h (id_comp_algebra_map K), comp_val_eq_transportPoint t h (id_comp_algebra_map K),
      comp_val_eq_transportPoint t h (id_comp_algebra_map K), transportPoint_id, transportPoint_id, transportPoint_id, MonObj.comp_mul]
    exact congrArg CoordinateFamily.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem transportPoint_add (h : IsAlgebraicPointMap φ) (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P Q : CoordinateFamily A a) :
    transportPoint h e ha hb (P + Q) = transportPoint h e ha hb P + transportPoint h e ha hb Q := by
  let u : baseChangedScheme A ⟶ Spec (.of AlgNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (baseChangedScheme A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (pointToPullback e ha P) (pointToPullback e ha Q)
    ((point_lift_snd _ _ _).trans (point_lift_snd _ _ _).symm)
  have hs : s ≫ t = specMap2 e := (pullback.lift_fst_assoc _ _ _ _).trans (point_lift_snd _ _ _)
  have hx : overHomOfComp t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (point_lift_fst _ _ _))
  have hy : overHomOfComp t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (point_lift_fst _ _ _))
  have k := congrArg (overHomOfComp t hb s hs ≫ ·) (val_mul4 t h x y)
  simp only [MonObj.comp_mul, comp_val_eq_transportPoint t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : IsAlgebraicPointMap φ) (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) : CoordinateFamily A a →+ CoordinateFamily B b :=
  AddMonoidHom.mk' (transportPoint h e ha hb) (transportPoint_add h e ha hb)

theorem map_transport_comm (h : IsAlgebraicPointMap φ) {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : AlgNumbers →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K AlgNumbers) = a') (hCompB2 : e'.comp (algebraMap F AlgNumbers) = b') (P : CoordinateFamily A a) :
    CoordinateFamily.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' hCompB2 (CoordinateFamily.map A ψ ha' P) := by
  apply CoordinateFamily.ext
  change specMap2 ψ ≫ pointToPullback _ _ _ ≫ pointMapMorphism h = pointToPullback _ _ _ ≫ pointMapMorphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, point_lift_fst, point_lift_fst]; rfl
  · rw [Category.assoc, point_lift_snd, point_lift_snd, PointMorphisms.specMap_comp, he]

theorem ext_map_eq_map (h : IsAlgebraicPointMap φ) {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (hb : e.comp (algebraMap F AlgNumbers) = b) (P : GeometricPoint2 A) :
    ext h e ha hb (CoordinateFamily.map A e ha P) = CoordinateFamily.map B e hb (φ P) := by
  rw [← transportPoint_id h P]
  exact (map_transport_comm h (id_comp_algebra_map K) (id_comp_algebra_map F) e ha hb rfl ha hb P).symm

noncomputable def slotDegree (A : AbelianVariety3 K) (g : absoluteGaloisGroup K) : baseChangedScheme A ⟶ baseChangedScheme A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap2 (g.1 : AlgNumbers →+* AlgNumbers)) (by
    rw [Category.assoc, PointMorphisms.specMap_comp, galois_comp_algebra_map, pullback.condition])

theorem basePoint_comp_galoisTwist (g : absoluteGaloisGroup K) {e e' : AlgNumbers →+* Ω} (he : e.comp (g.1 : AlgNumbers →+* AlgNumbers) = e')
    (ha : e.comp (algebraMap K AlgNumbers) = a) (ha' : e'.comp (algebraMap K AlgNumbers) = a) (P : CoordinateFamily A a) :
    pointToPullback e ha P ≫ slotDegree A g = pointToPullback e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [slotDegree, Category.assoc, pullback.lift_fst, point_lift_fst, point_lift_fst]
  · rw [slotDegree, Category.assoc, pullback.lift_snd, point_lift_snd_assoc, point_lift_snd, PointMorphisms.specMap_comp, he]

theorem galoisTwist_comp_morphism_point (h : IsAlgebraicPointMap φ) {g : absoluteGaloisGroup K} {g' : absoluteGaloisGroup F} (hg : g.1 = g'.1) (P : GeometricPoint2 A) :
    pointToPullback (RingHom.id AlgNumbers) (id_comp_algebra_map K) (g • P) ≫ slotDegree A g ≫ pointMapMorphism h = (g' • φ P).schemeHom := by
  rw [← Category.assoc, basePoint_comp_galoisTwist g (e' := g.1) rfl (id_comp_algebra_map K) (galois_comp_algebra_map g)]
  exact congrArg CoordinateFamily.schemeHom ((ext_map_eq_map h (galois_comp_algebra_map g) (hg ▸ galois_comp_algebra_map g') P).trans (by
    apply CoordinateFamily.ext
    change specMap2 _ ≫ _ = specMap2 _ ≫ _
    rw [hg]))

theorem galoisTwist_morphism_comp_structure (h : IsAlgebraicPointMap φ) {g : absoluteGaloisGroup K} {g' : absoluteGaloisGroup F} (hg : g.1 = g'.1) :
    (slotDegree A g ≫ pointMapMorphism h) ≫ B.X.hom = pullback.snd _ _ ≫ specMap2 (algebraMap F AlgNumbers) := by
  rw [Category.assoc, morphism_comp_structure, slotDegree, pullback.lift_snd_assoc, Category.assoc, PointMorphisms.specMap_comp, hg,
    galois_comp_algebra_map]

end Hypotheses.GeometricBaseChange
