/- Reading edition
Defines the data of a marked blowup stage and proves that concatenating sequences
preserves stage properties invariant under scheme isomorphisms.
-/

import Mathlib
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure MarkedBlowupStage (k : Type u) [Field k] where
  scheme3 : Scheme.{u}
  ideal : scheme3.IdealSheafData
  boundary : List scheme3.IdealSheafData
  structureMap2 : scheme3 ⟶ Spec (CommRingCat.of k)
  center : scheme3.IdealSheafData

private theorem comap_iso_hom_inv {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace MarkedBlowupStage

variable {k : Type u} [Field k]

def transport (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) : MarkedBlowupStage k where
  scheme3 := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  structureMap2 := e.hom ≫ D.structureMap2
  center := D.center.comap e.hom

@[simp]
theorem transport_scheme (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).scheme3 = A := rfl

@[simp]
theorem transport_ideal (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem transport_boundary (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem transport_structure_map (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).structureMap2 = e.hom ≫ D.structureMap2 := rfl

@[simp]
theorem transport_center (D : MarkedBlowupStage k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).center = D.center.comap e.hom := rfl

private theorem mk_congr3 {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (MarkedBlowupStage.mk A I B f C : MarkedBlowupStage K) = MarkedBlowupStage.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem transport_refl (D : MarkedBlowupStage k) : D.transport (Iso.refl D.scheme3) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact mk_congr3 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end MarkedBlowupStage

def IsIsoInvariant {k : Type u} [Field k] (P : MarkedBlowupStage.{u} k → Prop) : Prop :=
  ∀ (D : MarkedBlowupStage.{u} k) (A : Scheme.{u}) (e : A ≅ D.scheme3), P D → P (D.transport e)

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def stage5 (s : MarkedBlowupSequenceData p I m E) (i : ℕ) : MarkedBlowupStage.{u} k where
  scheme3 := s.toBlowupSequenceData.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  structureMap2 := s.proj i ≫ p
  center := s.toBlowupSequenceData.center i

@[simp]
theorem stage_scheme (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).scheme3 = s.toBlowupSequenceData.obj i := rfl

@[simp]
theorem stage_ideal (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).ideal = s.ideal i := rfl

@[simp]
theorem stage_boundary (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).boundary = s.boundary i := rfl

@[simp]
theorem stage_structure_map (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).structureMap2 = s.proj i ≫ p := rfl

@[simp]
theorem stage_center (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).center = s.toBlowupSequenceData.center i := rfl

private theorem transport_stage_eq_of_index_eq {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : MarkedBlowupSequenceData q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toBlowupSequenceData.obj a) (h2 : Z = d.toBlowupSequenceData.obj b) :
    (d.stage5 a).transport (eqToIso h1) = (d.stage5 b).transport (eqToIso h2) := by
  subst hab
  rfl

variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))

theorem append_stage_of_lt (hinv : IsoTransportAxioms.{u}) {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.append4 t hinv).stage5 i =
      (s.stage5 i).transport (eqToIso (appendedSequence_obj_of_le s t (le_of_lt h))) := by
  have hle : i ≤ s.toBlowupSequenceData.length := le_of_lt h
  have h1 : s.appendIdeal t i =
      (s.ideal i).comap (eqToHom (appendedSequence_obj_of_le s t hle)) :=
    appendIdeal_of_le s t hle
  have h2 : s.appendBoundary t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (appendedSequence_obj_of_le s t hle))) :=
    appendBoundary_of_le s t hle
  have h3 : s.appendProj t i ≫ p =
      eqToHom (appendedSequence_obj_of_le s t hle) ≫ (s.proj i ≫ p) := by
    rw [appendProj_of_le s t hle, Category.assoc]
  have h4 : (s.appendedSequence t).center i =
      (s.toBlowupSequenceData.center i).comap (eqToHom (appendedSequence_obj_of_le s t hle)) :=
    appendedSequence_center_of_lt s t h
  exact MarkedBlowupStage.mk_congr3 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem append_stage_at_join (hinv : IsoTransportAxioms.{u}) :
    (s.append4 t hinv).stage5 s.toBlowupSequenceData.length =
      ((t.stage5 0).transport t.toBlowupSequenceData.isoZero.symm).transport
        (eqToIso (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))) := by
  have h1 : s.appendIdeal t s.toBlowupSequenceData.length =
      ((t.ideal 0).comap t.toBlowupSequenceData.isoZero.inv).comap
        (eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))) := by
    rw [appendIdeal_of_le s t (le_refl s.toBlowupSequenceData.length), t.boundary5, comap_iso_hom_inv]
  have h2 : s.appendBoundary t s.toBlowupSequenceData.length =
      ((t.boundary 0).map (fun J => J.comap t.toBlowupSequenceData.isoZero.inv)).map
        (fun J => J.comap (eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length)))) := by
    rw [appendBoundary_of_le s t (le_refl s.toBlowupSequenceData.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, comap_iso_hom_inv]
  have h3 : s.appendProj t s.toBlowupSequenceData.length ≫ p =
      eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length)) ≫
        (t.toBlowupSequenceData.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toBlowupSequenceData.length ≫ p))) := by
    rw [appendProj_of_le s t (le_refl s.toBlowupSequenceData.length), t.proj_zero]
    simp
  have h4 : (s.appendedSequence t).center s.toBlowupSequenceData.length =
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv).comap
        (eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))) :=
    appendedSequence_center_at_length s t
  exact MarkedBlowupStage.mk_congr3 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem append_stage_of_gt (hinv : IsoTransportAxioms.{u}) {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.append4 t hinv).stage5 i =
      (t.stage5 (i - s.toBlowupSequenceData.length)).transport
        (eqToIso (appendedSequence_obj_of_gt s t h)) := by
  have h1 : s.appendIdeal t i =
      (t.ideal (i - s.toBlowupSequenceData.length)).comap (eqToHom (appendedSequence_obj_of_gt s t h)) :=
    appendIdeal_of_gt s t h
  have h2 : s.appendBoundary t i =
      (t.boundary (i - s.toBlowupSequenceData.length)).map
        (fun J => J.comap (eqToHom (appendedSequence_obj_of_gt s t h))) :=
    appendBoundary_of_gt s t h
  have h3 : s.appendProj t i ≫ p =
      eqToHom (appendedSequence_obj_of_gt s t h) ≫
        (t.proj (i - s.toBlowupSequenceData.length) ≫ (s.proj s.toBlowupSequenceData.length ≫ p)) := by
    rw [appendProj_of_gt s t h]
    simp only [Category.assoc]
  have h4 : (s.appendedSequence t).center i =
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length)).comap
        (eqToHom (appendedSequence_obj_of_gt s t h)) :=
    appendedSequence_center_of_gt s t h
  exact MarkedBlowupStage.mk_congr3 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem append_stage_final_of_pos (hinv : IsoTransportAxioms.{u}) (h : 0 < t.toBlowupSequenceData.length) :
    (s.append4 t hinv).stage5 ((s.append4 t hinv).toBlowupSequenceData.length) =
      (t.stage5 t.toBlowupSequenceData.length).transport
        (eqToIso (appendedSequence_obj_total s t h)) := by
  have hgt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := by omega
  have key : (s.append4 t hinv).stage5 (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      (t.stage5 t.toBlowupSequenceData.length).transport
        (eqToIso (appendedSequence_obj_total s t h)) := by
    rw [append_stage_of_gt s t hinv hgt]
    exact transport_stage_eq_of_index_eq t (by omega) _ _
  exact key

theorem append_preserves_stage_property (hinv : IsoTransportAxioms.{u}) (P : MarkedBlowupStage.{u} k → Prop)
    (hP : IsIsoInvariant P)
    (hs : ∀ i < s.toBlowupSequenceData.length, P (s.stage5 i))
    (ht : ∀ i < t.toBlowupSequenceData.length, P (t.stage5 i))
    (i : ℕ) (hi : i < (s.append4 t hinv).toBlowupSequenceData.length) :
    P ((s.append4 t hinv).stage5 i) := by
  have hN : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with hlt | heq | hgt
  · rw [append_stage_of_lt s t hinv hlt]
    exact hP (s.stage5 i) _ _ (hs i hlt)
  · subst heq
    rw [append_stage_at_join s t hinv]
    exact hP _ _ _ (hP (t.stage5 0) _ _ (ht 0 (by omega)))
  · rw [append_stage_of_gt s t hinv hgt]
    exact hP (t.stage5 (i - s.toBlowupSequenceData.length)) _ _
      (ht (i - s.toBlowupSequenceData.length) (by omega))

end MarkedBlowupSequenceData

end SchemeGeometry

end
