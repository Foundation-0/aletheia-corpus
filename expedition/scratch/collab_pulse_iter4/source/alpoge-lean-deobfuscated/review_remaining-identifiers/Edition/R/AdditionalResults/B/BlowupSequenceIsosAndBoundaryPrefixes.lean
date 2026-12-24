/- Reading edition
Defines blowup sequence isomorphisms over fixed and isomorphic bases, proves strict
transforms preserve unit ideals, and cancels final nonunit entries from equivalent
boundary prefixes.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.A.AppendSequenceIsomorphism
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem strict_transform_ideal_top2 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    strictTransformIdeal f Z ⊤ = ⊤ := by
  have h := comap_le_strict_transform_ideal f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ strictTransformIdeal f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem BlowupSequenceData.strict_transform_top {X : Scheme.{u}} (d : BlowupSequenceData X) (i : ℕ) :
    d.strictTransformAt i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [BlowupSequenceData.strict_transform_zero]
      simp
  | succ i ih =>
      rw [BlowupSequenceData.strict_transform_succ, ih, strict_transform_ideal_top2]

structure BlowupSequenceData.SequenceIso {X : Scheme.{u}} (s₁ s₂ : BlowupSequenceData X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  homComp : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  forwardCompat : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  inverseCompat : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def BlowupSequenceData.SequenceIso.lastIso {X : Scheme.{u}} {s₁ s₂ : BlowupSequenceData X} (e : s₁.SequenceIso s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem comap_center_refl {X : Scheme.{u}} (s : BlowupSequenceData X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def BlowupSequenceData.reflSequenceIso {X : Scheme.{u}} (s : BlowupSequenceData X) : s.SequenceIso s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  homComp := by rw [Iso.refl_hom, Category.id_comp]
  forwardCompat := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  inverseCompat := fun i _ => comap_center_refl s i

structure BlowupSequenceData.SequenceIsoOver {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : BlowupSequenceData Y₁) (t₂ : BlowupSequenceData Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  homComp : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  forwardCompat : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  inverseCompat : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def BlowupSequenceData.SequenceIso.toSequenceIsoOver2 {X : Scheme.{u}} {s₁ s₂ : BlowupSequenceData X}
    (e : s₁.SequenceIso s₂) : BlowupSequenceData.SequenceIsoOver (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  homComp := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.homComp
  forwardCompat := e.forwardCompat
  inverseCompat := e.inverseCompat

private theorem remove_unit_ideals_nil {X : Scheme.{u}} :
    ResolutionProblem.removeUnitIdeals ([] : List X.IdealSheafData) = [] := rfl

private theorem remove_unit_ideals_cons_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals ((⊤ : X.IdealSheafData) :: L)
      = ResolutionProblem.removeUnitIdeals L := by
  simp [ResolutionProblem.removeUnitIdeals]

private theorem remove_unit_ideals_cons_of_ne_top {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals (D :: L) = D :: ResolutionProblem.removeUnitIdeals L := by
  simp [ResolutionProblem.removeUnitIdeals, h]

private theorem remove_unit_ideals_singleton {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    ResolutionProblem.removeUnitIdeals [D] = [D] := by
  rw [remove_unit_ideals_cons_of_ne_top h, remove_unit_ideals_nil]

theorem ResolutionProblem.boundary_equiv_take_succ_cancel {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : ResolutionProblem.BoundaryEquiv (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    ResolutionProblem.BoundaryEquiv (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [ResolutionProblem.boundary_equiv_iff] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, ResolutionProblem.remove_unit_ideals_append, ResolutionProblem.remove_unit_ideals_append,
    remove_unit_ideals_singleton h₁, remove_unit_ideals_singleton h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [ResolutionProblem.boundary_equiv_iff]
    exact hA
  · simpa using hB

theorem ResolutionProblem.not_boundary_equiv_nil_take_succ {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ ResolutionProblem.BoundaryEquiv ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro hHyp
  rw [ResolutionProblem.boundary_equiv_iff] at hHyp
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, ResolutionProblem.remove_unit_ideals_append, remove_unit_ideals_singleton h,
    remove_unit_ideals_nil] at hHyp
  have hlen := congrArg List.length hHyp
  simp [List.length_append] at hlen

end SchemeGeometry

end
