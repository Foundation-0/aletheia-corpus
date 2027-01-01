import Goldberg.Atomic

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

variable {α : Type}

theorem Diagrams.truth [Fintype α] (d : Diagrams D A) (a : p ∈ A) (b : q ∈ A)
    (s : occurs I R p) (t : occurs I R q) {f : α → Z}
    (u : InModel (region p) f) (v : InModel (region q) f) (φ : Form α) :
    Holds (spaceOf D p) φ (location D p ∘ f) ↔ Holds (spaceOf D q) φ (location D q ∘ f) := by
  let e := Fintype.equivFin α
  have h := d.compat _ a _ b (s.compat t) _ (f ∘ e.symm) (fun _ => u _) (fun _ => v _) (rename e φ)
  have k (g : Z → Z) : (g ∘ (f ∘ e.symm)) ∘ e = g ∘ f := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  unfold Holds at h
  rw [sat_rename,sat_rename,k,k] at h
  exact h

theorem bind_apply {β : Type} (g : Z → Z) (x : Z) (f : β → Z) :
    bindVar (g x) (g ∘ f) = g ∘ bindVar x f := by
  funext i
  cases i <;> rfl


namespace Realizes
variable (re : Realizes D A I R)
include re

theorem elementary [fa : Fintype α] (φ : Form α) {f : α → Z} (a : p ∈ A) (s : occurs I R p)
    (u : InModel (region p) f) :
    Holds (spaceOf D p) φ (location D p ∘ f) ↔
      Holds (lengthOf D I R) φ (score D I R ∘ f) := by
  induction φ generalizing p fa with
  | eq i j => exact re.coincide a s (u i) (u j)
  | mem i j => exact re.contain a s (u j) (u i)
  | pred i => exact Iff.rfl
  | neg φ ih => exact (ih a s u).not
  | conj φ ψ h g => exact and_congr (h a s u) (g a s u)
  | ex φ ih =>
    constructor
    · rintro ⟨x,h,e⟩
      obtain ⟨y,b,rfl⟩ := ((re.diagrams.sound _ a).1.range _).mp h
      refine ⟨_,(re.result.range _).mpr ⟨_,s.1 b,rfl⟩,?_⟩
      change Holds _ φ (bindVar (score D I R y) (score D I R ∘ f))
      change Holds (spaceOf D p) φ (bindVar (location D p y) (location D p ∘ f)) at e
      rw [bind_apply] at e ⊢
      exact (ih a s (by rintro (_|i); exact b; exact u i)).mp e
    rintro ⟨x,h,e⟩
    obtain ⟨y,b,rfl⟩ := (re.result.range _).mp h
    obtain ⟨q,c,v,t⟩ := re.together (f := bindVar y f) (by rintro (_|i); exact b; exact s.1 (u i))
    apply (re.diagrams.truth a c s t u (fun i => v (some i)) (.ex φ)).mpr
    refine ⟨_,(re.diagrams.sound _ c).on (v none),?_⟩
    change Holds (spaceOf D q) φ (bindVar (location D q y) (location D q ∘ f))
    change Holds _ φ (bindVar (score D I R y) (score D I R ∘ f)) at e
    rw [bind_apply] at e ⊢
    exact (ih c t v).mpr e

end Realizes

end
end VerificationMaster.Goldberg
