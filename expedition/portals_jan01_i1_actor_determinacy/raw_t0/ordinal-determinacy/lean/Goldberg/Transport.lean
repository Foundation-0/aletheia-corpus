import Goldberg.Elementary

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

structure Passage (M N : Z) (f : Z → Z) : Prop where
  source : M.IsTransitive
  target : N.IsTransitive
  elem : Elementary (fun _ => False) M N f

namespace Passage
variable (ps : Passage M N f)
include ps

theorem truth [Fintype α] (φ : Form α) (t : InModel M d') :
    Holds M φ d' ↔ Holds N φ (f ∘ d') := by
  let e := Fintype.equivFin α
  have h := ps.elem.2 _ (rename e φ) (d' ∘ e.symm) (fun _ => t _)
  have k : (d' ∘ e.symm) ∘ e = d' := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [sat_rename,sat_rename,k,Function.comp_assoc f,k] at h
  exact h

theorem transfer [Fintype α] {P : Z → (α → Z) → Prop}
    (h : Expressible P) (t : InModel M d') : P M d' ↔ P N (f ∘ d') := by
  obtain ⟨φ,g⟩ := h
  have e := ps.truth φ t
  unfold Holds at e
  rw [g _ ps.source _ _ t,g _ ps.target _ (f ∘ d') (fun i => ps.elem.maps (t i))] at e
  exact e

theorem ordinal (j : x ∈ M) : x.IsOrdinal ↔ (f x).IsOrdinal := by
  have e : Expressible fun _ (v : Fin 1 → Z) => Listing.OrdinalTest (v 0) := by
    unfold Listing.OrdinalTest
    firstOrder
  rw [← Listing.ordinal_iff,← Listing.ordinal_iff]
  exact ps.transfer (d' := fun _ => x) e (fun _ => j)

theorem level [Fintype α] (φ : Form α) (a : X ∈ M) (v : InModel X d') :
    Holds X φ d' ↔ Holds (f X) φ (f ∘ d') := by
  let t := bindVar X d'
  have m : InModel M t := Limit.in_bind a (fun i => ps.source _ a (v i))
  have h := ps.truth (Limit.relativize none some φ) m
  rw [Limit.sat_relativize (ps.source _ a) _ _ _ _ rfl,
    Limit.sat_relativize (ps.target _ (ps.elem.maps a)) _ _ _ _ rfl] at h
  exact h

theorem embed_level (a : X ∈ M) :
    Elementary (fun _ => False) X (f X) f :=
  ⟨fun _ t => (ps.elem.mem (ps.source _ a t) a).mp t,
    fun _ φ _ v => ps.level φ a v⟩
end Passage

end
end VerificationMaster.Goldberg
