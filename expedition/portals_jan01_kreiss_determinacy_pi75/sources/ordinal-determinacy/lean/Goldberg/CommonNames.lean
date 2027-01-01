import Goldberg.Dictionary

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

variable {φ : Form (Fin 2)} {T' : Z}

variable {dd : Dictionary}

structure CollectionOf (φ : Form (Fin 2)) (z : Z) (dd : Dictionary) (D A : Z) : Prop where
  model : ModelsZF D
  old : A ∈ D
  diagrams : Diagrams D A
  localRead : ∀ p ∈ A, Reading φ z dd (spaceOf D p) (region p) (location D p)

structure Joined (φ : Form (Fin 2)) (z : Z) (dd : Dictionary) (D A J K I R : Z) : Prop where
  family : CollectionOf φ z dd D A
  assembled : Assembled D J K A I R

namespace Joined
variable (jc : Joined φ z dd D A J K I R)
include jc

theorem realizes : Realizes D A I R :=
  jc.assembled.realizes jc.family.model jc.family.diagrams

theorem extends_piece (a : p ∈ A) (s : occurs I R p) :
    ∃ f, Passage (spaceOf D p) (lengthOf D I R) f ∧ f z = z ∧
      ∀ x ∈ region p, f (location D p x) = score D I R x := by
  have m := jc.family.model
  have t := jc.realizes
  have j := (region_fn m).val (m.trans _ jc.family.old a)
  obtain ⟨F,_,g,h⟩ := t.maps m j a s
  have q : Passage (spaceOf D p) (lengthOf D I R) (ev F) :=
    ⟨(t.diagrams.sound _ a).1.trans,t.result.trans,g⟩
  have v := jc.family.localRead _ a
  have u := v.first
  have e := u.trans _ u.seed
  exact ⟨_,q,q.real (e v.numbers) (e u.input) (v.reals _ u.input),h⟩

theorem tuple {α : Type} [Fintype α] (v : α → Z) (t : InModel (lengthOf D I R) v) :
    ∃ p ∈ A, occurs I R p ∧ ∃ w : α → Z, InModel (region p) w ∧ score D I R ∘ w = v := by
  choose w a e using fun i => (jc.realizes.result.range _).mp (t i)
  obtain ⟨_,b,h,c⟩ := jc.assembled.contains a
  exact ⟨_,b,c,w,h,funext e⟩

theorem origins : CoveredOrigins φ (lengthOf D I R) (score D I R dd.base) z
    (score D I R dd.top) (score D I R dd.extent) (score D I R dd.list) := by
  intro α h v t
  obtain ⟨p,a,s,w,b,e⟩ := jc.tuple v t
  obtain ⟨f,g,k,y⟩ := jc.extends_piece a s
  have u := jc.family.localRead _ a
  refine ⟨_,_,_,_,_,_,f,⟨g,u.first.toLedger,y _ u.seed,y _ u.domain,y _ u.history⟩,
    u.first,k,y _ u.high,location D p ∘ w,fun i => (jc.family.diagrams.sound _ a).on (b i),?_⟩
  exact (funext fun i => y _ (b i) : f ∘ (location D p ∘ w) = score D I R ∘ w).trans e

end Joined

end
end VerificationMaster.Goldberg
