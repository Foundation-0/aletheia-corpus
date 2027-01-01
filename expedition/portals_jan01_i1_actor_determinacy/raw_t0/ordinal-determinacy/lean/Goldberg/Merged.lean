import Goldberg.CommonNames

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

namespace Joined
variable (jc : Joined φ z dd D A J K I R)
include jc

theorem actual_param (e : x ∈ I) : dd.parameter x ∈ score D I R dd.base := by
  obtain ⟨p,a,s,b,_,_⟩ := jc.realizes.three e e e
  obtain ⟨f,g,_,k⟩ := jc.extends_piece a s
  have u := jc.family.localRead _ a
  have t := u.first
  have v := u.inside _ b
  have h := t.trans _ t.seed
  have j := (g.elem.mem (h v) t.seed).mp v
  rw [g.real (h u.numbers) (h v) (u.reals _ v),k _ u.seed] at j
  exact j

theorem actual_seed (e : x ∈ score D I R dd.base) : x ⊆ omegaZ ∧ ∃ i ∈ I, dd.parameter i = x := by
  have r := jc.realizes
  have k := jc.origins.origin
  obtain ⟨w,h,l⟩ := (r.result.range _).mp (k.trans _ k.seed e)
  obtain ⟨p,a,s,b,_,_⟩ := r.three h h h
  obtain ⟨f,g,_,y⟩ := jc.extends_piece a s
  have u := jc.family.localRead _ a
  have t := u.first
  have j := (r.diagrams.sound _ a).on b
  have v : location D p w ∈ location D p dd.base := by
    rw [g.elem.mem j t.seed,y _ b,y _ u.seed,l]
    exact e
  have q := u.reals _ v
  have i := g.real (t.trans _ t.seed u.numbers) j q
  rw [y _ b,l] at i
  obtain ⟨_,d,c⟩ := u.onto _ v
  exact ⟨i.symm ▸ q,_,s.1 d,c.trans i.symm⟩

theorem reading : Reading φ z dd (lengthOf D I R) I (score D I R) := by
  obtain ⟨_,a,_,s⟩ := jc.assembled.contains (f := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  have u := jc.family.localRead _ a
  obtain ⟨_,t,c⟩ := u.onto _ u.numbers
  refine ⟨s.1 u.seed,s.1 u.high,s.1 u.domain,s.1 u.history,jc.origins.origin,
    c ▸ jc.actual_param (s.1 t),fun _ h => (jc.actual_seed h).1,fun _ j => jc.actual_param j,
    fun _ e => (jc.actual_seed e).2,?_⟩
  intro x h
  obtain ⟨p,b,w,l,_,_⟩ := jc.realizes.three h h h
  obtain ⟨f,g,_,k⟩ := jc.extends_piece b w
  have v := jc.family.localRead _ b
  have e := v.transfers g l
  unfold contextOf at e
  simp only [Function.comp_apply,k _ l,k _ v.seed,k _ v.high,k _ v.domain,k _ v.history] at e
  exact e

end Joined

end
end VerificationMaster.Goldberg
