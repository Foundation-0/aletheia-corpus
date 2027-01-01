import Goldberg.ReachLevels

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

namespace CoveredLevels
variable (cl : CoveredLevels N Y J G)
include cl

theorem any : ∃ M X I H f, Over M X I H N Y J G f ∧ Chronicle M X I H := by
  obtain ⟨_,_,_,_,_,g,h,_⟩ := cl (Fin 0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨_,_,_,_,_,g,h⟩

theorem ledger : Ledger N Y J G := by
  obtain ⟨M,X,I,H,f,u,t⟩ := cl.any
  have e := u.passage.elem
  have b := u.passage.target
  have j : J ∈ N := u.time ▸ e.maps t.time
  refine ⟨b,u.seed ▸ e.maps t.seed,j,u.book ▸ e.maps t.book,
    u.time ▸ (u.passage.ordinal t.time).mp t.ord,
    u.book ▸ e.unique t.trans b t.book t.unique,?_⟩
  intro i l
  obtain ⟨_,_,_,_,_,v,w,k,c,_,_,rfl,_⟩ := cl.pair (b _ j l) j
  have g := (v.minute c).mpr l
  rw [← v.read g,← v.book]
  exact v.passage.elem.entry w.trans b w.book (w.lines _ g)

theorem rest (a : i ∈ J) (b : j ∈ i) (e : Construct.Definable (ev G j) ∅ B) :
    B ∈ ev G i := by
  have u := cl.ledger
  have r := u.ord.mem_trans b a
  obtain ⟨n,φ,v,y,z⟩ := defined_iff.mp e
  have g := Limit.in_bind (u.display a) (Limit.in_bind (u.display r)
    (show InModel N v from fun k => u.trans _ (u.old r) (y k)))
  obtain ⟨M,X,I,H,f,w,h,t,l,q⟩ := cl _ _ g
  let p := t none
  let s := t (some none)
  let d := t ∘ some ∘ some
  have m : f p = i := congrFun q none
  have o : f s = j := congrFun q (some none)
  have k : f ∘ d = v := funext fun k => congrFun q (some (some k))
  subst i j v
  exact w.realize_subset h ((w.minute (l none)).mpr a) (l (some none)) b φ d
    (fun k => l (some (some k))) y z

theorem chronicle : Chronicle N Y J G := by
  have u := cl.ledger
  apply u.build
  intro i a x
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,w,h,j,b,y,c,rfl,rfl⟩ := cl.pair (u.display a) (u.trans _ (u.old a) e)
    exact w.entry h ((w.minute b).mpr a) c e
  rintro (k|⟨j,b,e⟩)
  · obtain ⟨_,_,_,_,_,w,h,j,b,y,c,rfl,rfl⟩ := cl.pair (u.display a) (u.trans _ u.seed k)
    exact w.realize h ((w.minute b).mpr a) c k
  exact cl.rest a b e
end CoveredLevels

end
end VerificationMaster.Goldberg
