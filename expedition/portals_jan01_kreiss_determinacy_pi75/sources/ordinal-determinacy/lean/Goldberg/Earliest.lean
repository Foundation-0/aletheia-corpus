import Goldberg.Origin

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

def CoveredOrigins (φ : Form (Fin 2)) (N Y y T' J G : Z) :=
  ∀ (α : Type) [Fintype α] (v : α → Z), InModel N v →
    ∃ M X z T I H f, Over M X I H N Y J G f ∧ Origin φ M X z T I H ∧ f z = y ∧ f T = T' ∧
      ∃ w : α → Z, InModel M w ∧ f ∘ w = v

namespace CoveredOrigins
variable (cl : CoveredOrigins φ N Y y T' J G)
include cl

theorem levels : CoveredLevels N Y J G := by
  intro α i v u
  obtain ⟨_,_,_,_,_,_,_,o,h,_,_,b⟩ := cl α v u
  exact ⟨_,_,_,_,_,o,h.toChronicle,b⟩

theorem locate (a : x ∈ N) :
    ∃ M X z T I H f, Over M X I H N Y J G f ∧ Origin φ M X z T I H ∧ f z = y ∧ f T = T' ∧
      ∃ w ∈ M, f w = x := by
  obtain ⟨_,_,_,_,_,_,_,o,h,b,c,w,v,e⟩ := cl (Fin 1) (fun _ => x) (fun _ => a)
  exact ⟨_,_,_,_,_,_,_,o,h,b,c,_,v 0,congrFun e 0⟩

theorem graph : G = graphOn J (ev G) := by
  have h := cl.levels.ledger
  apply subset_antisymm
  · intro u e
    obtain ⟨_,_,_,_,_,_,_,ov,b,_,_,w,t,rfl⟩ := cl.locate (h.trans _ h.book e)
    have k := (ov.passage.elem.mem t b.book).mpr (by rwa [ov.book])
    rw [b.graph] at k
    obtain ⟨j,l,rfl⟩ := mem_graphOn.mp k
    have p := ov.passage.elem.ordered b.trans h.trans (b.display l) (b.old l) t
    rw [p]
    exact pair_graphOn.mpr ⟨(ov.minute (b.display l)).mp l,ov.read l⟩
  intro z u
  obtain ⟨i,l,rfl⟩ := mem_graphOn.mp u
  exact h.lines _ l

theorem bare : Bare N J G := by
  intro L l j h x a
  obtain ⟨_,_,_,_,_,_,_,ov,b,_,_,w,t,rfl⟩ := cl.locate a
  exact ov.passage.rooted b.bare b.time b.book l (by rwa [ov.time]) (by rwa [ov.book]) t

theorem origin : Origin φ N Y y T' J G := by
  have h := cl.levels.chronicle
  obtain ⟨M,X,z,T,I,H,f,ov,b,c,d,_⟩ := cl.locate h.time
  have e := ov.passage.elem
  have t : T' ∈ N := d ▸ e.maps (b.display b.top)
  refine ⟨h,?_,?_,cl.graph,cl.bare,?_,?_⟩
  · rw [←c,←ov.seed]
    exact (e.mem (b.trans _ b.seed b.input) b.seed).mp b.input
  · have v : Expressible (fun _ (w : Fin 2 → Z) => w 1 ∈ w 0 ∧ (∀ a ∈ w 1, a ∈ w 0) ∧
        (∀ a ∈ w 0, a = w 1 ∨ a ∈ w 1)) := by
      firstOrder
    have r := ov.passage.transfer (d' := ![I,T]) v (by
      intro i; fin_cases i; exact b.time; exact b.display b.top)
    rw [←ov.time,←d]
    have k : f T ∈ f I ∧ (∀ a ∈ f T, a ∈ f I) ∧ (∀ a ∈ f I, a = f T ∨ a ∈ f T) := by
      apply r.mp
      change T ∈ I ∧ (∀ a ∈ T, a ∈ I) ∧ (∀ a ∈ I, a = T ∨ a ∈ T)
      rw [b.index]
      exact ⟨mem_insert _ _,fun _ a => mem_insert_of_mem _ a,fun _ a => mem_insert_iff.mp a⟩
    ext a
    rw [mem_insert_iff]
    exact ⟨k.2.2 _,fun u => u.elim (fun l => l.symm ▸ k.1) (k.2.1 _)⟩
  · rw [←c,←d]
    exact (ov.enters b.top b.input).mp b.success
  intro i j u
  obtain ⟨_,_,_,_,_,_,_,p,q,r,s,a,l,g⟩ := cl.locate (h.trans _ t j)
  have k := (p.passage.elem.mem l (q.display q.top)).mpr (by rwa [g,s])
  exact q.minimal _ k ((p.enters (q.ord.mem_trans k q.top) q.input).mpr (by rwa [r,g]))
end CoveredOrigins

end
end VerificationMaster.Goldberg
