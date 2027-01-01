import Foundations.ReflectionMap

/-! Compare on the original small supports, transporting just the
values through the elementary embedding. -/
namespace UniversalDet.Foundations.Cross.ReflectionMap
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration
variable {M X U Y F G H K S a t : Z} {κ η ζ : Ord} {w : ReflectionMap M κ η ζ}

structure Trace (w : ReflectionMap M κ η ζ) (X Y F H : Z) : Prop where
  x : X ∈ rankIn M η
  y : Y ∈ rankIn M η
  f : F ∈ rankIn M η
  src : IsFunc (CountableIn M X) Y F
  dst : IsFunc (CountableIn M X) (w.j Y) H
  sends : ∀ {a r}, pair a r ∈ F → pair a (w.j r) ∈ H

namespace Trace
variable (p : w.Trace X Y F H)
include p

theorem lift (h : pair a t ∈ H) : ∃ r ∈ Y, pair a r ∈ F ∧ t = w.j r := by
  obtain ⟨r,hr,_⟩ := p.src.2 a (pair_mem_prod.mp (p.dst.1 h)).1
  exact ⟨_,(pair_mem_prod.mp (p.src.1 hr)).2,hr,isFunc_unique p.dst h (p.sends hr)⟩

theorem wide {Z' : Z} (hz : Z' ∈ rankIn M η) (k : w.j Y ⊆ w.j Z') :
    w.Trace X Z' F H := by
  have sub : Y ⊆ Z' := fun _ h =>
    (w.e.mem (w.d.trans _ p.y h) hz).mpr (k ((w.e.mem (w.d.trans _ p.y h) p.y).mp h))
  exact ⟨p.x,hz,p.f,Companion.widen sub p.src,Companion.widen k p.dst,p.sends⟩

theorem rel_iff {r u : Z} (hr : r ∈ Y) (hu : u ∈ Y) (s : Bool) :
    rel s r u ↔ rel s (w.j r) (w.j u) := by
  have rm := w.d.trans _ p.y hr
  have um := w.d.trans _ p.y hu
  cases s
  · exact or_congr (w.e.mem rm um) (w.inj rm um).symm
  · exact w.e.mem rm um

theorem at_iff (q : w.Trace U Y G K) (s : Bool) (a : Z) :
    CompareAt s X (CountableIn M X) F U (CountableIn M U) G Y a ↔
      CompareAt s X (CountableIn M X) H U (CountableIn M U) K (w.j Y) a := by
  constructor
  · rintro ⟨x,hx,z,hz,i,j,r,hr,u,hu,e,d,l⟩
    have em := fun r (h : r ∈ Y) => (w.e.mem (w.d.trans _ p.y h) p.y).mp h
    exact ⟨_,hx,_,hz,i,j,_,em _ hr,_,em _ hu,p.sends e,q.sends d,(p.rel_iff hr hu s).mp l⟩
  rintro ⟨x,hx,z,hz,i,j,_,_,_,_,e,d,l⟩
  obtain ⟨r,hr,er,rfl⟩ := p.lift e
  obtain ⟨u,hu,eu,rfl⟩ := q.lift d
  exact ⟨_,hx,_,hz,i,j,_,hr,_,hu,er,eu,(p.rel_iff hr hu s).mpr l⟩

theorem sign_iff (hs : S ∈ rankIn M η) (s : Bool) (a : Z) :
    (∃ r ∈ Y, pair a r ∈ F ∧ sign s r S) ↔
      ∃ t ∈ w.j Y, pair a t ∈ H ∧ sign s t (w.j S) := by
  have eq : ∀ r ∈ Y, sign s r S ↔ sign s (w.j r) (w.j S) := by
    intro r h
    have u := w.e.mem (w.d.trans _ p.y h) hs
    cases s
    · exact not_congr u
    exact u
  constructor
  · rintro ⟨r,hr,e,l⟩
    exact ⟨_,(w.e.mem (w.d.trans _ p.y hr) p.y).mp hr,p.sends e,(eq r hr).mp l⟩
  rintro ⟨t,_,h,l⟩
  obtain ⟨r,hr,e,rfl⟩ := p.lift h
  exact ⟨_,hr,e,(eq r hr).mpr l⟩

theorem cmp (q : w.Trace U Y G K) (s : Bool) :
    GHCode.Cmp s (rankIn M η) omegaZ Y (pair X F) (pair U G) ↔
      OnClub M (X ∪ U) ((CountableIn M (X ∪ U)).sep
        (CompareAt s X (CountableIn M X) H U (CountableIn M U) K (w.j Y))) := by
  rw [order w.d s p.x q.x p.f q.f]
  exact iff_of_eq (congrArg (fun z => OnClub M (X ∪ U) ((CountableIn M (X ∪ U)).sep z))
    (funext (fun a => propext (p.at_iff q s a))))

theorem test (hs : S ∈ rankIn M η) (s : Bool) :
    GHCode.Chosen s (rankIn M η) omegaZ Y (pair X F) S ↔
      OnClub M X ((CountableIn M X).sep fun a =>
        ∃ t ∈ w.j Y, pair a t ∈ H ∧ sign s t (w.j S)) := by
  rw [chosen w.d s p.x p.f]
  exact iff_of_eq (congrArg (fun z => OnClub M X ((CountableIn M X).sep z))
    (funext (fun a => propext (p.sign_iff hs s a))))

end Trace
end
end UniversalDet.Foundations.Cross.ReflectionMap
