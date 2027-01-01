import Foundations.SubtowerRestrict

/-! Reflect the order and its dense sets along a small embedding.
The reflected conditions are fixed. Compatibility in the large
forcing therefore implies compatibility in the small one. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
open Limit.OrderTest

structure Slice (w : Focus M κ η ζ) (Q S : Z) : Prop where
  carrier : Q ∈ rankIn M η
  relation : S ∈ rankIn M η
  points : w.j Q = space M κ
  steps : w.j S = Tower.order M κ

namespace Slice
variable {w : Focus M κ η ζ} (l : Slice w Q S)
include l

theorem point (hp : p ∈ Q) : w.j p = p ∧ p ∈ space M κ := by
  have k := w.d.trans _ l.carrier hp
  have a := (w.e.mem k l.carrier).mp hp
  rw [l.points] at a
  have e := w.back _ k (mem_sep.mp a).1
  exact ⟨e,e ▸ a⟩

theorem step (hp : p ∈ Q) (hq : q ∈ Q) :
    relates S p q ↔ relates (Tower.order M κ) p q := by
  have x := w.d.trans _ l.carrier hp
  have y := w.d.trans _ l.carrier hq
  have e := w.e.mem (w.d.ordered x y) l.relation
  rw [w.e.ordered w.d.trans w.v.trans x y (w.d.ordered x y),
    (l.point hp).1,(l.point hq).1,l.steps] at e
  exact e

theorem reflects : Reflects (space M κ) (Tower.order M κ) Q := by
  refine ⟨fun _ h => (l.point h).2,?_⟩
  intro p hp q hq r
  have c : Expressible (fun _ (v : Fin 4 → Z) => Common (v 0) (v 1) (v 2) (v 3)) := by
    unfold Common
    firstOrder
  have t : Common Q S p q ↔ Common (w.j Q) (w.j S) (w.j p) (w.j q) :=
    c.transfer w.e w.d.trans w.v.trans ![Q,S,p,q] (by
      intro i; fin_cases i; exact l.carrier; exact l.relation
      exact w.d.trans _ l.carrier hp; exact w.d.trans _ l.carrier hq)
  rw [l.points,l.steps,(l.point hp).1,(l.point hq).1] at t
  obtain ⟨x,hx,u,v⟩ := t.mpr r
  exact ⟨_,hx,(l.step hx hp).mp u,(l.step hx hq).mp v⟩

theorem opens_image (hd : D ∈ openSets M Q (induced (Tower.order M κ) Q)) :
    D ∈ rankIn M η ∧ w.j D ∈ opens M κ := by
  obtain ⟨d,h⟩ := openSets_iff.mp hd
  have t := Cross.subset_in l.carrier d (fun _ k => h.1 _ k)
  have e : Dense (fun p => p ∈ Q) (relates S) D := by
    refine ⟨h.1,?_,?_⟩
    · intro q hq
      obtain ⟨p,hp,r⟩ := h.2.1 q hq
      exact ⟨_,hp,(l.step (h.1 _ hp) hq).mpr (Successor.imposed.mp r).1⟩
    intro q hq p hp r
    exact h.2.2 q hq p hp (Successor.imposed.mpr ⟨(l.step hp (h.1 _ hq)).mp r,hp,h.1 _ hq⟩)
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
      Dense (fun p => p ∈ v 0) (relates (v 1)) (v 2)) := by
    unfold Dense relates
    firstOrder
  have a : Dense (fun p => p ∈ w.j Q) (relates (w.j S)) (w.j D) :=
    (c.transfer w.e w.d.trans w.v.trans ![Q,S,D] (by
      intro i; fin_cases i; exact l.carrier; exact l.relation; exact t)).mp e
  rw [l.points,l.steps] at a
  exact ⟨t,openSets_iff.mpr ⟨low (w.e.maps t),a⟩⟩

end Slice

end
end UniversalDet.Foundations.Subtower
