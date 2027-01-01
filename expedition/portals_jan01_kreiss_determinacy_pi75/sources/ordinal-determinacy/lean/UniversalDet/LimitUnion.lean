import UniversalDet.LimitOrder

/-!
# Descent of the actual bounded-order presentation

The same two syntax trees are interpreted on the collapsed stage.
For a bounded set of conditions the covering block is reflected as an
existential statement. The particular upper witness need not be named.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing

variable {M N P R A S U D : Z} {π : Z → Z} {s : Presentation}

theorem cover_code (s : Presentation) :
    Expressible (fun W (v : Fin 1 → Z) =>
      ∃ A ∈ W, ∃ S ∈ W, s.block W A S (v 0)) := by
  unfold Presentation.block Presentation.stage Presentation.le
  repeat' first
    | apply Presentation.binary_code
    | apply Expressible.member
    | apply Expressible.conj
    | apply Expressible.bound
    | apply Expressible.boundedAll
    | apply Expressible.impl

theorem binary_down (e : Elementary (fun _ => False) M N π) (m : M.IsTransitive)
    (n : N.IsTransitive) (φ : Form (Forcing.Two Empty)) (ha : A ∈ M) (hs : S ∈ M) :
    Presentation.binary φ M A S ↔ Presentation.binary φ N (π A) (π S) := by
  let v := ![A,S]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact ha
    · exact hs
  exact (Presentation.binary_code φ 0 1).transfer e m n v hv

namespace Map
variable (e : Map M N π)
include e

theorem initial (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M)
    (u : UnionOrder s (π D) (π P) (π R))
    (ha : A ∈ D) (hs : S ∈ D) (stage : s.stage D A S) :
    GroundOrder D A S ∧ Projection P R A S := by
  have ed := Iteration.restriction e.elem e.left e.right hd
  have st : s.stage (π D) (π A) (π S) :=
    (binary_down ed (e.tr hd u.model.trans) u.model.trans s.stages ha hs).mp stage
  obtain ⟨o,p⟩ := u.initial _ (ed.maps ha) _ (ed.maps hs) st
  have hm := e.left _ hd ha
  have hn := e.left _ hd hs
  exact ⟨(e.laws_down hm hn (laws o)).order ha hs,e.project hp hr hm hn p⟩

theorem union (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M)
    (o : Laws (π P) (π R)) (u : UnionOrder s (π D) (π P) (π R)) :
    UnionOrder s D P R := by
  have ed := Iteration.restriction e.elem e.left e.right hd
  have sub := (e.subset hp hd).mpr u.small
  have m := e.zf hd u.model
  have l (p : Z) (h : p ∈ D) (q : Z) (k : q ∈ D) : s.le D p q ↔ relates R p q := by
    exact (binary_down ed m.trans u.model.trans s.order h k).trans
      ((u.order _ (ed.maps h) _ (ed.maps k)).trans
        (e.link (e.left _ hd h) (e.left _ hd k) hr).symm)
  refine ⟨m,sub,l,?_,fun _ ha _ hs => e.initial hd hp hr u ha hs⟩
  intro B hb
  obtain ⟨A,ha,S,hs,st,cover⟩ := u.cover _ (ed.maps hb)
  have ex : ∃ A ∈ D, ∃ S ∈ D, s.block D A S B := by
    apply ((cover_code s).transfer ed m.trans u.model.trans (fun _ => B) (fun _ => hb)).mpr
    refine ⟨_,ha,_,hs,st,?_⟩
    intro r h rel
    have hm := u.model.trans _ (ed.maps hb) h
    exact cover r h (pair_mem_prod.mp (o.1 ((u.order _ hm _ hm).mp rel))).1
  obtain ⟨X,hX,Y,hY,t,c⟩ := ex
  refine ⟨X,hX,Y,hY,t,?_⟩
  intro r h k
  exact c r h ((l _ (sub k) _ (sub k)).mpr ((e.laws_down hp hr o).2.1 r k))

/-- Ordinary Separation in the high source follows by elementarity
from any sufficiently large full rank. -/
theorem sep (h : Separates N) : Separates M := by
  intro k p v hv x hx
  have a : Down.Sep p M v :=
    ((Down.code_sep p).transfer e.elem e.left e.right v hv).mpr (by
      intro y hy
      exact ⟨_,h k p (π ∘ v) (fun i => e.elem.maps (hv i)) y hy,fun _ _ => mem_sep⟩)
  obtain ⟨b,hb,eq⟩ := a _ hx
  have he : b = x.sep (fun y => Holds M p (bindVar y v)) := by
    ext y
    rw [mem_sep]
    exact ⟨fun hy => (eq _ (e.left _ hb hy)).mp hy,fun hy => (eq _ (e.left _ hx hy.1)).mpr hy⟩
  exact he ▸ hb

theorem through (sep : Separates M)
    (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M)
    (o : Laws (π P) (π R)) (u : UnionOrder s (π D) (π P) (π R))
    {p : Z} (h : p ∈ P) : ∃ g, Presented s M D g P R ∧ p ∈ g := by
  have l := e.order_down hp hr o
  obtain ⟨g,gen,hg⟩ := Forcing.through e.count ⟨D,hd⟩ (fun _ hx => e.left _ hp hx)
    (le := relates R) l.refl (fun _ _ _ _ _ _ => l.trans _ _ _) h
  exact ⟨g,⟨e.left,sep,hd,l,gen,e.union hd hp hr o u⟩,hg⟩

end Map

theorem projected {g : Z} (u : Presented s M D g P R)
    (hu : U ∈ M) (ha : A ∈ M) (hs : S ∈ M) (l : Laws A S)
    (small : UnionOrder s U A S) (p : Projection P R A S) :
    Presented s M U (g ∩ A) A S :=
  ⟨u.trans,u.sep,hu,l.order ha hs,p.generic u.trans u.sep u.order (fun _ h => h) u.generic,small⟩

end
end UniversalDet.Limit
