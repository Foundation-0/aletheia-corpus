import UniversalDet.LimitLift
import UniversalDet.CutTransfer
import UniversalDet.Generic

/-!
# Elementary descent of set orders and projections

Only the exterior carrier changes when a set order is considered in
two transitive universes that both contain its two defining sets.
The laws of the order and of a projection are bounded tests.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code
open Forcing
variable {M N P R A S U : Z} {π : Z → Z}

def Laws (P R : Z) : Prop :=
  R ⊆ prod P P ∧ (∀ p ∈ P, relates R p p) ∧
    ∀ p q t, relates R p q → relates R q t → relates R p t

theorem laws (o : GroundOrder U P R) : Laws P R := ⟨o.domain,o.refl,o.trans⟩

theorem Laws.order (h : Laws P R) (hp : P ∈ U) (hr : R ∈ U) : GroundOrder U P R :=
  ⟨hp,hr,h.1,h.2.1,h.2.2⟩

def Thin (R P : Z) : Prop :=
  ∀ z ∈ R, ∃ p ∈ P, ∃ q ∈ P, z = pair p q

theorem thin_iff : Thin R P ↔ R ⊆ prod P P :=
  ⟨fun h z hz => mem_prod.mpr (h z hz),fun h _ hz => mem_prod.mp (h hz)⟩

def Projects (P R A S : Z) : Prop :=
  (∀ x ∈ A, x ∈ P) ∧
  (∀ p ∈ A, ∀ q ∈ A, relates S p q → relates R p q) ∧
  (∀ p ∈ P, ∃ a ∈ A, relates R p a ∧
    (∀ b ∈ A, relates R p b → relates S a b) ∧
    ∀ b ∈ A, relates S b a → ∃ r ∈ P, relates R r p ∧ relates R r b)

theorem projects_iff : Projects P R A S ↔ Projection P R A S :=
  ⟨fun h => ⟨fun _ hx => h.1 _ hx,h.2.1,h.2.2⟩,
    fun h => ⟨fun _ hx => h.sub hx,h.incl,h.proj⟩⟩

theorem projection_code : Expressible (fun _ (v : Fin 4 → Z) =>
    Projects (v 0) (v 1) (v 2) (v 3)) := by
  unfold Projects relates
  firstOrder

theorem prefix_project (p : Projection P R A S) (o : Laws P R) :
    OrderTest.Projects A S P R := by
  intro x hx
  obtain ⟨a,ha,_,_,lift⟩ := p.proj _ hx
  refine ⟨a,ha,?_⟩
  rintro u hu ⟨b,hb,hbu,hba⟩
  obtain ⟨r,hr,hx',hrb⟩ := lift b hb hba
  exact ⟨r,hr,o.2.2 _ _ _ hrb (p.incl _ hb _ hu hbu),hx'⟩

namespace Map
variable (e : Map M N π)
include e

theorem laws_down (hp : P ∈ M) (hr : R ∈ M) (h : Laws (π P) (π R)) : Laws P R := by
  have p : Expressible (fun _ (v : Fin 2 → Z) => Thin (v 0) (v 1)) := by
    unfold Thin
    firstOrder
  let v := ![R,P]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hr
    · exact hp
  have sub : R ⊆ prod P P :=
    thin_iff.mp ((p.transfer e.elem e.left e.right v hv).mpr (thin_iff.mpr h.1))
  refine ⟨sub,?_,?_⟩
  · intro x hx
    have hm := e.left _ hp hx
    exact (e.link hm hm hr).mpr (h.2.1 _ ((e.elem.mem hm hp).mp hx))
  · intro x y z f g
    have a := e.left _ hr f
    have b := e.left _ hr g
    exact (e.link (fst_in e.left a) (snd_in e.left b) hr).mpr (h.2.2 _ _ _
      (e.elem.entry e.left e.right hr f) (e.elem.entry e.left e.right hr g))

theorem order_down (hp : P ∈ M) (hr : R ∈ M) (h : Laws (π P) (π R)) :
    GroundOrder M P R := (e.laws_down hp hr h).order hp hr

theorem project (hp : P ∈ M) (hr : R ∈ M) (ha : A ∈ M) (hs : S ∈ M)
    (h : Projection (π P) (π R) (π A) (π S)) : Projection P R A S := by
  let v := ![P,R,A,S]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hp
    · exact hr
    · exact ha
    · exact hs
  exact projects_iff.mp ((projection_code.transfer e.elem e.left e.right v hv).mpr
    (projects_iff.mpr h))

end Map
end
end UniversalDet.Limit
