import UniversalDet.SuccessorPromise

/-!
# An order on pairs of conditions and countable sets

The first coordinate becomes stronger while the second grows. Relations
and both coordinate graphs belong to the model even without Choice.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M P R X Y B : Z}

structure Box (M P R X Y B : Z) : Prop where
  base : Base M P R
  letters : X ∈ M
  small : Y ∈ M
  points : B ∈ M
  sub : B ⊆ prod P Y

def pairOrder (P R Y B : Z) :=
  (prod B B).sep fun z => ∃ u ∈ B, ∃ v ∈ B, z = pair u v ∧
    ∃ p ∈ P, ∃ a ∈ Y, ∃ q ∈ P, ∃ b ∈ Y, u = pair p a ∧ v = pair q b ∧
      relates R p q ∧ ∀ x ∈ b, x ∈ a

def outputs (P X Y B : Z) :=
  (prod B X).sep fun z => ∃ u ∈ B, ∃ x ∈ X, z = pair u x ∧
    ∃ p ∈ P, ∃ a ∈ Y, u = pair p a ∧ x ∈ a

namespace Box
variable (h : Box M P R X Y B)
include h

theorem decomp (u : Letter B) :
    ∃ p : Letter P, ∃ a : Letter Y, u.val = pair p.val a.val := by
  obtain ⟨p,hp,a,ha,k⟩ := mem_prod.mp (h.sub u.property)
  exact ⟨⟨p,hp⟩,⟨a,ha⟩,k⟩

def first (u : Letter B) : Letter P := (h.decomp u).choose
def second (u : Letter B) : Letter Y := (h.decomp u).choose_spec.choose
theorem parts (u : Letter B) : u.val = pair (h.first u).val (h.second u).val :=
  (h.decomp u).choose_spec.choose_spec

theorem first_in : letterZ h.first ∈ M := by
  have eq : letterZ h.first = (prod B P).sep fun z => ∃ u ∈ B, ∃ p ∈ P,
      z = pair u p ∧ ∃ y ∈ Y, u = pair p y := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨u,rfl⟩ := mem_range.mp k
      exact ⟨pair_mem_prod.mpr ⟨u.property,(h.first u).property⟩,
        _,u.property,_,(h.first u).property,rfl,_,(h.second u).property,h.parts u⟩
    rintro ⟨_,u,hu,p,_,rfl,y,_,e⟩
    exact mem_range.mpr ⟨⟨u,hu⟩,congrArg (pair u)
      (pair_inj.mp ((h.parts ⟨u,hu⟩).symm.trans e)).1⟩
  rw [eq]
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ u ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair u p ∧
        ∃ y ∈ v (some 2), u = pair p y) := by firstOrder
  exact code.sep h.base.model (h.base.model.product h.points h.base.order.conditions) ![B,P,Y]
    (by intro i; fin_cases i; exact h.points; exact h.base.order.conditions; exact h.small)

theorem second_in : letterZ h.second ∈ M := by
  have eq : letterZ h.second = (prod B Y).sep fun z => ∃ u ∈ B, ∃ y ∈ Y,
      z = pair u y ∧ ∃ p ∈ P, u = pair p y := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨u,rfl⟩ := mem_range.mp k
      exact ⟨pair_mem_prod.mpr ⟨u.property,(h.second u).property⟩,
        _,u.property,_,(h.second u).property,rfl,_,(h.first u).property,h.parts u⟩
    rintro ⟨_,u,hu,y,_,rfl,p,_,e⟩
    exact mem_range.mpr ⟨⟨u,hu⟩,congrArg (pair u)
      (pair_inj.mp ((h.parts ⟨u,hu⟩).symm.trans e)).2⟩
  rw [eq]
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ u ∈ v (some 0), ∃ y ∈ v (some 2), v none = pair u y ∧
        ∃ p ∈ v (some 1), u = pair p y) := by firstOrder
  exact code.sep h.base.model (h.base.model.product h.points h.small) ![B,P,Y]
    (by intro i; fin_cases i; exact h.points; exact h.base.order.conditions; exact h.small)

theorem relation (u v : Letter B) :
    relates (pairOrder P R Y B) u.val v.val ↔
    relates R (h.first u).val (h.first v).val ∧ (h.second v).val ⊆ (h.second u).val := by
  constructor
  · intro k
    obtain ⟨_,_,_,_,e,p,_,a,_,q,_,b,_,ep,eq,hp,ha⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((h.parts u).symm.trans ep)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((h.parts v).symm.trans eq)
    exact ⟨hp,fun _ e => ha _ e⟩
  rintro ⟨hp,ha⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u.property,v.property⟩,
    _,u.property,_,v.property,rfl,_,(h.first u).property,_,(h.second u).property,
    _,(h.first v).property,_,(h.second v).property,h.parts u,h.parts v,hp,fun _ e => ha e⟩

theorem listed (u : Letter B) {x : Z} (hx : x ∈ X) :
    pair u.val x ∈ outputs P X Y B ↔ x ∈ (h.second u).val := by
  constructor
  · intro k
    obtain ⟨_,_,_,_,e,_,_,_,_,ep,l⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (pair_inj.mp ((h.parts u).symm.trans ep)).2 ▸ l
  exact fun l => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u.property,hx⟩,
    _,u.property,_,hx,rfl,_,(h.first u).property,_,(h.second u).property,h.parts u,l⟩

theorem order : Base M B (pairOrder P R Y B) := by
  have m := h.base.model
  refine ⟨m,h.points,?_,fun _ k => sep_subset k,?_,?_⟩
  · have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ u ∈ v (some 0), ∃ w ∈ v (some 0), v none = pair u w ∧
          ∃ p ∈ v (some 1), ∃ a ∈ v (some 2), ∃ q ∈ v (some 1), ∃ b ∈ v (some 2),
          u = pair p a ∧ w = pair q b ∧ relates (v (some 3)) p q ∧ ∀ x ∈ b, x ∈ a) := by
      unfold relates; firstOrder
    exact code.sep m (m.product h.points h.points) ![B,P,Y,R] (by
      intro i; fin_cases i
      · exact h.points
      · exact h.base.order.conditions
      · exact h.small
      · exact h.base.order.order)
  · intro u hu
    exact (h.relation ⟨u,hu⟩ ⟨u,hu⟩).mpr ⟨h.base.reflexive (h.first _).property,fun _ k => k⟩
  intro u v w l k
  obtain ⟨hu,hv⟩ := pair_mem_prod.mp (show pair u v ∈ prod B B from sep_subset l)
  have hw := (pair_mem_prod.mp (show pair v w ∈ prod B B from sep_subset k)).2
  obtain ⟨f,g⟩ := (h.relation ⟨u,hu⟩ ⟨v,hv⟩).mp l
  obtain ⟨a,b⟩ := (h.relation ⟨v,hv⟩ ⟨w,hw⟩).mp k
  exact (h.relation ⟨u,hu⟩ ⟨w,hw⟩).mpr ⟨h.base.chain f a,fun _ z => g (b z)⟩

theorem outputs_in : outputs P X Y B ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ u ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair u x ∧
        ∃ p ∈ v (some 2), ∃ a ∈ v (some 3), u = pair p a ∧ x ∈ a) := by firstOrder
  exact code.sep h.base.model (h.base.model.product h.points h.letters) ![B,X,P,Y] (by
    intro i; fin_cases i
    · exact h.points
    · exact h.letters
    · exact h.base.order.conditions
    · exact h.small)

end Box
end
end UniversalDet.Successor
