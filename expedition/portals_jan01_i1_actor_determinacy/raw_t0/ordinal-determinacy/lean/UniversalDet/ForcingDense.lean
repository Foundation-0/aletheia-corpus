import UniversalDet.TransitiveBound
import UniversalDet.SearchForcing
import UniversalDet.IterationInterpret

/-! Generic filters and arbitrary definable sets of decisions.
Dense open meeting suffices even when the decision set is not open. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

variable {M P R g D p q r : Z}
abbrev Generic (M P R g : Z) :=
  MeetsGround M (fun p => p ∈ P) (relates R) g

structure Base (M P R : Z) : Prop where
  model : ModelsZF M
  order : GroundOrder M P R

namespace Base
variable (b : Base M P R)
include b

theorem point (hp : p ∈ P) : p ∈ M := b.model.trans _ b.order.conditions hp

theorem reflexive (hp : p ∈ P) : relates R p p := b.order.refl _ hp

theorem chain (h : relates R p q) (k : relates R q r) : relates R p r :=
  b.order.trans _ _ _ h k

theorem left (h : relates R p q) : p ∈ P := (pair_mem_prod.mp (b.order.domain h)).1

theorem right (h : relates R p q) : q ∈ P := (pair_mem_prod.mp (b.order.domain h)).2

omit b in
/-- A condition in the filter either extends a member of D, or has no
extension in D. D can be any set in the ground. -/
theorem decide_open (m : M.IsTransitive) (sep : Separates M)
    (o : GroundOrder M P R) (gen : Generic M P R g) (hd : D ∈ M) :
    (∃ p ∈ g, p ∈ D) ∨ (∃ p ∈ g, ¬ ∃ q ∈ D, relates R q p) := by
  let H := P.sep fun p => (∃ q ∈ D, relates R p q) ∨ ¬ ∃ q ∈ D, relates R q p
  have h : H ∈ M := by
    let v : Fin 2 → Z := ![D,R]
    have hv : InModel M v := by
      intro i
      fin_cases i
      · exact hd
      · exact o.order
    have x : Expressible (fun _ (w : Option (Fin 2) → Z) =>
        (∃ q ∈ w (some 0), relates (w (some 1)) (w none) q) ∨
        ¬ ∃ q ∈ w (some 0), relates (w (some 1)) q (w none)) := by
      unfold relates
      firstOrder
    obtain ⟨φ,hφ⟩ := x
    have he : H = P.sep (fun p => Holds M φ (bindVar p v)) := by
      ext p
      rw [mem_sep,mem_sep]
      apply and_congr_right
      intro hp
      exact (hφ M m (fun _ => False) (bindVar p v) (hv.cons (m _ o.conditions hp))).symm
    rw [he]
    exact sep 2 φ v hv P o.conditions
  have dense : Dense (fun p => p ∈ P) (relates R) H := by
    refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
    · intro p hp
      by_cases a : ∃ q ∈ D, relates R q p
      · obtain ⟨q,hq,l⟩ := a
        have k := (pair_mem_prod.mp (o.domain l)).1
        exact ⟨q,mem_sep.mpr ⟨k,.inl ⟨q,hq,o.refl _ k⟩⟩,l⟩
      · exact ⟨p,mem_sep.mpr ⟨hp,.inr a⟩,o.refl _ hp⟩
    · intro p hp q hq l
      refine mem_sep.mpr ⟨hq,?_⟩
      rcases (mem_sep.mp hp).2 with ⟨r,hr,k⟩ | hn
      · exact .inl ⟨r,hr,o.trans _ _ _ l k⟩
      · exact .inr fun ⟨r,hr,k⟩ => hn ⟨r,hr,o.trans _ _ _ k l⟩
  obtain ⟨p,hp,h⟩ := gen.meet H h dense
  rcases (mem_sep.mp h).2 with ⟨q,hq,l⟩ | hn
  · exact .inl ⟨q,gen.upward p hp q ((pair_mem_prod.mp (o.domain l)).2) l,hq⟩
  · exact .inr ⟨p,hp,hn⟩

theorem decide (gen : Generic M P R g) (hd : D ∈ M) :
    (∃ p ∈ g, p ∈ D) ∨ (∃ p ∈ g, ¬ ∃ q ∈ D, relates R q p) :=
  decide_open b.model.trans b.model.sep b.order gen hd

theorem meet (gen : Generic M P R g) (hd : D ∈ M)
    (d : ∀ p ∈ g, ∃ q ∈ D, relates R q p) : ∃ p ∈ g, p ∈ D :=
  (b.decide gen hd).resolve_right (fun ⟨_,hp,h⟩ => h (d _ hp))

theorem below (gen : Generic M P R g) (hd : D ∈ M) (hp : p ∈ g)
    (d : ∀ q ∈ P, relates R q p → ∃ r ∈ D, relates R r q) : ∃ r ∈ g, r ∈ D := by
  apply b.meet gen hd
  intro q hq
  obtain ⟨t,ht,u,v⟩ := gen.directed _ hq _ hp
  obtain ⟨r,hr,w⟩ := d _ (gen.cond _ ht) v
  exact ⟨r,hr,b.chain w u⟩

end Base
end
end UniversalDet.Forcing
