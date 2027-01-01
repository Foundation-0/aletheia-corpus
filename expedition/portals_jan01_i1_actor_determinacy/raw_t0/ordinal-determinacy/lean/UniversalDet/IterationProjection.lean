import UniversalDet.Projection
import UniversalDet.ForcingZFC

/-! Completing a prescribed prefix generic through a prescribed
condition. The existing Projection interface suffices, even when no
representative of the projection is distinguished. -/
namespace UniversalDet.Forcing.Projection
open ZFSet Search.Code
noncomputable section
variable {M P R A S H G p a F : Z}

def remainder (P R A H : Z) :=
  P.sep fun p => ∀ b ∈ A, relates R p b → b ∈ H

theorem remainder_mem (base : Base M P R) (pre : Base M A S) (gen : Generic M A S H) :
    remainder P R A H ∈ extension M H := by
  have sub := pre.ground gen
  have e : Expressible (fun _ (u : Option (Fin 3) → Z) =>
      ∀ b ∈ u (some 0), relates (u (some 1)) (u none) b → b ∈ u (some 2)) := by
    unfold relates
    firstOrder
  exact e.sep (pre.zf gen) (sub base.order.conditions) ![A,R,H] (by
    intro j; fin_cases j; exact sub pre.order.conditions; exact sub base.order.order
    exact pre.generic_mem gen)

theorem remainder_dense (l : Projection P R A S) (base : Base M P R) (pre : Base M A S)
    (gen : Generic M A S H) (hf : F ∈ M) (dense : Dense (fun p => p ∈ P) (relates R) F) :
    Dense (fun p => p ∈ remainder P R A H) (relates R) (F ∩ remainder P R A H) := by
  refine ⟨fun _ h => (mem_inter.mp h).2,?_,?_⟩
  · intro p hp
    obtain ⟨hp',all⟩ := mem_sep.mp hp
    obtain ⟨a,ha,pa,_,lift⟩ := l.proj p hp'
    have e : Expressible (fun _ (u : Option (Fin 5) → Z) =>
        ∃ q ∈ u (some 0), relates (u (some 1)) q (u (some 2)) ∧ relates (u (some 1)) q (u none) ∧
          ∀ b ∈ u (some 3), relates (u (some 1)) q b → relates (u (some 4)) (u none) b) := by
      unfold relates
      firstOrder
    have h := e.sep base.model pre.order.conditions ![F,R,p,A,S] (by
      intro i; fin_cases i; exact hf; exact base.order.order; exact base.point hp'
      exact pre.order.conditions
      exact pre.order.order)
    obtain ⟨c,hc,k⟩ := pre.below gen h (all _ ha pa) (by
      intro b hb le
      obtain ⟨t,ht,tp,tb⟩ := lift b hb le
      obtain ⟨q,hq,qt⟩ := dense.2.1 _ ht
      obtain ⟨c,hc,qc,min,_⟩ := l.proj q (dense.1 _ hq)
      exact ⟨c,mem_sep.mpr ⟨hc,q,hq,base.chain qt tp,qc,min⟩,min _ hb (base.chain qt tb)⟩)
    obtain ⟨q,hq,qp,_,min⟩ := (mem_sep.mp k).2
    exact ⟨q,mem_inter.mpr ⟨hq,mem_sep.mpr ⟨dense.1 _ hq,
      fun b hb qb => gen.upward _ hc _ hb (min b hb qb)⟩⟩,qp⟩
  · intro x hx y hy l
    exact mem_inter.mpr ⟨dense.2.2 _ (mem_inter.mp hx).1 _ (mem_sep.mp hy).1 l,hy⟩

theorem from_remainder (l : Projection P R A S) (base : Base M P R) (pre : Base M A S)
    (gen : Generic M A S H)
    (g : Generic (extension M H) (remainder P R A H) R G) :
    Generic M P R G ∧ G ∩ A = H := by
  have full : Generic M P R G := by
    refine ⟨g.nonempty,fun _ h => (mem_sep.mp (g.cond _ h)).1,?_,g.directed,?_⟩
    · intro p hp q hq pq
      exact g.upward _ hp _ (mem_sep.mpr ⟨hq,fun b hb qb =>
        (mem_sep.mp (g.cond _ hp)).2 _ hb (base.chain pq qb)⟩) pq
    · intro D hd dense
      obtain ⟨q,hq,k⟩ := g.meet _ ((pre.zf gen).intersection
        (pre.ground gen hd) (remainder_mem base pre gen)) (l.remainder_dense base pre gen hd dense)
      exact ⟨q,hq,(mem_inter.mp k).1⟩
  have sub : G ∩ A ⊆ H := by
    intro p hp
    obtain ⟨u,v⟩ := mem_inter.mp hp
    exact (mem_sep.mp (g.cond _ u)).2 _ v (base.reflexive (l.sub v))
  have low := l.generic base.model.trans base.model.sep base.order (fun _ h => h) full
  refine ⟨full,?_⟩
  ext p
  refine ⟨fun x => sub x,?_⟩
  intro hp
  have e : Expressible (fun _ (u : Option (Fin 2) → Z) =>
      relates (u (some 0)) (u none) (u (some 1))) := by unfold relates; firstOrder
  have h := e.sep pre.model pre.order.conditions ![S,p] (by
    intro j; fin_cases j; exact pre.order.order; exact pre.point (gen.cond _ hp))
  obtain ⟨q,hq,k⟩ := pre.meet low h (by
    intro r hr
    obtain ⟨s,hs,sr,sp⟩ := gen.directed _ (sub hr) _ hp
    exact ⟨s,mem_sep.mpr ⟨gen.cond _ hs,sp⟩,sr⟩)
  exact low.upward _ hq _ (gen.cond _ hp) (mem_sep.mp k).2

theorem through (l : Projection P R A S) (base : Base M P R) (pre : Base M A S)
    (cnt : (M : Set Z).Countable) (gen : Generic M A S H) (hp : p ∈ P) (ha : a ∈ H)
    (proj : ∀ b ∈ A, relates R p b → relates S a b) :
    ∃ G, Generic M P R G ∧ p ∈ G ∧ G ∩ A = H := by
  have h : p ∈ remainder P R A H :=
    mem_sep.mpr ⟨hp,fun b hb pb => gen.upward _ ha _ hb (proj _ hb pb)⟩
  obtain ⟨G,g,hit⟩ := Forcing.through (extension_countable cnt H) ⟨_,(pre.zf gen).empty⟩
    (W := P) (C := fun q => q ∈ remainder P R A H) (le := relates R) (fun _ x => (mem_sep.mp x).1)
    (fun _ x => base.reflexive (mem_sep.mp x).1) (fun _ _ _ _ _ _ => base.chain) h
  obtain ⟨full,eq⟩ := l.from_remainder base pre gen g
  exact ⟨G,full,hit,eq⟩

theorem restrict_generic (l : Projection P R A S) (base : Base M P R)
    (g : Generic M P R G) : Generic M A S (G ∩ A) :=
  l.generic base.model.trans base.model.sep base.order (fun _ h => h) g

end
end UniversalDet.Forcing.Projection
