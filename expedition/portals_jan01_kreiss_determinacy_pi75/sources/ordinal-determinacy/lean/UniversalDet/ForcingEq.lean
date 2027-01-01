import UniversalDet.ForcingDense
/-!
# Atomic equality by a set of certificates

Entries (a,b,p) in a single certificate assert that the two names agree below p.
A certificate must answer each challenge from either name densely. Quantification
over a single set of triples is first-order, including over a choiceless ground.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

def triple (x y p : Z) := pair (pair x y) p
def Cell (c x y p : Z) := triple x y p ∈ c ∨ triple y x p ∈ c

def Answer (M P R y u r : Z) (K : Z → Z → Z → Prop) :=
  ∃ v ∈ M, ∃ t ∈ P, pair v t ∈ y ∧ relates R r t ∧ K u v r

def One (M P R x y p : Z) (K : Z → Z → Z → Prop) :=
  ∀ u ∈ M, ∀ s ∈ P, pair u s ∈ x →
    ∀ q ∈ P, relates R q p → relates R q s →
      ∃ r ∈ P, relates R r q ∧ Answer M P R y u r K

def Closed (M P R c : Z) :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ p ∈ P, Cell c x y p → One M P R x y p (Cell c)

def EqAt (M P R x y p : Z) :=
  ∃ c ∈ M, Cell c x y p ∧ Closed M P R c

variable {M P R B x y p q r c : Z} {α : Type}

theorem cell_symm : Cell c x y p ↔ Cell c y x p := or_comm
theorem eq_symm : EqAt M P R x y p ↔ EqAt M P R y x p :=
  exists_congr fun _ => and_congr_right fun _ => and_congr cell_symm Iff.rfl

theorem cell_code (a b x y : α) :
    Expressible (fun _ v => Cell (v a) (v b) (v x) (v y)) := by
  have code (i j : α) :
      Expressible (fun _ v => triple (v i) (v j) (v y) ∈ v a) := by
    have h : Expressible (fun W (v : α → Z) =>
        ∃ z ∈ W, z = pair (v i) (v j) ∧ pair z (v y) ∈ v a) := by firstOrder
    obtain ⟨t,ht⟩ := h
    refine ⟨t,fun W m S v hv => (ht W m S v hv).trans ?_⟩
    exact ⟨fun ⟨_,_,e,k⟩ => by rw [e] at k; exact k, fun h =>
      ⟨_,fst_in m (m _ (hv a) h),rfl,h⟩⟩
  exact (code b x).disj (code x b)

set_option maxHeartbeats 1200000 in
theorem closed_code (i j k : α) :
    Expressible (fun W v => Closed W (v i) (v j) (v k)) := by
  unfold Closed One Answer relates
  repeat' first
    | apply cell_code
    | apply Expressible.link
    | apply Expressible.conj
    | apply Expressible.bound
    | apply Expressible.bounded
    | apply Expressible.univ
    | apply Expressible.boundedAll
    | apply Expressible.impl

theorem eq_code (i j x y p : α) :
    Expressible (fun W v => EqAt W (v i) (v j) (v x) (v y) (v p)) := by
  unfold EqAt
  apply Expressible.bound
  apply Expressible.conj
  · apply cell_code
  · apply closed_code

def pool (M P R B : Z) :=
  (prod (prod B B) P).sep fun z => ∃ c ∈ M, z ∈ c ∧ Closed M P R c

theorem cell_pool (hx : x ∈ B) (hy : y ∈ B) (hp : p ∈ P) :
    Cell (pool M P R B) x y p ↔ EqAt M P R x y p := by
  constructor
  · rintro (h|h)
    · obtain ⟨_,c,hc,h,cl⟩ := mem_sep.mp h
      exact ⟨c,hc,.inl h,cl⟩
    · obtain ⟨_,c,hc,h,cl⟩ := mem_sep.mp h
      exact ⟨c,hc,.inr h,cl⟩
  · rintro ⟨c,hc,(h|h),cl⟩
    · exact .inl (mem_sep.mpr ⟨pair_mem_prod.mpr
        ⟨pair_mem_prod.mpr ⟨hx,hy⟩,hp⟩,c,hc,h,cl⟩)
    · exact .inr (mem_sep.mpr ⟨pair_mem_prod.mpr
        ⟨pair_mem_prod.mpr ⟨hy,hx⟩,hp⟩,c,hc,h,cl⟩)

theorem cell_range (h : Cell (pool M P R B) x y p) : x ∈ B ∧ y ∈ B := by
  rcases h with h|h
  · exact pair_mem_prod.mp (pair_mem_prod.mp (mem_sep.mp h).1).1
  · exact (pair_mem_prod.mp (pair_mem_prod.mp (mem_sep.mp h).1).1).symm

theorem step (hx : x ∈ M) (hy : y ∈ M) (hp : p ∈ P)
    (h : EqAt M P R x y p) : One M P R x y p (EqAt M P R) := by
  obtain ⟨c,hc,k,h⟩ := h
  intro u hu s hs hux q hq l m
  obtain ⟨r,hr,e,v,hv,t,ht,hv',z,w⟩ := h _ hx _ hy _ hp k u hu s hs hux q hq l m
  exact ⟨r,hr,e,v,hv,t,ht,hv',z,c,hc,w,h⟩

namespace Base
variable (b : Base M P R)
include b

theorem pool_mem (hb : B ∈ M) : pool M P R B ∈ M := by
  let v : Fin 2 → Z := ![P,R]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact b.order.conditions
    · exact b.order.order
  have h : Expressible (fun W (w : Option (Fin 2) → Z) =>
      ∃ c ∈ W, w none ∈ c ∧ Closed W (w (some 0)) (w (some 1)) c) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.member
    · apply closed_code
  exact h.sep b.model (b.model.product (b.model.product hb hb) b.order.conditions) v hv

end Base
end
end UniversalDet.Forcing
