import UniversalDet.ForcingStep

/-! From a dense-open generic to agreement of name evaluations.
The obstruction to inclusion specifies just one subname. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration

def Reply (M P R x y r : Z) := Answer M P R y x r (EqAt M P R)
def Failure (M P R x y q : Z) :=
  ∃ u ∈ M, ∃ s ∈ P, pair u s ∈ x ∧ relates R q s ∧
    ¬ ∃ r ∈ P, relates R r q ∧ Reply M P R u y r

variable {M P R g x y p q : Z} {α : Type}

theorem reply_code (i j x y p : α) :
    Expressible (fun W v => Reply W (v i) (v j) (v x) (v y) (v p)) := by
  unfold Reply Answer
  apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.link
  apply Expressible.conj
  · apply Expressible.link
  · apply eq_code

theorem failure_code (i j x y q : α) :
    Expressible (fun W v => Failure W (v i) (v j) (v x) (v y) (v q)) := by
  unfold Failure
  repeat' first
    | apply reply_code
    | apply Expressible.link
    | apply Expressible.neg
    | apply Expressible.bound
    | apply Expressible.bounded
    | apply Expressible.conj

theorem one_iff : One M P R x y p (EqAt M P R) ↔
    ¬ ∃ q ∈ P, relates R q p ∧ Failure M P R x y q := by
  constructor
  · rintro h ⟨q,hq,k,u,hu,s,hs,w,l,no⟩
    exact no (h u hu s hs w q hq k l)
  · intro h u hu s hs w q hq k l
    by_contra hn
    exact h ⟨q,hq,k,u,hu,s,hs,w,l,hn⟩

namespace Base
variable (b : Base M P R)
include b

theorem four (hx : x ∈ M) (hy : y ∈ M) : InModel M ![P,R,x,y] := by
  intro i
  fin_cases i
  · exact b.order.conditions
  · exact b.order.order
  · exact hx
  · exact hy

theorem reply_mem (hx : x ∈ M) (hy : y ∈ M) :
    P.sep (Reply M P R x y) ∈ M :=
  (reply_code (α := Option (Fin 4)) (some 0) (some 1) (some 2) (some 3) none).sep
    b.model b.order.conditions _ (b.four hx hy)

theorem failure_mem (hx : x ∈ M) (hy : y ∈ M) :
    P.sep (Failure M P R x y) ∈ M :=
  (failure_code (α := Option (Fin 4)) (some 0) (some 1) (some 2) (some 3) none).sep
    b.model b.order.conditions _ (b.four hx hy)

theorem reply_mono (hx : x ∈ M) (h : Reply M P R x y p)
    (l : relates R q p) : Reply M P R x y q := by
  obtain ⟨v,hv,t,ht,k,w,e⟩ := h
  exact ⟨v,hv,t,ht,k,b.chain l w,b.eq_mono hx hv e l⟩

theorem witness (gen : Generic M P R g) (hp : p ∈ g)
    (hx : x ∈ M) (hy : y ∈ M) (h : One M P R x y p (EqAt M P R))
    {u s : Z} (hs : s ∈ g) (e : pair u s ∈ x) :
    ∃ r ∈ g, Reply M P R u y r := by
  have hu := fst_in b.model.trans (b.model.trans _ hx e)
  obtain ⟨t,ht,lt,ls⟩ := gen.directed p hp s hs
  have hs' := gen.cond _ hs
  have d : ∀ q ∈ P, relates R q t → ∃ r ∈ P.sep (Reply M P R u y), relates R r q := by
    intro q hq l
    obtain ⟨r,hr,w,k⟩ := h _ hu _ hs' e _ hq (b.chain l lt) (b.chain l ls)
    exact ⟨r,mem_sep.mpr ⟨hr,k⟩,w⟩
  obtain ⟨r,hr,k⟩ := b.below gen (b.reply_mem hu hy) ht d
  exact ⟨r,hr,(mem_sep.mp k).2⟩

theorem one_of_no_failure (gen : Generic M P R g) (hx : x ∈ M) (hy : y ∈ M)
    (no : ∀ q ∈ g, ¬ Failure M P R x y q) :
    ∃ p ∈ g, One M P R x y p (EqAt M P R) := by
  rcases b.decide gen (b.failure_mem hx hy) with ⟨q,hq,h⟩ | ⟨p,hp,h⟩
  · exact (no _ hq (mem_sep.mp h).2).elim
  · exact ⟨p,hp,one_iff.mpr fun ⟨q,hq,l,w⟩ => h ⟨q,mem_sep.mpr ⟨hq,w⟩,l⟩⟩

end Base
end
end UniversalDet.Forcing
