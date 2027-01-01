import UniversalDet.LimitShrink

/-!
# A uniform bound on the names for each smaller rank

At a limit, ordinal regularity bounds the least earlier successes. The
test uses just the ground cut and its actual valuation graph, both sets
of the prefix extension.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Iteration
variable {D V G : Z} {κ α β : Ord}

def Fits (W : Z) (v : Env (Fin 2)) (i b : Z) : Prop :=
  ∃ A ∈ W, Hierarchy.Value W i A ∧ ∃ B ∈ W, Hierarchy.Value W b B ∧
    ∀ x ∈ A, ∃ t ∈ v 0, t ∈ B ∧ pair t x ∈ v 1

theorem fits_code : Forcing.Definable Fits := by
  intro γ f i b
  unfold Fits
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  · firstOrder

def naming (D G : Z) (κ : Ord) : Env (Fin 2) :=
  ![rankIn D κ,graphOn (rankIn D κ) (val G)]

namespace BoundedExtension
variable (e : BoundedExtension D V G κ)
include e

theorem fits_iff (ha : α < κ) (hb : β < κ) :
    Fits V (naming D G κ) α.toZFSet β.toZFSet ↔
      ∀ x ∈ rankIn V α, ∃ t ∈ rankIn D β, val G t = x := by
  have hα := e.ground (e.ordinal ha)
  have hβ := e.ground (e.ordinal hb)
  constructor
  · rintro ⟨A,hA,va,B,hB,vb,hit⟩
    obtain rfl := Hierarchy.value_eq e.model.trans hA va
    obtain rfl := Hierarchy.value_eq e.model.trans hB vb
    intro x hx
    obtain ⟨t,ht,ht',hp⟩ := hit x hx
    exact ⟨t,rankIn_iff.mpr ⟨(rankIn_iff.mp ht).1,(rankIn_iff.mp ht').2⟩,
      (pair_graphOn.mp hp).2.symm⟩
  · intro h
    obtain ⟨a,a'⟩ := Hierarchy.built e.model hα
    obtain ⟨b,b'⟩ := Hierarchy.built e.model hβ
    refine ⟨_,a,a',_,b,b',?_⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := h _ hx
    obtain ⟨tD,lt⟩ := rankIn_iff.mp ht
    have hκ := rankIn_iff.mpr ⟨tD,lt.trans hb⟩
    exact ⟨t,hκ,rankIn_iff.mpr ⟨e.ground tD,lt⟩,pair_graphOn.mpr ⟨hκ,rfl⟩⟩

theorem limit_sizes (ha : α < κ) (lim : Order.IsSuccLimit α)
    (ih : ∀ i < α, Sizes D V G κ i) : Sizes D V G κ α := by
  have hv : InModel V (naming D G κ) := by
    intro i
    fin_cases i
    · exact e.ground (e.base.rank_mem e.high)
    · exact e.graph
  obtain ⟨b,hb,hit⟩ := e.bound fits_code hv (e.small ha)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨xv,lt⟩ := rankIn_iff.mp hx
  have low := lim.succ_lt lt
  obtain ⟨i,hi,h⟩ := ih _ low
  obtain ⟨j,hj,h'⟩ := hit _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr low)
    ⟨i,hi,(e.fits_iff (low.trans ha) hi).mpr h⟩
  obtain ⟨t,ht,eq⟩ := (e.fits_iff (low.trans ha) (hj.trans hb)).mp h' x
    (rankIn_iff.mpr ⟨xv,Order.lt_succ _⟩)
  obtain ⟨tm,tr⟩ := rankIn_iff.mp ht
  exact ⟨t,rankIn_iff.mpr ⟨tm,tr.trans hj⟩,eq⟩

theorem sizes (subs : LocalSubsets D G κ) (ha : α < κ) : Sizes D V G κ α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨0,e.limit.pos,fun _ hx => False.elim (not_lt_of_ge bot_le (rankIn_iff.mp hx).2)⟩
  | add_one i ih => exact e.successor subs (ih ((Order.lt_succ i).trans ha))
  | limit i lim ih => exact e.limit_sizes ha lim (fun _ h => ih _ h (h.trans ha))

theorem names (subs : LocalSubsets D G κ) :
    Evaluates (rankIn D κ) (rankIn V κ) G := by
  intro x
  constructor
  · intro hx
    have h := e.limit.succ_lt (rankIn_iff.mp hx).2
    obtain ⟨i,hi,hit⟩ := e.sizes subs h
    obtain ⟨t,ht,eq⟩ := hit x (rankIn_iff.mpr ⟨(rankIn_iff.mp hx).1,Order.lt_succ _⟩)
    obtain ⟨tD,lt⟩ := rankIn_iff.mp ht
    exact ⟨t,rankIn_iff.mpr ⟨tD,lt.trans hi⟩,eq⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨tD,lt⟩ := rankIn_iff.mp ht
    exact rankIn_iff.mpr ⟨(e.evaluates _).mpr ⟨t,tD,rfl⟩,(val_rank G t).trans_lt lt⟩

end BoundedExtension
end
end UniversalDet.Limit
