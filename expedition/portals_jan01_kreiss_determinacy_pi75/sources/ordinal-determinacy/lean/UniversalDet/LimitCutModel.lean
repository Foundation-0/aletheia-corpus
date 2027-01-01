import UniversalDet.LimitReplacement
import UniversalDet.ForcingZFC

/-!
# The rank cut at a regular prefix models ZFC

Choose in the full prefix world using an ordinal column for a ground
rank covering all required values by names. Only the resulting graph
must itself have small rank. In particular no bound on the ordinal
indexing the column is needed.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Iteration
variable {D V G X : Z} {κ : Ord}

namespace BoundedExtension
variable (e : BoundedExtension D V G κ)
include e

theorem zf (hω : Ordinal.omega0 < κ) (subs : LocalSubsets D G κ) :
    ModelsZF (rankIn V κ) := by
  refine ⟨rankIn_trans e.model.trans κ,?_,?_,?_,?_,?_,?_,e.replaces subs⟩
  · exact rankIn_iff.mpr ⟨e.model.empty,rank_empty.trans_lt e.limit.pos⟩
  · intro x hx y hy
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    obtain ⟨c,d⟩ := rankIn_iff.mp hy
    refine rankIn_iff.mpr ⟨e.model.pair x a y c,?_⟩
    rw [rank_pair]
    exact max_lt (e.limit.succ_lt b) (e.limit.succ_lt d)
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨e.model.union x a,(rank_sUnion_le x).trans_lt b⟩
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    have h : x.powerset ∩ rankIn V κ = x.powerset ∩ V := by
      ext y
      simp only [mem_inter,mem_powerset,rankIn_iff]
      exact ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,(rank_mono k.1).trans_lt b⟩⟩
    rw [h]
    refine rankIn_iff.mpr ⟨e.model.power x a,?_⟩
    have sub : x.powerset ∩ V ⊆ x.powerset := fun _ k => (mem_inter.mp k).1
    exact (rank_mono sub).trans_lt ((rank_powerset x).trans_lt (e.limit.succ_lt b))
  · rw [← omegaZ_eq]
    exact rankIn_iff.mpr ⟨e.model.omega_mem,(Ordinal.rank_toZFSet _).trans_lt hω⟩
  · intro n p v hv x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨sep_rank e.model e.cut a p v
      (fun i => (rankIn_iff.mp (hv i)).1),(rank_mono sep_subset).trans_lt b⟩

theorem cover (subs : LocalSubsets D G κ) (cols : Columns D G κ)
    (hx : X ∈ rankIn V κ) :
    ∃ I ∈ V, I.IsOrdinal ∧ ∃ B ∈ V, CoversFrom X I B := by
  obtain ⟨xv,xr⟩ := rankIn_iff.mp hx
  have eq : extension D G = V :=
    ZFSet.ext fun y => (eval_extension D G y).trans (e.evaluates y).symm
  obtain ⟨r,hr,hit⟩ := e.sizes subs xr
  have hs := e.limit.succ_lt hr
  have hl := e.rank hs
  have ne : (rankIn D (Order.succ r)).Nonempty :=
    ⟨∅,rankIn_iff.mpr ⟨e.base.empty,rank_empty.trans_lt
      (lt_of_le_of_lt bot_le (Order.lt_succ r))⟩⟩
  obtain ⟨i,hi,f,hf,h⟩ := cols _ hl ne
  rw [eq] at hi hf
  have hL := e.ground (rankIn_iff.mp hl).1
  refine ⟨_,hi,isOrdinal_toZFSet i,_,
    e.model.compose_mem hi hL e.cut hf e.graph,?_,?_⟩
  · intro j x y a b
    obtain ⟨hj,_,u,_,ju,ux⟩ := pair_mem_compose.mp a
    obtain ⟨_,_,v,_,jv,vy⟩ := pair_mem_compose.mp b
    obtain rfl := (h.1.2 _ hj).unique ju jv
    exact (pair_graphOn.mp ux).2.trans (pair_graphOn.mp vy).2.symm
  · intro y hy
    have yv := e.model.trans _ xv hy
    have yr := rank_lt_of_mem hy
    obtain ⟨t,ht,rfl⟩ := hit _ (rankIn_iff.mpr ⟨yv,yr⟩)
    obtain ⟨td,tr⟩ := rankIn_iff.mp ht
    have ht' := rankIn_iff.mpr ⟨td,tr.trans (Order.lt_succ _)⟩
    obtain ⟨j,hj,hjt⟩ := h.2 t ht'
    exact ⟨_,hj,pair_mem_compose.mpr ⟨hj,rankIn_iff.mpr ⟨yv,yr.trans xr⟩,t,ht',hjt,
      pair_graphOn.mpr ⟨rankIn_iff.mpr ⟨td,tr.trans hr⟩,rfl⟩⟩⟩

theorem zfc (hω : Ordinal.omega0 < κ) (subs : LocalSubsets D G κ)
    (cols : Columns D G κ) : ModelsZFC (rankIn V κ) := by
  have m := e.zf hω subs
  refine ⟨m,?_⟩
  intro X hx ne
  have hu := m.union X hx
  obtain ⟨f,hf,fn,pick⟩ := choose_of_covers e.model (rankIn_iff.mp hx).1 ne
    (e.cover subs cols hu)
  have lt := rank_prod_lt e.limit (rankIn_iff.mp hx).2 (rankIn_iff.mp hu).2
  exact ⟨f,rankIn_iff.mpr ⟨hf,(rank_mono fn.1).trans_lt lt⟩,fn,pick⟩

end BoundedExtension
end
end UniversalDet.Limit
