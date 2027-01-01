import Foundations.LinkedValues

/-! Complete the tower action calculation, including the empty ordinal
case, and discharge the approximation input from TowerTheorem. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}

theorem actions (h : TowerTheorem) : Actions := by
  intro D V d v cnt ds _ sub full κ sd sv hk i e sm s inv C hc hg η he inc
  let Y := (η+1).toZFSet
  have hy : Y ∈ D := by
    unfold Y
    rw [Ordinal.toZFSet_add_one]
    exact d.1.adjoin he he
  have ne : Y.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ _)⟩
  have l : ∀ x ∈ C, x ⊆ Y :=
    fun _ t _ u => Limit.Packing.sub (le_of_lt (lt_succ _)) (inc _ t u)
  obtain ⟨B,R,X,g,u⟩ := two_grids h d v cnt ds sub full sd sv hk e sm inv hy (isOrdinal_toZFSet _) ne
  have f : IsFunc C (i C) (graphOn C i) := by
    constructor
    · intro p hp
      obtain ⟨x,t,rfl⟩ := mem_graphOn.mp hp
      exact pair_mem_prod.mpr ⟨t,(e.mem (d.1.trans _ hc t) hc).mp t⟩
    exact fun _ t => ⟨_,pair_graphOn.mpr ⟨t,rfl⟩,fun _ k => (pair_graphOn.mp k).2⟩
  refine ⟨X,g.here,?_⟩
  intro k
  let j := s.images k
  have fn := map_func v.1 j.elem j.trans (sub hc) (e.maps hc) hg f
  constructor
  · intro a ha
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp (fn.1 ha)
    exact ⟨_,hx,y,rfl,linked_values d v cnt sub full sd sv hk e sm inv hy hc l hg g u k hx ha⟩
  · intro x hx
    obtain ⟨y,w,_⟩ := fn.2 x hx
    exact ⟨_,w⟩

theorem graphs (h : TowerTheorem) : RestrictedGraphs := restricted h (actions h)

end
end UniversalDet.Foundations.Extender

namespace UniversalDet.Foundations.Berkeley

theorem tower_approximation (h : TowerTheorem) : Approximation :=
  Extender.approximation h (Extender.actions h)

end UniversalDet.Foundations.Berkeley
