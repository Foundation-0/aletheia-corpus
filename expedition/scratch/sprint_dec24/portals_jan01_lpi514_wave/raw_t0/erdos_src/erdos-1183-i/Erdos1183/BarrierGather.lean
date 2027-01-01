import Erdos1183.BarrierBlocks
/-! Add the old-anchor debits of all lists of starts at the same height. -/
namespace Erdos1183.World.Barrier
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Tree.Compare.Clock Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {P : World} {S T H Y Z : Finset ℕ} {i J n l t m C g U Q : ℕ} {w : Bool}
variable {L : List (FixedAnchor P S i)} {a : FixedAnchor P S i} {V : Finset ℕ} {r : Record}

theorem gather (L : List (FixedAnchor P S i))
    (ha : L.Pairwise (fun a b => Apart (P.refined i) a.sites b.sites))
    (hi : Large i) (ht : i < P.day m) (hg : assign (epoch P.B i) ≤ g) :
    ∃ H, Collected L m g H := by
  induction L with
  | nil =>
    refine ⟨∅,empty_subset _,empty_subset _,by simp,by simp,?_⟩
    simp [fails,startsCount]
  | cons a L ih =>
    obtain ⟨h,hl⟩ := List.pairwise_cons.mp ha
    obtain ⟨Y,hy⟩ := first_block a hi ht hg
    obtain ⟨Z,hz⟩ := ih hl
    have hs : Y ⊆ a.sites := by simpa [allSites] using hy.localSite
    have hb := apart_next (f := FixedAnchor.sites) h (fun _ => Subset.rfl)
    have hd : Apart (P.refined i) Y Z := fun _ hx _ hx' => hb _ (hs hx) _ (hz.localSite hx')
    have hc : startsCount (a::L) = startsCount [a]+startsCount L := by simp [startsCount]
    refine ⟨Y ∪ Z,union_subset hy.legal hz.legal,union_subset_union hs hz.localSite,?_,
      join_unique hd (fun _ _ e => P.phase.plus i e) hy.unique hz.unique,?_⟩
    · rw [card_union_of_disjoint (apart_disjoint hd),hc,add_mul]
      exact Nat.add_le_add hy.size hz.size
    intro r hr ho w U hw
    have h₁ := hy.miss r hr ho w U (by
      simp only [allSites,union_empty]
      exact fun _ hx => hw _ (mem_union_left _ hx))
    have h₂ := hz.miss r hr ho w U fun _ hx => hw _ (mem_union_right _ hx)
    constructor
    · rw [sum_union (apart_disjoint hd),hc,Nat.cast_add,mul_add,add_div]
      exact add_le_add h₁.1 h₂.1
    intro x hx
    exact (mem_union.mp hx).elim (h₁.2 x) (h₂.2 x)

end
end Erdos1183.World.Barrier
