import Erdos1183.TerminalCluster
import Erdos1183.TerminalColumnCut

/-! Cardinal control for errors from the increasing threshold, and
arithmetic stability under changes on small coordinates. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset Columns
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {K : IdealKey α} {E : Finset (Finset α)}
variable {I J X : Finset α} {q P N w t i M : ℕ} {c : α → Fin w}
variable {U : Finset ↥(active E)}

theorem OrderedRank.added (h : D.OrderedRank wt K E P N t)
    (hc : ChainCover c) (hi : Cut K.idx U I) :
    (expand U \ I).card ≤ w*N := by
  let R := E.filter fun J => K.idx J ≤ K.idx I
  have hr : R.Nonempty := ⟨I,mem_filter.mpr ⟨hi.mem,le_rfl⟩⟩
  choose T ht hm using fun j => exists_max_image R (fun J => plen c J j) hr
  have hb : ∀ j ∈ (univ : Finset (Fin w)), (T j \ I).card ≤ N := fun j _ =>
    h.diff _ (mem_filter.mp (ht j)).1 _ hi.mem (mem_filter.mp (ht j)).2
  rw [← Fintype.card_fin w,← card_univ]
  refine union_cost (L := fun j => T j \ I) ?_ hb
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨J,hj,hle,hxJ⟩ := hi.left x hx
  have hd := hc.prefix_sub (h.ideal _ hj) (h.ideal _ (mem_filter.mp (ht (c x))).1)
    (hm (c x) J (mem_filter.mpr ⟨hj,hle⟩)) (prefix_mem.mpr ⟨hxJ,rfl⟩)
  exact mem_biUnion.mpr ⟨c x,mem_univ _,mem_sdiff.mpr ⟨(prefix_mem.mp hd).1,hn⟩⟩

theorem OrderedRank.removed (h : D.OrderedRank wt K E P N t)
    (hc : ChainCover c) (hi : Cut K.idx U I) :
    (I \ expand U).card ≤ w*N := by
  let R := E.filter fun J => K.idx I ≤ K.idx J
  have hr : R.Nonempty := ⟨I,mem_filter.mpr ⟨hi.mem,le_rfl⟩⟩
  choose T ht hm using fun j => exists_min_image R (fun J => plen c J j) hr
  have hb : ∀ j ∈ (univ : Finset (Fin w)), (I \ T j).card ≤ N := fun j _ =>
    h.diff _ hi.mem _ (mem_filter.mp (ht j)).1 (mem_filter.mp (ht j)).2
  rw [← Fintype.card_fin w,← card_univ]
  refine union_cost (L := fun j => I \ T j) ?_ hb
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨J,hj,hle,hxJ⟩ := hi.right x hn
  refine mem_biUnion.mpr ⟨c x,mem_univ _,mem_sdiff.mpr ⟨hx,?_⟩⟩
  intro hxT
  exact hxJ (prefix_mem.mp (hc.prefix_sub (h.ideal _ (mem_filter.mp (ht (c x))).1)
    (h.ideal _ hj) (hm (c x) J (mem_filter.mpr ⟨hj,hle⟩)) (prefix_mem.mpr ⟨hxT,rfl⟩))).1

omit [PartialOrder α] in
theorem Near.adjust (hn : D.Near q i (weight wt J))
    (hq : ∀ a, 0 < a → a ≤ P → a ∣ q)
    (hi : I.card ≤ N) (hj : J.card ≤ M)
    (he : ∀ x ∈ D.visible wt P, x ∈ I ↔ x ∈ J) :
    D.Near q (i+2*N+2*M) (weight wt I) := by
  have h1 : ∀ x ∈ I \ J, D.Small P (wt x) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn ((he x (mem_visible.mpr h)).mp hx)
  have h2 : ∀ x ∈ J \ I, D.Small P (wt x) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn ((he x (mem_visible.mpr h)).mpr hx)
  have h1' := small_weight hq h1 ((card_le_card sdiff_subset).trans hi)
  have h2' := small_weight hq h2 ((card_le_card sdiff_subset).trans hj)
  have heq : (weight wt I : ℤ) = weight wt J + (weight wt (I \ J) : ℤ) - weight wt (J \ I) := by
    have := weight_gap wt I J
    omega
  rw [heq]
  exact (hn.add h1').sub h2'

end Erdos1183.Terminal.Neighbourhood
