import Erdos1183.TerminalLowTime

/-! A clean local rectangle test also bounds the number of optional
items at every time, directly in the tree interface. -/

namespace Erdos1183.Terminal

open Finset Erdos1183.Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {w K p M T L B i D k n d C h t a : ℕ}
variable {wt : α → ℕ} {S : Finset ℕ} {c : α → Fin w}

theorem RectangleFree.optional_chain (hr : RectangleFree S K) (hc : ChainCover c)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (ht : t ≤ Fintype.card α) (j : Fin w) :
    (prefixOn c (optional α t) j).card ≤ K := by
  let X := prefixOn c (optional α t) j
  by_cases hn : X.Nonempty
  · obtain ⟨x,hx⟩ := exists_minimal hn
    obtain ⟨y,hy⟩ := exists_maximal hn
    have hx' := prefix_mem.mp hx.1
    have hy' := prefix_mem.mp hy.1
    obtain ⟨I,hi,hsize,hyI⟩ := possible_realized ht (mem_sdiff.mp hy'.1).1
    obtain ⟨J,hj,hsize',hxJ⟩ := optional_omitted (mem_sdiff.mp hx'.1).2
    have hsub : X ⊆ I \ J := by
      intro z hz
      have hz' := prefix_mem.mp hz
      have hzy := (hc z y (hz'.2.trans hy'.2.symm)).elim id (hy.2 hz)
      have hxz := (hc x z (hx'.2.trans hz'.2.symm)).elim id (hx.2 hz)
      exact mem_sdiff.mpr ⟨hi hzy hyI,fun hm => hxJ (hj hxz hm)⟩
    exact (card_le_card hsub).trans (hr.difference hw hs hi hj (hsize.trans hsize'.symm).le).le
  · change X.card ≤ K
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem RectangleFree.optional_cap (hr : RectangleFree S K) (hwidth : WidthLE α w)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) : Cap α (w*K) := by
  obtain ⟨c,hc⟩ := hwidth.chain_cover
  intro t ht
  have hsub : optional α t ⊆ univ.biUnion (prefixOn c (optional α t)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨c x,mem_univ _,prefix_mem.mpr ⟨hx,rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ K
    (fun j _ => hr.optional_chain hc hw hs ht j)).trans ?_)
  rw [card_univ,Fintype.card_fin]

theorem SliceScale.optional_cap (hsc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    Cap α (w*K) :=
  hr.optional_cap (hsc.width_le ht hw hs) hw hs

end Erdos1183.Terminal
