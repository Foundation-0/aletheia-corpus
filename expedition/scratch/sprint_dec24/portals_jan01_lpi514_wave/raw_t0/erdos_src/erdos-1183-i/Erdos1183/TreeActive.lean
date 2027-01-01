import Erdos1183.TreeThin
import Erdos1183.TreeClean

/-! Active long items. An arbitrary induced subset of the optional
items at a time has low trace count or a large equal-weight antichain.
No independent realization of that subset is assumed. -/

namespace Erdos1183.Tree.Active
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {I : Finset ↥A} {w K p M T L B i D k n d C h t a : ℕ}
  {wt : α → ℕ} {S : Finset ℕ} {c : α → Fin w}

def HasFlat (wt : α → ℕ) (h : ℕ) (A : Finset α) : Prop :=
  ∃ e, 0 < e ∧ ∃ Z ⊆ A, Flat wt e Z ∧ h ≤ Z.card

omit [DecidableEq α] [Fintype α] in
theorem cover_sub (hc : ChainCover c) (A : Finset α) :
    ChainCover (fun x : ↥A => c x.val) := fun x y he => hc x.val y.val he

omit [Fintype α] in
theorem maxima (I : Finset ↥A) : Anti (extend (high I)) := by
  intro x y hx hy hxy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact le_antisymm hxy ((mem_high.mp hu).2 (mem_high.mp hv).1 hxy)

theorem few (sc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hlo : ¬HasFlat wt h A) (I : Finset ↥A) : (high I).card ≤ d := by
  by_contra! hbig
  rw [← card_extend (high I)] at hbig
  have ha : gridLoss i D T ≤ d := (Nat.le_add_left _ _).trans sc.peaks
  have hl := sc.large.trans (Nat.mul_le_mul_right C
    (Nat.sub_le_sub_right hbig.le (gridLoss i D T)))
  obtain ⟨e,he,Z,hz,hflat,hbound⟩ := ht.frequency sc.grid sc.binary hs (maxima I)
    (fun x _ => hw x) sc.pos (ha.trans_lt hbig) hl
  apply hlo
  refine ⟨e,he,Z,hz.trans (extend_sub _),hflat,?_⟩
  by_contra! hh
  have h1 := Nat.mul_le_mul_left C hh.le
  have h2 := sc.peaks
  omega

theorem spaced (hr : RectangleFree S K) (hc : ChainCover c)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (ht : t ≤ Fintype.card α) (ha : A ⊆ optional α t) (hn : K ≤ n) :
    Spread (fun x : ↥A => c x.val) univ (ideals ↥A) n := by
  intro I _ J _ j _
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ hn
  have h1 : extend (prefixOn (fun x : ↥A => c x.val) I j) ⊆ prefixOn c (optional α t) j := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact prefix_mem.mpr ⟨ha u.property,(prefix_mem.mp hu).2⟩
  rw [plen,← card_extend]
  exact (card_le_card h1).trans (hr.optional_chain hc hw hs ht j)

theorem low_induced (sc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hu : t ≤ Fintype.card α) (ha : A ⊆ optional α t) (hlo : ¬HasFlat wt h A) :
    (traces A).card ≤ Terminal.sliceCost w d i D T L k n := by
  obtain ⟨c,hc⟩ := (sc.width_le ht hw hs).chain_cover
  rw [card_traces_ideals]
  refine low_branch (cover_sub hc A) (fun _ hi => mem_ideals.mp hi)
    (fun _ _ => few sc ht hw hs hlo _) sc.levels ?_ (spaced hr hc hw hs hu ha sc.span)
  intro j hj
  apply thin ht sc.grid (cover_sub hc A) hw hs (splitGap_pos _)
  apply sc.product.reduce _ (Nat.le_succ w)
  exact Nat.succ_le_succ
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (mem_Ico.mp hj).2.le))

theorem flat_of_many (sc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hu : t ≤ Fintype.card α) {m : ℕ}
    (hm : Terminal.sliceCost w d i D T L k n < (traces (Nest.busy α m t)).card) :
    HasFlat wt h (Nest.busy α m t) := by
  have ha : Nest.busy α m t ⊆ optional α t :=
    fun _ hx => mem_optional.mpr (mem_filter.mp hx).2
  exact by_contra fun hn => hm.not_ge (low_induced sc ht hr hw hs hu ha hn)

end Erdos1183.Tree.Active

