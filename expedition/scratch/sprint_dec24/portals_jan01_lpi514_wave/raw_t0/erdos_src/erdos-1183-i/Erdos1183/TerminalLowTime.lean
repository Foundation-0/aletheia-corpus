import Erdos1183.TerminalDyadic
import Erdos1183.TreeBranch

/-! Same-time low ideals at a tree node. H marks a repeated weight
among the maximal elements. All assumptions refer to the actual
translated ideal support in the ambient set S. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {w K p M T L B i D k n d C h t a : ℕ}
variable {wt : α → ℕ} {S : Finset ℕ} {I J : Finset α}

def HighFamily (wt : α → ℕ) (h : ℕ) (I : Finset α) : Prop :=
  ∃ e, 0 < e ∧ Rich wt e h I

structure SliceScale (w K p M T L B i D k n d C h : ℕ) : Prop where
  grid : GridScale M T L B i
  width : L + gridLoss i D T ≤ w
  product : ProductBound (splitGap n+1) (w+1) p D
  span : K ≤ spanAt n
  levels : k ≤ n
  pos : 0 < C
  large : 2*L ≤ (d-gridLoss i D T)*C
  peaks : 2*(C*h)+gridLoss i D T ≤ d

theorem ProductBound.reduce {K' t' : ℕ} (hb : ProductBound K t p D)
    (hk : K' ≤ K) (ht : t' ≤ t) : ProductBound K' t' p D :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk p)).trans (hb.lower ht)

theorem SliceScale.binary (hsc : SliceScale w K p M T L B i D k n d C h) :
    ProductBound 2 (L+gridLoss i D T+1) p D :=
  hsc.product.reduce (Nat.succ_le_succ (splitGap_pos _)) (Nat.succ_le_succ hsc.width)

theorem SliceScale.thin (hsc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    {c : α → Fin w} (hc : ChainCover c) {j : ℕ} (hj : j ∈ Ico k n) :
    ChainThin c (splitGap j) (thinBound i D T L (splitGap j)) := by
  apply ht.thin hsc.grid hc hw hs (splitGap_pos _)
  apply hsc.product.reduce _ (Nat.le_succ w)
  exact Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (mem_Ico.mp hj).2.le))

theorem SliceScale.width_le (hsc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) : WidthLE α w := by
  intro X ha
  exact (ht.width hsc.grid hsc.binary hs ha (fun _ _ => hw _)).trans hsc.width

theorem SliceScale.few_max (hsc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hi : IsIdeal I) (hlo : ¬ HighFamily wt h I) : (high I).card ≤ d := by
  by_contra! hbig
  have ha : Anti (high I) := by
    intro x y hx hy hxy
    exact le_antisymm hxy ((mem_high.mp hx).2 (mem_high.mp hy).1 hxy)
  have ha' : gridLoss i D T ≤ d := (Nat.le_add_left _ _).trans hsc.peaks
  have hl := hsc.large.trans (Nat.mul_le_mul_right C
    (Nat.sub_le_sub_right hbig.le (gridLoss i D T)))
  obtain ⟨e,he,Z,hz,hflat,hbound⟩ := ht.frequency hsc.grid hsc.binary hs ha
    (fun x _ => hw x) hsc.pos (ha'.trans_lt hbig) hl
  have hsize : h ≤ Z.card := by
    by_contra! hh
    have h1 := Nat.mul_le_mul_left C hh.le
    have h2 := hsc.peaks
    omega
  exact hlo ⟨e,he,Z,⟨hi,fun _ hx => (mem_high.mp (hz hx)).1,hflat.equal,
    fun _ _ hx hy hxy => le_antisymm hxy ((mem_high.mp (hz hx)).2 hy hxy)⟩,hsize⟩

def sliceCost (w d i D T L k n : ℕ) :=
  lowCost w d (fun j => thinBound i D T L (splitGap j)) k n

theorem SliceScale.low_time (hsc : SliceScale w K p M T L B i D k n d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (t : ℕ) :
    (Tree.lowTime (HighFamily wt h) t).card ≤ sliceCost w d i D T L k n := by
  obtain ⟨c,hc⟩ := (hsc.width_le ht hw hs).chain_cover
  let F := Tree.lowTime (HighFamily wt h) t
  have hf : ∀ I ∈ F, IsIdeal I := fun _ hi => mem_ideals.mp (mem_filter.mp hi).1
  have hd : ∀ I ∈ F, (high I).card ≤ d := fun _ hi =>
    hsc.few_max ht hw hs (hf _ hi) (mem_filter.mp hi).2.2
  apply low_branch hc hf hd hsc.levels (fun _ hj => hsc.thin ht hw hs hc hj)
  intro I hi J hj j _
  have hle : I.card ≤ J.card :=
    ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm).le
  have hdif := hr.difference hw hs (hf I hi) (hf J hj) hle
  exact (plen_difference c I J j).trans (Nat.add_le_add_left (hdif.le.trans hsc.span) _)

end Erdos1183.Terminal
