import Erdos1183.TerminalIndependent
import Erdos1183.TerminalIncrement

/-! A singleton-high witness on each of several chains forces an
independent product. Use the union of all pairwise meets as the common
base. This works without any convex-hull or order-extension choices. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {w b v K L T M B i D a : ℕ} {c : α → Fin w} {I J : Finset α}
variable {W : Finset (Fin w)} {F : Fin w → Finset α} {cut : Fin w → ℕ}
variable {wt : α → ℕ} {S : Finset ℕ}

def prefixOn (c : α → Fin w) (I : Finset α) (i : Fin w) :=
  I.filter fun x => c x = i

def plen (c : α → Fin w) (I : Finset α) (i : Fin w) := (prefixOn c I i).card

omit [PartialOrder α] [DecidableEq α] in
theorem prefix_mem {x : α} {i : Fin w} :
    x ∈ prefixOn c I i ↔ x ∈ I ∧ c x = i := mem_filter

omit [DecidableEq α] in
theorem ChainCover.prefix_sub (hc : ChainCover c) (hi : IsIdeal I) (hj : IsIdeal J)
    {i : Fin w} (hle : plen c I i ≤ plen c J i) : prefixOn c I i ⊆ prefixOn c J i := by
  rcases hc.comparable hi hj i with h | h
  · exact fun _ hx => prefix_mem.mpr ⟨h hx,(prefix_mem.mp hx).2⟩
  · have hsub : prefixOn c J i ⊆ prefixOn c I i :=
      fun _ hx => prefix_mem.mpr ⟨h hx,(prefix_mem.mp hx).2⟩
    exact (eq_of_subset_of_card_le hsub hle).ge

omit [PartialOrder α] in
theorem plen_difference (c : α → Fin w) (I J : Finset α) (i : Fin w) :
    plen c I i ≤ plen c J i + (I \ J).card := by
  have hs : prefixOn c I i ⊆ prefixOn c J i ∪ (I \ J) := by
    intro x hx
    have hm := prefix_mem.mp hx
    by_cases h : x ∈ J
    · exact mem_union_left _ (prefix_mem.mpr ⟨h,hm.2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hm.1,h⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

def SingleHigh (c : α → Fin w) (W : Finset (Fin w)) (cut : Fin w → ℕ)
    (b : ℕ) (F : Fin w → Finset α) : Prop :=
  ∀ j ∈ W, IsIdeal (F j) ∧ cut j+b < plen c (F j) j ∧
    ∀ i ∈ W, j ≠ i → plen c (F j) i ≤ cut i

def ChainThin (c : α → Fin w) (b v : ℕ) : Prop :=
  ∀ W cut F, SingleHigh c W cut b F → W.card ≤ v

variable [Fintype α]

noncomputable def pairBase (W : Finset (Fin w)) (F : Fin w → Finset α) : Finset α :=
  univ.filter fun x => ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ x ∈ F i ∧ x ∈ F j

omit [PartialOrder α] in
@[simp] theorem mem_pairBase {x : α} :
    x ∈ pairBase W F ↔ ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ x ∈ F i ∧ x ∈ F j := by
  simp [pairBase]

theorem SingleHigh.base (h : SingleHigh c W cut b F) : IsIdeal (pairBase W F) := by
  intro x y hxy hy
  obtain ⟨i,hi,j,hj,hne,h1,h2⟩ := mem_pairBase.mp hy
  exact mem_pairBase.mpr ⟨i,hi,j,hj,hne,(h i hi).1 hxy h1,(h j hj).1 hxy h2⟩

omit [PartialOrder α] in
theorem pairBase_disj {i j : Fin w} (hi : i ∈ W) (hj : j ∈ W) (hne : i ≠ j) :
    Disjoint (F i \ pairBase W F) (F j \ pairBase W F) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_sdiff.mp hx).2 (mem_pairBase.mpr
    ⟨i,hi,j,hj,hne,(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)

theorem SingleHigh.base_short (h : SingleHigh c W cut b F) (hc : ChainCover c)
    {i : Fin w} (hi : i ∈ W) : plen c (pairBase W F) i ≤ cut i := by
  by_cases hn : (prefixOn c (pairBase W F) i).Nonempty
  · obtain ⟨x,hx⟩ := exists_maximal hn
    obtain ⟨hxb,hxi⟩ := prefix_mem.mp hx.1
    obtain ⟨j,hj,k,hk,hne,hj',hk'⟩ := mem_pairBase.mp hxb
    have hex : ∃ t ∈ W, t ≠ i ∧ x ∈ F t := by
      by_cases he : j = i
      · exact ⟨k,hk,fun hki => hne (he.trans hki.symm),hk'⟩
      · exact ⟨j,hj,he,hj'⟩
    obtain ⟨t,ht,ht',hx'⟩ := hex
    have hsub : prefixOn c (pairBase W F) i ⊆ prefixOn c (F t) i := by
      intro y hy
      have hyi := (prefix_mem.mp hy).2
      have hle : y ≤ x := (hc y x (hyi.trans hxi.symm)).elim id (hx.2 hy)
      exact prefix_mem.mpr ⟨(h t ht).1 hle hx',hyi⟩
    exact (card_le_card hsub).trans ((h t ht).2.2 i hi ht')
  · simp [plen,not_nonempty_iff_eq_empty.mp hn]

theorem SingleHigh.product (h : SingleHigh c W cut b F) (hc : ChainCover c)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hb : 0 < b) :
    ∃ R, Normalized R W ∧ (∀ j ∈ W, (R j).card = b+1) ∧
      ∀ z ∈ sums R W, (a+weight wt (pairBase W F))+z ∈ S := by
  have hbig : ∀ j ∈ W, b ≤ (F j \ pairBase W F).card := by
    intro j hj
    have hdiff := plen_difference c (F j) (pairBase W F) j
    have hmax := h.base_short hc hj
    have hmin := (h j hj).2.1
    omega
  choose! R hR using fun j hj => factor_exists hw h.base (h j hj).1 (hbig j hj)
  exact ⟨R,fun j hj => ⟨(hR _ hj).zero,(hR _ hj).positive hb⟩,
    fun j hj => (hR j hj).size,
    independent_sum h.base hR (fun _ hi _ hj => pairBase_disj hi hj) hs⟩

def thinBound (i D T L b : ℕ) := 2*gridLoss i D T + 2*L/b

theorem ProductTests.thin (h : ProductTests S K M T L) (hsc : GridScale M T L B i)
    (hc : ChainCover c) (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hb : 0 < b) (hbound : ProductBound (b+1) w K D) :
    ChainThin c b (thinBound i D T L b) := by
  intro W cut F hf
  by_cases hbig : 2*gridLoss i D T ≤ W.card
  · obtain ⟨R,hn,hcard,hp⟩ := hf.product hc hw hs hb
    have hW : W.card ≤ w := by simpa using card_le_univ W
    have hl := h.low hsc (hbound.lower hW) (Nat.succ_pos _) hn
      (fun j hj => (hcard j hj).le) hp (b := b) (fun j hj => (hcard j hj).ge) hbig
    exact (Nat.le_div_iff_mul_le hb |>.mpr hl).trans (Nat.le_add_left _ _)
  · exact (Nat.le_of_not_ge hbig).trans (Nat.le_add_right _ _)

end Erdos1183.Terminal
