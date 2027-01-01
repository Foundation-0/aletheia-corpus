import Erdos1183.TerminalOptional
import Erdos1183.TreeLift

/-! Transfer of dyadic thinness to arbitrary induced subsets. A trace
need not realize a weight as an isolated factor. Instead extend its
witness ideals and use their ambient pairwise meets as the base. -/

namespace Erdos1183.Tree.Active
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {I : Finset ↥A} {w b a K L M T B i D : ℕ}
  {c : ↥A → Fin w} {wt : α → ℕ} {S : Finset ℕ}
  {W : Finset (Fin w)} {F : Fin w → Finset ↥A} {cut : Fin w → ℕ}

omit [PartialOrder α] [Fintype α] in
theorem card_extend (I : Finset ↥A) : (extend I).card = I.card :=
  card_image_of_injOn (fun _ _ _ _ h => Subtype.ext h)

theorem ambient (hi : IsIdeal I) :
    ∃ J : Finset α, IsIdeal J ∧ ∀ x : ↥A, x.val ∈ J ↔ x ∈ I := by
  obtain ⟨J,hj,he⟩ := mem_image.mp (extend_ideal hi)
  refine ⟨J,mem_ideals.mp hj,fun x => ?_⟩
  rw [← mem_extend,← he,mem_inter]
  simp [x.property]

theorem pair_ideal {G : Fin w → Finset α} (hg : ∀ i ∈ W, IsIdeal (G i)) :
    IsIdeal (pairBase W G) := by
  intro x y hxy hy
  obtain ⟨i,hi,j,hj,hne,h1,h2⟩ := mem_pairBase.mp hy
  exact mem_pairBase.mpr ⟨i,hi,j,hj,hne,hg i hi hxy h1,hg j hj hxy h2⟩

omit [PartialOrder α] in
theorem from_meets {G : Fin w → Finset α}
    (hg : ∀ i ∈ W, ∀ x : ↥A, x.val ∈ G i ↔ x ∈ F i) {j : Fin w} (hj : j ∈ W) :
    extend (F j \ pairBase W F) ⊆ G j \ pairBase W G := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨(hg j hj _).mpr hu,?_⟩
  intro hm
  obtain ⟨i,hi,k,hk,hne,h1,h2⟩ := mem_pairBase.mp hm
  exact hn (mem_pairBase.mpr ⟨i,hi,k,hk,hne,(hg i hi _).mp h1,(hg k hk _).mp h2⟩)

theorem induced_product (h : SingleHigh c W cut b F) (hc : ChainCover c)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S) (hb : 0 < b) :
    ∃ r R, Normalized R W ∧ (∀ j ∈ W, (R j).card = b+1) ∧
      ∀ z ∈ sums R W, r+z ∈ S := by
  choose! G hG hmem using fun i hi => ambient (h i hi).1
  have hbase := pair_ideal hG
  have hbig : ∀ j ∈ W, b ≤ (G j \ pairBase W G).card := by
    intro j hj
    refine le_trans ?_ (card_le_card (from_meets hmem hj))
    rw [card_extend]
    have hdiff := plen_difference c (F j) (pairBase W F) j
    have hmax := h.base_short hc hj
    have hmin := (h j hj).2.1
    omega
  choose! R hR using fun j hj => factor_exists hw hbase (hG j hj) (hbig j hj)
  exact ⟨_,R,fun j hj => ⟨(hR _ hj).zero,(hR _ hj).positive hb⟩,
    fun j hj => (hR j hj).size,
    independent_sum hbase hR (fun _ hi _ hj => pairBase_disj hi hj) hs⟩

theorem thin (h : ProductTests S K M T L) (hsc : GridScale M T L B i)
    (hc : ChainCover c) (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (hb : 0 < b) (hbound : ProductBound (b+1) w K D) :
    ChainThin c b (thinBound i D T L b) := by
  intro W cut F hf
  by_cases hbig : 2*gridLoss i D T ≤ W.card
  · obtain ⟨r,R,hn,hcard,hp⟩ := induced_product hf hc hw hs hb
    have hW : W.card ≤ w := by simpa using card_le_univ W
    have hl := h.low hsc (hbound.lower hW) (Nat.succ_pos _) hn
      (fun j hj => (hcard j hj).le) hp (b := b) (fun j hj => (hcard j hj).ge) hbig
    exact (Nat.le_div_iff_mul_le hb |>.mpr hl).trans (Nat.le_add_left _ _)
  · exact (Nat.le_of_not_ge hbig).trans (Nat.le_add_right _ _)

end Erdos1183.Tree.Active
