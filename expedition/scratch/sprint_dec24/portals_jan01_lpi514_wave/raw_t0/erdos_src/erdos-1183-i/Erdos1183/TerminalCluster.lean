import Erdos1183.TerminalEndpoint

/-! Pigeonhole one sparse translate on a chosen endpoint factor.
No colouring of pairs and no second monotonicity extraction. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {K : IdealKey α} {E G : Finset (Finset α)}
variable {I J L R X : Finset α} {q P N k t a : ℕ} {S : Finset ℕ}

structure OrderedRank (D : Neighbourhood) (wt : α → ℕ) (K : IdealKey α)
    (E : Finset (Finset α)) (P N t : ℕ) : Prop where
  ideal : ∀ I ∈ E, IsIdeal I
  rank : ∀ I ∈ E, weight wt I = t
  oriented : Oriented K E (D.visible wt P)
  diff : ∀ I ∈ E, ∀ J ∈ E, K.idx I ≤ K.idx J → (I \ J).card ≤ N

def PairNear (D : Neighbourhood) (wt : α → ℕ) (E : Finset (Finset α)) (q i : ℕ) :=
  ∀ I ∈ E, ∀ J ∈ E, D.Near q i (weight wt (I \ J))

theorem OrderedRank.sub (h : D.OrderedRank wt K E P N t) (hs : G ⊆ E) :
    D.OrderedRank wt K G P N t :=
  ⟨fun _ hi => h.ideal _ (hs hi),fun _ hi => h.rank _ (hs hi),h.oriented.sub hs,
    fun _ hi _ hj => h.diff _ (hs hi) _ (hs hj)⟩

theorem Net.cluster (hn : D.Net (ranks wt X) P) (hE : E.Nonempty)
    (hi : ∀ I ∈ E, IsIdeal I) (q : ℕ) :
    ∃ G ⊆ E, G.Nonempty ∧ E.card ≤ P*G.card ∧ ∀ I ∈ G, ∀ J ∈ G,
      D.Near q 4 ((weight wt (I ∩ X) : ℤ)-weight wt (J ∩ X)) := by
  obtain ⟨C,hc,hnet⟩ := hn
  let B := fun c : ℕ => E.filter fun I => (weight wt (I ∩ X) : ℤ)-c ∈ D.sets 2
  have hcov : ∀ I ∈ E, ∃ c ∈ C, I ∈ B c := by
    intro I hI
    obtain ⟨c,hc,hm⟩ := hnet _ (mem_image_of_mem _ (Tree.trace_of_ideal X (hi I hI)))
    exact ⟨c,hc,mem_filter.mpr ⟨hI,hm⟩⟩
  obtain ⟨c,_,hpos,hcard⟩ := large_branch E C B hE hcov
  refine ⟨B c,filter_subset _ _,hpos,hcard.trans (Nat.mul_le_mul_right _ hc),?_⟩
  intro I hi J hj
  have h1 := near (D := D) (i := 2) (mem_filter.mp hi).2 q
  have h2 := near (D := D) (i := 2) (mem_filter.mp hj).2 q
  have h3 := h1.sub h2
  rw [sub_sub_sub_cancel_right] at h3
  exact h3

theorem OrderedRank.cluster (h : D.OrderedRank wt K E P N t)
    (hE : E.Nonempty) (hq : ∀ a, 0 < a → a ≤ P → a ∣ q)
    (he : Ends K E L R)
    (hn : D.Net (ranks wt (L \ R)) P ∨ D.Net (ranks wt (R \ L)) P) :
    ∃ G ⊆ E, G.Nonempty ∧ E.card ≤ P*G.card ∧ D.PairNear wt G q (pairRadius N) := by
  have heq : ∀ I ∈ E, ∀ J ∈ E, weight wt (I \ J) = weight wt (J \ I) := by
    intro I hi J hj
    have ht := weight_gap wt I J
    rw [h.rank _ hi,h.rank _ hj] at ht
    omega
  have hsym : ∀ G ⊆ E, (∀ I ∈ G, ∀ J ∈ G, K.idx I ≤ K.idx J →
      D.Near q (pairRadius N) (weight wt (I \ J))) → D.PairNear wt G q (pairRadius N) := by
    intro G hs hall I hi J hj
    rcases le_total (K.idx I) (K.idx J) with l | l
    · exact hall _ hi _ hj l
    · rw [heq _ (hs hi) _ (hs hj)]
      exact hall _ hj _ hi l
  rcases hn with hn | hn
  · obtain ⟨G,hg,hne,hc,hnear⟩ := hn.cluster hE h.ideal q
    refine ⟨G,hg,hne,hc,hsym G hg ?_⟩
    intro I hi J hj hle
    refine projection_near hq (he.track h.oriented (hg hi) (hg hj) hle).1
      (hnear _ hi _ hj) ?_ ?_
    · exact (card_le_card sdiff_subset).trans
        ((h.diff _ (hg hi) _ (hg hj) hle).trans (by omega))
    · exact (card_le_card inter_subset_right).trans
        (h.diff _ he.left _ he.right (he.max _ he.left))
  · obtain ⟨G,hg,hne,hc,hnear⟩ := hn.cluster hE h.ideal q
    refine ⟨G,hg,hne,hc,hsym G hg ?_⟩
    intro I hi J hj hle
    rw [heq _ (hg hi) _ (hg hj)]
    refine projection_near hq (he.track h.oriented (hg hi) (hg hj) hle).2
      (hnear _ hj _ hi) ?_ ?_
    · have hs : (J \ I) \ (R \ L) ⊆ (L \ I) ∪ (J \ R) := by
        intro x hx
        simp only [mem_sdiff,mem_union] at hx ⊢
        tauto
      have h1 := h.diff _ he.left _ (hg hi) (he.min _ (hg hi))
      have h2 := h.diff _ (hg hj) _ he.right (he.max _ (hg hj))
      exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))
    · exact (card_le_card inter_subset_left).trans (h.diff _ (hg hi) _ (hg hj) hle)

theorem Guard.cluster (h : D.Guard S k) (hk : 0 < k)
    (hw : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q) (K : IdealKey α)
    (hE : E.Nonempty) (hi : ∀ I ∈ E, IsIdeal I) (ht : ∀ I ∈ E, weight wt I = t) :
    ∃ G ⊆ E, G.Nonempty ∧ E.card ≤ (k*k*k*G.card)^(2^(2*(k*k*k))) ∧
      D.OrderedRank wt K G (k*k*k) (D.errorSize k) t ∧
      D.PairNear wt G q (pairRadius (D.errorSize k)) := by
  obtain ⟨U,hu,ho,hcard⟩ := oriented_extract K _ (h.visible_width hk hs) hi
  have hnu : U.Nonempty := by
    by_contra! hn
    rw [hn,card_empty,zero_pow (Nat.pow_pos (by decide : 0 < (2:ℕ))).ne'] at hcard
    exact (card_pos.mp (card_pos.mpr hE)).ne_empty (card_eq_zero.mp (by omega))
  have hord : D.OrderedRank wt K U (k*k*k) (D.errorSize k) t :=
    ⟨fun _ hI => hi _ (hu hI),fun _ hI => ht _ (hu hI),ho,
      fun _ hI _ hJ hle => h.difference hk hw hs (hi _ (hu hI)) (hi _ (hu hJ)) (K.order hle)⟩
  obtain ⟨L,R,he⟩ := exists_ends K hnu
  obtain ⟨G,hg,hne,hc,hpair⟩ := hord.cluster hnu hq he
    (h.endpoint_net hk hs (hord.ideal _ he.left) (hord.ideal _ he.right))
  exact ⟨G,hg.trans hu,hne,hcard.trans (Nat.pow_le_pow_left hc _),hord.sub hg,hpair⟩

end Erdos1183.Terminal.Neighbourhood
