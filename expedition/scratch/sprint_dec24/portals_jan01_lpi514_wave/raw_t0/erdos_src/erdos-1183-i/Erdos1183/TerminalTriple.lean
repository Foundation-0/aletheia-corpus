import Erdos1183.TerminalRankLift

/-! A rank with more than a fixed constant multiplicity yields an
actual three-term pattern of positive displacement in the sparse
neighbourhood. Its middle is the original rank. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {S : Finset ℕ}
variable {q k a i t y : ℕ} {I J : Finset α}

def Triple (D : Neighbourhood) (S : Finset ℕ) (q i y : ℕ) : Prop :=
  ∃ v : ℕ, 0 < v ∧ D.Near q i v ∧ v ≤ y ∧ y-v ∈ S ∧ y+v ∈ S

noncomputable def exceptional (D : Neighbourhood) (S : Finset ℕ) (q i : ℕ) :=
  S.filter (D.Triple S q i)

omit [Fintype α] in
theorem Triple.of_pair (hpos : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hi : IsIdeal I) (hj : IsIdeal J) (hne : I ≠ J)
    (hti : weight wt I = t) (htj : weight wt J = t)
    (hn : D.Near q i (weight wt (I \ J))) : D.Triple S q i (a+t) := by
  have hg := weight_split wt I J
  have hu : weight wt (I ∪ J) + weight wt (I ∩ J) = weight wt I + weight wt J :=
    sum_union_inter
  have hp : 0 < weight wt (I \ J) := by
    by_contra! h
    have he : I ∩ J = I := by
      apply Subset.antisymm inter_subset_left
      intro x hx
      by_contra hn
      have := weight_strict wt hpos inter_subset_left ⟨x,hx,hn⟩
      omega
    have he' : I ∩ J = J := by
      apply Subset.antisymm inter_subset_right
      intro x hx
      by_contra hn
      have := weight_strict wt hpos inter_subset_right ⟨x,hx,hn⟩
      omega
    exact hne (he.symm.trans he')
  exact ⟨_,hp,hn,by omega,by convert hs _ (hi.inter hj) using 1; omega,
    by convert hs _ (hi.union hj) using 1; omega⟩

theorem Guard.triple (h : D.Guard S k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q)
    (hlarge : fibreCost k 1 < (rankFamily wt t).card) :
    D.Triple S q (pairRadius (D.errorSize k)) (a+t) := by
  have hn := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlarge)
  obtain ⟨K⟩ := ideal_key α
  obtain ⟨G,_,hG,hc,ho,hp⟩ := h.cluster hk hpos hs hq K hn
    (fun _ hm => mem_ideals.mp (mem_filter.mp hm).1) (fun _ hm => (mem_filter.mp hm).2)
  obtain ⟨I,hi⟩ := hG
  have he : ∃ J ∈ G, I ≠ J := by
    by_contra! hf
    have hle : G.card ≤ 1 := by
      rw [← card_singleton I]
      exact card_le_card fun J hj => mem_singleton.mpr (hf J hj).symm
    exact (Nat.not_le_of_lt hlarge) (hc.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ hle) _))
  obtain ⟨J,hj,hne⟩ := he
  exact Triple.of_pair hpos hs (ho.ideal _ hi) (ho.ideal _ hj) hne
    (ho.rank _ hi) (ho.rank _ hj) (hp _ hi _ hj)

end Erdos1183.Terminal.Neighbourhood
