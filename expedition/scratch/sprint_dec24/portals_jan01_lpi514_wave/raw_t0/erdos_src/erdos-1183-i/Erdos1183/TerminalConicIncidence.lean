import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! If every triple of distinct index sets has small intersection,
the total number of incidences is at most twice the union size
plus an explicit overlap allowance. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {γ : Type*} {D : Finset ℕ} {N m : ℕ} {L : ℕ → Finset γ}

theorem three_ordered (h : 2 < D.card) :
    ∃ i ∈ D, ∃ j ∈ D, ∃ l ∈ D, i < j ∧ j < l := by
  have hh := card_pos.mp (by omega : 0 < D.card)
  let i := D.min' hh
  have hi : i ∈ D := min'_mem _ _
  have ht : 1 < (D.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,l,hl,hne⟩ := one_lt_card.mp ht
  obtain ⟨hj',hj⟩ := mem_erase.mp hj
  obtain ⟨hl',hl⟩ := mem_erase.mp hl
  rcases lt_or_gt_of_ne hne with hs | hs
  · exact ⟨i,hi,j,hj,l,hl,lt_of_le_of_ne (min'_le _ _ hj) hj'.symm,hs⟩
  · exact ⟨i,hi,l,hl,j,hj,lt_of_le_of_ne (min'_le _ _ hl) hl'.symm,hs⟩

def triplesOf (D : Finset ℕ) :=
  (D ×ˢ D ×ˢ D).filter (fun z => z.1 < z.2.1 ∧ z.2.1 < z.2.2)

noncomputable def repeated (D : Finset ℕ) (L : ℕ → Finset γ) :=
  (triplesOf D).biUnion fun z => L z.1 ∩ L z.2.1 ∩ L z.2.2

theorem repeated_size (h : ∀ i ∈ D, ∀ j ∈ D, ∀ l ∈ D, i < j → j < l →
    (L i ∩ L j ∩ L l).card ≤ N) :
    (repeated D L).card ≤ D.card^3*N := by
  have hs : (triplesOf D).card ≤ D.card^3 := by
    unfold triplesOf
    refine (card_filter_le _ _).trans ?_
    rw [card_product,card_product]
    exact le_of_eq (by ring)
  refine le_trans ?_ (Nat.mul_le_mul_right N hs)
  unfold repeated
  refine card_biUnion_le.trans ?_
  refine le_trans (b := ∑ _z ∈ triplesOf D, N) (sum_le_sum ?_) (by simp)
  rintro ⟨i,j,l⟩ hz
  simp only [triplesOf,mem_filter,mem_product] at hz
  exact h i hz.1.1 j hz.1.2.1 l hz.1.2.2 hz.2.1 hz.2.2

theorem seen_at_most (D : Finset ℕ) (L : ℕ → Finset γ) (x : γ) :
    (D.filter fun i => x ∈ L i).card ≤ 2 + (if x ∈ repeated D L then 1 else 0)*D.card := by
  by_cases h : x ∈ repeated D L
  · rw [ite_eq_left h,one_mul]
    exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
  rw [ite_eq_right h,zero_mul,add_zero]
  by_contra! ht
  obtain ⟨i,hi,j,hj,l,hl,hij,hjl⟩ := three_ordered ht
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  obtain ⟨hl,hz⟩ := mem_filter.mp hl
  exact h (mem_biUnion.mpr ⟨(i,j,l),mem_filter.mpr
    ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hl⟩⟩,hij,hjl⟩,
    mem_inter.mpr ⟨mem_inter.mpr ⟨hx,hy⟩,hz⟩⟩)

theorem incidence (h : ∀ i ∈ D, ∀ j ∈ D, ∀ l ∈ D, i < j → j < l →
    (L i ∩ L j ∩ L l).card ≤ N)
    (hl : ∀ i ∈ D, m ≤ (L i).card) :
    D.card*m ≤ 2*(D.biUnion L).card + D.card^4*N := by
  let Y := D.biUnion L
  have he : ∑ i ∈ D, (L i).card = ∑ x ∈ Y, (D.filter fun i => x ∈ L i).card := by
    calc
      _ = ∑ i ∈ D, ∑ x ∈ Y, if x ∈ L i then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro i hi
        have hu : L i ⊆ Y := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
        rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hu]
        simp
      _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]
  have hm : D.card*m ≤ ∑ i ∈ D, (L i).card := by
    simpa using sum_le_sum hl
  refine hm.trans (he.le.trans ((sum_le_sum (fun x _ => seen_at_most D L x)).trans ?_))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sum_mul,sum_boole,filter_mem_eq_inter,
    Nat.cast_id,mul_comm _ 2]
  refine Nat.add_le_add le_rfl ?_
  exact (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (repeated_size h))).trans
    (le_of_eq (by ring))

end Erdos1183.Terminal.Conic
