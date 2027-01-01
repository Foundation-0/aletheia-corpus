import Erdos1183.TreeStarts
import Erdos1183.TreeEndsCount

/-! Long-active trace exceptions. No disjoint-block selection is
needed: charge every surviving time to a forward window and double
count the changes of the required ideal. -/

namespace Erdos1183.Tree.Active
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {m A h R s a t B : ℕ} {wt : α → ℕ} {S : Finset ℕ} {U : Finset ℕ}

noncomputable def exception (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (m B : ℕ) :=
  (range (Fintype.card α+1)).filter fun t => B < (traces (Nest.busy α m t)).card

theorem outside (ht : t ≤ Fintype.card α) (he : t ∉ exception α m B) :
    (traces (Nest.busy α m t)).card ≤ B :=
  le_of_not_gt fun hh => he (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ht),hh⟩)

theorem flat_price (hu : Starts S h s R) (hR : 0 < R)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (ha : Cap α A) (hb : 2*A ≤ s) (hh : 0 < h)
    (hn : t ∉ boundary α m (2*s)) (hf : HasFlat wt h (Nest.busy α m t)) :
    s*R ≤ rise wt (2*s) t := by
  obtain ⟨e,he,G,hg,hflat,hsize⟩ := hf
  have hl : G ⊆ optional α t := fun _ hx => (persists hn (hg hx)).1
  have hr : G ⊆ optional α (t+2*s) := fun _ hx => (persists hn (hg hx)).2
  obtain ⟨x,hx⟩ := card_pos.mp (hh.trans_le hsize)
  have ht := (mem_optional.mp (hr hx)).2.trans (last_lt x).le
  exact block_weight hu hR hw hs ha ht (by omega) he hflat hsize hl hr

theorem priced_count (hs : 0 < s) (hR : 0 < R)
    (hp : ∀ t ∈ U, s*R ≤ rise wt (2*s) t) :
    U.card ≤ weight wt univ*2/R := by
  rw [Nat.le_div_iff_mul_le hR]
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    _ = ∑ _t ∈ U, s*R := by rw [sum_const,Nat.nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ U, rise wt (2*s) t := sum_le_sum hp
    _ ≤ weight wt univ * (2*s) := total_rise _ _ _
    _ = _ := (Nat.mul_assoc _ _ _).symm

def allowance (n A s m R : ℕ) := n*A*(2*s)/m + n*2/R

theorem exception_bound (hu : Starts S h s R) (hR : 0 < R) (hm : 0 < m)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (ha : Cap α A) (hb : 2*A ≤ s) (hs' : 0 < s) (hh : 0 < h)
    (hf : ∀ t ∈ exception α m B, HasFlat wt h (Nest.busy α m t)) :
    (exception α m B).card ≤ allowance (weight wt univ+1) A s m R := by
  let E := exception α m B
  let F := boundary α m (2*s)
  have h1 : E ⊆ F ∪ (E \ F) := by
    intro t ht
    by_cases h : t ∈ F
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [Nat.le_div_iff_mul_le hm]
    have h2 := weight_card hw (univ : Finset α)
    rw [card_univ] at h2
    exact (boundary_count ha m (2*s)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ h2)))
  · refine le_trans (priced_count hs' hR (fun t ht => flat_price hu hR hw hs ha hb hh
      (mem_sdiff.mp ht).2 (hf t (mem_sdiff.mp ht).1))) ?_
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))

variable {w K p M T L B' i D k n d C : ℕ}

theorem valid_exception (sc : SliceScale w K p M T L B' i D k n d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hu : Starts S h s R) (hR : 0 < R) (hm : 0 < m)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (ha : Cap α A) (hb : 2*A ≤ s) (hs' : 0 < s) (hh : 0 < h)
    (hB : Terminal.sliceCost w d i D T L k n ≤ B) :
    (exception α m B).card ≤ allowance (weight wt univ+1) A s m R := by
  refine exception_bound hu hR hm hw hs ha hb hs' hh ?_
  intro t ht'
  obtain ⟨ht',hm'⟩ := mem_filter.mp ht'
  exact flat_of_many sc ht hr hw hs (Nat.lt_succ_iff.mp (mem_range.mp ht')) (hB.trans_lt hm')

end Erdos1183.Tree.Active
