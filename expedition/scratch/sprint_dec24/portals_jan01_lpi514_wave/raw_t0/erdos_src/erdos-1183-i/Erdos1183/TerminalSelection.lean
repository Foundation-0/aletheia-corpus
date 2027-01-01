import Erdos1183.TerminalBalance

/-! A block with few incidences can be chosen by deterministic averaging. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {Y T H : Finset α} {g r k : ℕ}

theorem cheap_block (w : α → ℕ) (hr : 0 < r) (hk : r * k ≤ Y.card) :
    ∃ Z ⊆ Y, Z.card = k ∧ r * weight w Z ≤ weight w Y := by
  induction r generalizing Y with
  | zero => omega
  | succ r ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨S,hs,he⟩ := exists_subset_card_eq (show k ≤ Y.card by omega)
    by_cases h : (r+1) * weight w S ≤ weight w Y
    · exact ⟨S,hs,he,h⟩
    have hr' : 0 < r := by
      have hm := weight_mono w hs
      by_contra! h0
      simp [show r = 0 by omega,hm] at h
    have hs' := card_sdiff_add_card_eq_card hs
    obtain ⟨Z,hz,he',hl⟩ := ih hr' (show r*k ≤ (Y \ S).card by omega)
    have hw := weight_sdiff_add w hs
    rw [Nat.succ_mul] at h
    have hsmall : weight w Z ≤ weight w S := by
      apply Nat.le_of_mul_le_mul_left _ hr'
      omega
    exact ⟨Z,hz.trans sdiff_subset,he',by rw [Nat.succ_mul]; omega⟩

variable [PartialOrder α]

omit [DecidableEq α] in
theorem incidence_swap (Y H : Finset α) :
    (∑ y ∈ Y, (neighbors H y).card) = ∑ x ∈ H, (neighbors Y x).card := by
  calc
    (∑ y ∈ Y, (neighbors H y).card) =
        ∑ y ∈ Y, ∑ x ∈ H, if x ≤ y ∨ y ≤ x then 1 else 0 := by
      simp [← sum_filter,neighbors]
    _ = ∑ x ∈ H, ∑ y ∈ Y, if y ≤ x ∨ x ≤ y then 1 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [or_comm]
    _ = _ := by simp [← sum_filter,neighbors]

omit [DecidableEq α] in
theorem post_weight (wt : α → ℕ) (Y H : Finset α) :
    (∑ y ∈ Y, weight wt (above H y)) = ∑ x ∈ H, (below Y x).card * wt x := by
  calc
    (∑ y ∈ Y, weight wt (above H y)) =
        ∑ y ∈ Y, ∑ x ∈ H, if y ≤ x then wt x else 0 := by
      simp only [above,weight,sum_filter]
    _ = ∑ x ∈ H, ∑ y ∈ Y, if y ≤ x then wt x else 0 := sum_comm
    _ = _ := by simp [← sum_filter,below]

theorem select_incomparable (hg : 0 < g) (hy : 16 * g * k ≤ Y.card)
    (hn : ∀ x ∈ H, (neighbors Y x).card ≤ 2 * g) :
    ∃ Z ⊆ Y, Z.card = k ∧ 7 * H.card ≤ 8 * (keep H Z).card := by
  let w := fun y => (neighbors H y).card
  have hw : weight w Y ≤ H.card * (2*g) := by
    unfold weight w
    rw [incidence_swap]
    exact (sum_le_sum hn).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])
  obtain ⟨Z,hz,hk,hs⟩ := cheap_block w (by omega) hy
  have hl : 8 * weight w Z ≤ H.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*g by omega)
    rw [Nat.mul_comm (8 * weight w Z), ← Nat.mul_assoc, Nat.mul_right_comm 2 g 8]
    exact hs.trans hw
  let U := Z.biUnion (neighbors H)
  have hc : (H ∩ U).card ≤ weight w Z :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  have hm := card_sdiff_add_card_inter H U

  refine ⟨Z,hz,hk,?_⟩
  change 7 * H.card ≤ 8 * (H \ U).card
  omega

end Erdos1183.Terminal
