import Erdos1183.TreePieceControl

/-! Every legal local failure is payable by a polynomial per
disjoint witness. The first witness also covers the polynomial
threshold on eligible copied addresses. -/

namespace Erdos1183.Tree.Pieces
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {S : Finset ℕ} {wt : α → ℕ} {a x n k B : ℕ}
    {F : Profile B} {e₀ : ℕ → ℕ} {bad : Finset ℕ → Prop}

def rate (B : ℕ) := 2*(exponent B+4)
def amount (n B k : ℕ) := n^(rate B*k+2)

theorem first (hn : 2 ≤ n) (B : ℕ) : n^(exponent B+2) ≤ amount n B 1 :=
  Nat.pow_le_pow_right (by omega) (by unfold rate;omega)

theorem later (hn : 2 ≤ n) (hk : 0 < k) (B : ℕ) :
    n^3 * (4*n^(1024*B+1))^(k+1) ≤ amount n B k := by
  have hv : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hv) _)).trans ?_
  rw [← pow_add,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have hh := Nat.mul_le_mul_left (1024*B+3) hk
  unfold rate exponent
  nlinarith only [hh,Nat.zero_le k]

omit [DecidableEq α] in
theorem last (hw : ∀ i, 0 < wt i) (hn : 2 ≤ n) (he : weight wt univ+1 = n) (B : ℕ) :
    n^3 * (ideals α).card ≤ amount n B n := by
  have hv : ideals α ⊆ (univ : Finset α).powerset := fun _ _ =>
    mem_powerset.mpr (subset_univ _)
  have hh : (ideals α).card ≤ n^n := by
    apply (card_le_card hv).trans
    rw [card_powerset]
    exact (Nat.pow_le_pow_left hn _).trans
      (Nat.pow_le_pow_right (by omega) ((weight_card hw _).trans (by omega)))
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have := Nat.mul_le_mul_right n (show 2 ≤ rate B by unfold rate;omega)
  omega

theorem single (hb : bad S) : Packed bad S 1 :=
  Packed.cons (Packed.nil _ ∅) (empty_subset _) Subset.rfl hb (disjoint_empty_right _)

theorem bill (hw : ∀ i, 0 < wt i) (hn : 2 ≤ n) (he : weight wt univ+1 = n)
    (hs : S ⊆ interval x n) (ht : ∀ Y ⊆ S, ¬bad Y → F.Native e₀ n Y)
    (hr : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hb : bad S) :
    ∃ k, 0 < k ∧ k ≤ n ∧ Packed bad S k ∧ n^3 * (ideals α).card ≤ amount n B k := by
  by_contra! h
  have hall : ∀ j, j < n → Packed bad S (j+1) := by
    intro j
    induction j with
    | zero => exact fun _ => single hb
    | succ j ih =>
      intro hj
      have hp := h (j+1) (Nat.succ_pos _) hj.le (ih (by omega))
      have ha := (later hn (Nat.succ_pos j) B).trans_lt hp
      exact extract hw (by omega) hs ht hr (Nat.lt_of_mul_lt_mul_left ha)
  have hm : Packed bad S n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hall (n-1) (by omega)
  exact (h n (by omega) le_rfl hm).not_ge (last hw hn he B)

end
end Erdos1183.Tree.Pieces


