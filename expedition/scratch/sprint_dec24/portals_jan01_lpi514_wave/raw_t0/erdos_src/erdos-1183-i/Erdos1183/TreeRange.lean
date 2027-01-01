import Erdos1183.TreeFees

/-! A reciprocal-square price in the bit length of a crossing
absorbs the entire slot list and the tree rate, without locating a
bounded-width strip of overlapping bands. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Word
open scoped Classical BigOperators
noncomputable section

variable {c i L n m e t : ℕ} {U : Layout} {T : Shelf U m e} {S : Menu T}

def reserve (c i : ℕ) := 16*c*(2^i+1)+2

theorem overlap_range (hc : 0 < c)
    (hl : 2^(2^i) ≤ t) (hh : t ≤ (2^(2^i+1))^16)
    (h : Board.Overlap c L t n) :
    i ≤ Nat.log 2 n ∧ Nat.log 2 n+2 ≤ reserve c i := by
  have hi := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (hl.trans h.2.1)
  refine ⟨(Nat.le_of_lt (Nat.lt_two_pow_self)).trans hi,?_⟩
  have hu := h.2.2.trans_le hh
  rw [Dyadic.volume,← pow_mul] at hu
  have hs := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hu
  have h₀ := Dyadic.units_low hc (Nat.log 2 n)
  have h₁ := Nat.mul_le_mul_left c
    (show Dyadic.units (Nat.log 2 n) c ≤ 16*(2^i+1) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm c 16] at h₁
  unfold reserve
  omega

theorem price_sum {β : Type*} [Fintype β]
    (f : β → ℝ) (j : β → ℕ) (hj : Function.Injective j) (n : ℕ)
    (h : ∀ x, 0 < f x → j x ≤ Nat.log 2 n ∧
      f x * ((Nat.log 2 n+2:ℕ):ℝ)^2 ≤ 1) :
    ∑ x, f x ≤ Rate.error n := by
  let X := univ.filter fun x => 0 < f x
  let m := Nat.log 2 n
  have hs : X.card ≤ m+1 := by
    rw [← card_range (m+1)]
    exact card_le_card_of_injOn j (fun a ha => mem_range.mpr
      (Nat.lt_succ_of_le (h a (mem_filter.mp ha).2).1)) hj.injOn
  have h₀ : ∑ x, f x ≤ ∑ x ∈ X, f x := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => 0 < f x) f]
    exact add_le_of_nonpos_right (sum_nonpos fun x hx => not_lt.mp (mem_filter.mp hx).2)
  have h₁ : (∑ x ∈ X, f x) * ((m+2:ℕ):ℝ)^2 ≤ m+1 := by
    rw [sum_mul]
    refine (sum_le_sum fun x hx => (h x (mem_filter.mp hx).2).2).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  refine h₀.trans ?_
  rw [Rate.error,le_div_iff₀ (Rate.scale_pos _)]
  have h₂ : (Rate.scale n:ℝ) ≤ (m+2:ℕ) := by
    exact_mod_cast max_le (Nat.le_add_left _ _)
      ((Nat.sqrt_le_self _).trans (show Nat.log 2 n ≤ m+2 by omega))
  have h₃ : 0 ≤ ∑ x ∈ X, f x := sum_nonneg fun x hx => (mem_filter.mp hx).2.le
  apply le_trans (mul_le_mul_of_nonneg_left h₂ h₃)
  apply le_of_mul_le_mul_right _ (show 0 < ((m+2:ℕ):ℝ) by positivity)
  rw [mul_assoc,← sq,one_mul]
  exact h₁.trans (by push_cast;linarith)

theorem budget_of_price (hc : 0 < c)
    (h : ∀ i : ↥(U.hidden m e), 2^(2^i.val) ≤ Threshold.cutoff (T.channel i) ∧
      Threshold.cutoff (T.channel i) ≤ (2^(2^i.val+1))^16 ∧
      bill (S i).A (S i).G (S i).Z (S i).a * (reserve c i.val:ℝ)^2 ≤ 1) :
    Budget S c L 1 := by
  intro n
  rw [one_mul]
  apply price_sum _ Subtype.val Subtype.val_injective
  intro i hi
  unfold due at hi ⊢
  split
  · next ho =>
    obtain ⟨hl,hu,hb⟩ := h i
    obtain ⟨h₁,h₂⟩ := overlap_range hc hl hu ho
    exact ⟨h₁,(mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) _)
      (bill_nn _ _ _ (S i).rate.nn)).trans hb⟩
  · next ho => rw [ite_eq_right ho] at hi;exact (lt_irrefl _ hi).elim

end
end Erdos1183.Tree.Remote


