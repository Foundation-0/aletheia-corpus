import Conjectures.RandomCayleyIndependence.ForbiddenSumsTotal

/-!
# Forbidden sums: num

Elementary numerical lemmas used to choose the block parameter.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

lemma pow7_le (y : ℕ) : y ^ 7 ≤ 2 ^ 14 * 2 ^ y := by
  by_cases hy : y ≤ 10
  · interval_cases y <;> norm_num
  · push Not at hy
    have hy10 : 10 ≤ y := hy.le
    clear hy
    induction y, hy10 using Nat.le_induction with
    | base => norm_num
    | succ y hy' ih =>
      have h1 : 10 * (y + 1) ≤ 11 * y := by omega
      have h2 : (10 * (y + 1)) ^ 7 ≤ (11 * y) ^ 7 := Nat.pow_le_pow_left h1 7
      have h3 : (y + 1) ^ 7 ≤ 2 * y ^ 7 := by
        have : 10 ^ 7 * (y + 1) ^ 7 ≤ 11 ^ 7 * y ^ 7 := by
          rw [← mul_pow, ← mul_pow]; exact h2
        have h4 : 11 ^ 7 * y ^ 7 ≤ 10 ^ 7 * (2 * y ^ 7) := by
          have : (11 : ℕ) ^ 7 ≤ 10 ^ 7 * 2 := by norm_num
          nlinarith [Nat.zero_le (y ^ 7)]
        have := this.trans h4
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      calc (y + 1) ^ 7 ≤ 2 * y ^ 7 := h3
        _ ≤ 2 * (2 ^ 14 * 2 ^ y) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ 14 * 2 ^ (y + 1) := by ring

lemma clog_facts (Lg : ℕ) (hLg : 1 ≤ Lg) :
    1 ≤ Nat.clog 2 (Lg + 1) ∧ Nat.clog 2 (Lg + 1) ≤ Lg ∧
      2 ^ (Nat.clog 2 (Lg + 1) - 1) ≤ Lg ∧ (Nat.clog 2 (Lg + 1)) ^ 7 ≤ 2 ^ 15 * Lg := by
  have h1 : 1 ≤ Nat.clog 2 (Lg + 1) := Nat.clog_pos (by norm_num) (by omega)
  have h2 : Nat.clog 2 (Lg + 1) ≤ Lg :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := Lg))
  have h3 : 2 ^ (Nat.clog 2 (Lg + 1) - 1) ≤ Lg := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (x := Lg + 1) (by norm_num) (by omega)
    have h4 : (Nat.clog 2 (Lg + 1)).pred = Nat.clog 2 (Lg + 1) - 1 := rfl
    rw [h4] at this
    omega
  refine ⟨h1, h2, h3, ?_⟩
  set m := Nat.clog 2 (Lg + 1)
  have := pow7_le m
  calc m ^ 7 ≤ 2 ^ 14 * 2 ^ m := this
    _ = 2 ^ 15 * 2 ^ (m - 1) := by
        rw [show m = (m - 1) + 1 by omega]; simp [pow_succ]; ring
    _ ≤ 2 ^ 15 * Lg := Nat.mul_le_mul_left _ h3

lemma exists_w (Lg m : ℕ) (hLg : 1 ≤ Lg) (hm : 1 ≤ m) :
    ∃ w, 1 ≤ w ∧ Lg ≤ w ^ 3 * m ∧ (w = 1 ∨ (w - 1) ^ 3 * m < Lg) := by
  classical
  have hex : ∃ w, 1 ≤ w ∧ Lg ≤ w ^ 3 * m := by
    refine ⟨Lg, hLg, ?_⟩
    calc Lg = Lg * 1 * 1 := by ring
      _ ≤ Lg ^ 3 * m := by
        have : Lg ≤ Lg ^ 3 := by nlinarith [Nat.pow_le_pow_right hLg (show 1 ≤ 3 by norm_num)]
        exact (Nat.mul_le_mul this hm).trans' (by omega)
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  by_cases h1 : Nat.find hex = 1
  · exact Or.inl h1
  · right
    have hge : 2 ≤ Nat.find hex := by
      have := (Nat.find_spec hex).1
      omega
    have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    push Not at this
    by_contra hcon
    push Not at hcon
    exact absurd (this (by omega)) (by omega)

end RandomCayleyIndependence.ForbiddenSums
