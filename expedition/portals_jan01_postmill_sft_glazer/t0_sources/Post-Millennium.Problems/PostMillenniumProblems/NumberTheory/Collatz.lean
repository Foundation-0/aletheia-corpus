/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 20000

/-!
# Collatz Conjecture (Problem 12)

Formalizes the Collatz map $T(n)$, the Collatz conjecture, the $1 \to 4 \to 2 \to 1$ cycle,
and a verified finite-range check for $1 \le n \le 10$.
-/

namespace PostMillenniumProblems.NumberTheory

/-- One step of the Collatz map: `n / 2` if even, `3 * n + 1` if odd. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k`-fold iterate of `collatzStep`. -/
def collatzIter (n k : ℕ) : ℕ :=
  collatzStep^[k] n

/-- **Collatz Conjecture:** every positive integer `n ≥ 1` eventually reaches `1`. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzIter n k = 1

theorem collatzIter_zero (n : ℕ) : collatzIter n 0 = n := rfl

theorem collatzIter_succ (n k : ℕ) :
    collatzIter n (k + 1) = collatzStep (collatzIter n k) :=
  Function.iterate_succ_apply' collatzStep k n

theorem collatzIter_add (n k₁ k₂ : ℕ) :
    collatzIter n (k₁ + k₂) = collatzIter (collatzIter n k₁) k₂ := by
  unfold collatzIter
  rw [add_comm, Function.iterate_add_apply]

/-- The $1 \to 4 \to 2 \to 1$ cycle. -/
theorem collatz_cycle_three : collatzIter 1 3 = 1 := by decide

/-- Verified finite range: every `1 ≤ n ≤ 10` reaches `1` within `20` steps. -/
theorem collatz_verified_le_10 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k ≤ 20, collatzIter n k = 1 := by
  decide

/-- Verified finite range: every `1 ≤ n ≤ 20` reaches `1` within `25` steps. -/
theorem collatz_verified_le_20 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ k ≤ 25, collatzIter n k = 1 := by
  decide

/-- Verified finite range: every `1 ≤ n ≤ 26` reaches `1` within `25` steps. -/
theorem collatz_verified_le_26 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 26 → ∃ k ≤ 25, collatzIter n k = 1 := by
  decide

/-- **Range extension lemma (decidable form):** if every `1 ≤ m ≤ A` reaches `1`, and every
`A < n ≤ B` reaches some `1 ≤ m ≤ A` within `K` steps, then every `1 ≤ n ≤ B` reaches `1`. -/
theorem collatz_range_extend {A B K : ℕ}
    (hA : ∀ m : ℕ, 1 ≤ m → m ≤ A → ∃ k : ℕ, collatzIter m k = 1)
    (hB : ∀ n : ℕ, A < n → n ≤ B → ∃ k₁ ≤ K, 1 ≤ collatzIter n k₁ ∧ collatzIter n k₁ ≤ A) :
    ∀ n : ℕ, 1 ≤ n → n ≤ B → ∃ k : ℕ, collatzIter n k = 1 := by
  intro n hn1 hnB
  by_cases hnA : n ≤ A
  · exact hA n hn1 hnA
  · obtain ⟨k₁, _, hm1, hmA⟩ := hB n (by omega) hnB
    obtain ⟨k₂, hk₂⟩ := hA (collatzIter n k₁) hm1 hmA
    refine ⟨k₁ + k₂, ?_⟩
    rw [collatzIter_add, hk₂]

/-- Verified range `[1, 50]` by extending `[1, 26]` via `collatz_range_extend`. -/
theorem collatz_verified_le_50 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ k : ℕ, collatzIter n k = 1 :=
  collatz_range_extend
    (fun m hm1 hm26 =>
      let ⟨k, _, hk⟩ := collatz_verified_le_26 m hm1 hm26
      ⟨k, hk⟩)
    (by
      intro n hn27 hn50
      exact (by decide : ∀ n : ℕ, 1 ≤ n → n ≤ 50 → 26 < n →
        ∃ k₁ ≤ 100, 1 ≤ collatzIter n k₁ ∧ collatzIter n k₁ ≤ 26) n (by omega) hn50 hn27)

/-- Every power of two `2 ^ k` reaches `1` in `k` Collatz steps. -/
theorem collatz_pow_two (k : ℕ) : collatzIter (2 ^ k) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold collatzIter
    rw [Function.iterate_succ_apply]
    have heven : collatzStep (2 ^ (k + 1)) = 2 ^ k := by
      unfold collatzStep
      have hmod : 2 ^ (k + 1) % 2 = 0 := by
        rw [Nat.pow_succ]; omega
      rw [ite_eq_left, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      · exact hmod
    change collatzStep^[k] (collatzStep (2 ^ (k + 1))) = 1
    rw [heven]
    exact ih

/-- Verified range `[1, 100]` by extending `[1, 50]` via `collatz_range_extend`, with an
explicit descent witness for each `n` in `(50, 100]` rather than a search. -/
theorem collatz_verified_le_100 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ k : ℕ, collatzIter n k = 1 :=
  collatz_range_extend (A := 50) (B := 100) (K := 100)
    (fun m hm1 hm50 => collatz_verified_le_50 m hm1 hm50)
    (by
      intro n hn51 hn100
      interval_cases n
      · exact ⟨6, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨8, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨11, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨91, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨6, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨86, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨11, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨9, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨14, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨6, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨6, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨9, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨9, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨76, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨89, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨14, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨7, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      )

end PostMillenniumProblems.NumberTheory
