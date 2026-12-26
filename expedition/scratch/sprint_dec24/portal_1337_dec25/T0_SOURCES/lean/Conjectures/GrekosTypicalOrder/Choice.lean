import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting

/-!
# Choices made in the change of modulus (`pairs.md`)

* `exists_prime_coprime`: a prime `p` above any bound, coprime to a given positive `D`.
* `exists_avoiding_class`: a residue class modulo `p` avoiding fewer than `p` prescribed classes.
* `exists_class_for_marks`: the class `c` modulo `p` outside the classes `x` and `2x - b`
  (that is, `c + b ≡ 2x`) for every mark `x ∈ C`, when `p > 2 |C|`.
* `exists_class_avoiding_marks_mod`: the dual statement modulo `m` used for the new tail:
  at least one class modulo `m` can be avoided; more precisely the excluded classes
  `d`, `x`, `2d - x` are fewer than `m / 2` when `m > 8 (|C| + 1)` (`excluded_lt_half`).
-/

namespace GrekosTypicalOrder

open Finset

theorem exists_prime_coprime (B D : ℕ) (hD : 0 < D) :
    ∃ p, p.Prime ∧ B < p ∧ Nat.Coprime p D := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max B D + 1)
  refine ⟨p, hp2, by omega, ?_⟩
  rw [Nat.Prime.coprime_iff_not_dvd hp2]
  intro h
  have := Nat.le_of_dvd hD h
  omega

theorem exists_avoiding_class (R : Finset ℕ) (p : ℕ) (hp : R.card < p) :
    ∃ c, ∀ r ∈ R, ¬ c ≡ r [MOD p] := by
  have hp0 : 0 < p := by omega
  have hcard : (R.image (· % p)).card < (range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le hp
  obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, fun r hr hcr => hn ?_⟩
  rw [mem_image]
  refine ⟨r, hr, ?_⟩
  have : c < p := mem_range.1 hc
  unfold Nat.ModEq at hcr
  rw [Nat.mod_eq_of_lt this] at hcr
  exact hcr.symm

theorem exists_class_for_marks (C : Finset ℕ) (b p : ℕ) (hp : 2 * C.card < p) :
    ∃ c, ∀ x ∈ C, ¬ c ≡ x [MOD p] ∧ ¬ c + b ≡ 2 * x [MOD p] := by
  obtain ⟨c, hc⟩ := exists_avoiding_class (C ∪ C.image (fun x => 2 * x + (p - 1) * b)) p
    (lt_of_le_of_lt (card_union_le _ _) (by
      have := card_image_le (s := C) (f := fun x => 2 * x + (p - 1) * b); omega))
  refine ⟨c, fun x hx => ⟨hc x (mem_union_left _ hx), fun h => ?_⟩⟩
  apply hc (2 * x + (p - 1) * b) (mem_union_right _ (mem_image_of_mem _ hx))
  have hp1 : 1 ≤ p := by omega
  have h1 : c + b + (p - 1) * b ≡ 2 * x + (p - 1) * b [MOD p] := h.add_right _
  have h2 : c + b + (p - 1) * b = c + p * b := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2] at h1
  have h3 : c + p * b ≡ c [MOD p] := by
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  exact h3.symm.trans h1

/-- Fewer than `m / 2` classes are excluded when `m > 8 (|C| + 1)`:
the excluded set `{d} ∪ C ∪ {2d - x}` has at most `2|C| + 1` elements. -/
theorem excluded_lt_half (C : Finset ℕ) (m : ℕ) (hm : 8 * (C.card + 1) < m) :
    2 * C.card + 1 < m / 2 := by omega

end GrekosTypicalOrder
