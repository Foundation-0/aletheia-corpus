/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three

/-!
# Fermat's Last Theorem (Problem 14)

Re-exports Mathlib's `FermatLastTheorem` statement (`∀ n ≥ 3, FermatLastTheoremFor n`)
together with the proved cases `n = 3` (`fermatLastTheoremThree`) and `n = 4`
(`fermatLastTheoremFour`).
-/

namespace PostMillenniumProblems.NumberTheory

/-- **Fermat's Last Theorem:** for all `n ≥ 3`, there are no nonzero natural solutions
to `a ^ n + b ^ n = c ^ n`. -/
abbrev FermatLastTheoremStatement : Prop := FermatLastTheorem

/-- `n = 3` case of Fermat's Last Theorem (from Mathlib). -/
theorem flt_three : FermatLastTheoremFor 3 := fermatLastTheoremThree

/-- `n = 4` case of Fermat's Last Theorem (from Mathlib). -/
theorem flt_four : FermatLastTheoremFor 4 := fermatLastTheoremFour

/-- **Reduction of FLT to odd primes and `n = 4`:** if FLT holds for `4` and for every
odd prime `p ≥ 3`, then FLT holds for all `n ≥ 3`. -/
theorem flt_of_four_and_odd_prime
    (h4 : FermatLastTheoremFor 4)
    (hp : ∀ p : ℕ, p.Prime → 3 ≤ p → FermatLastTheoremFor p) :
    FermatLastTheorem := by
  intro n hn
  by_cases h4n : 4 ∣ n
  · exact h4.mono h4n
  · have hn0 : n ≠ 0 := by omega
    let m := n / 2 ^ n.factorization 2
    have hpow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
    have hm_dvd : m ∣ n := Nat.ordCompl_dvd n 2
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      have h_eq : n = 2 ^ n.factorization 2 := by
        have := Nat.ordProj_mul_ordCompl_eq_self n 2
        rw [show n / 2 ^ n.factorization 2 = m from rfl, hm1, mul_one] at this
        exact this.symm
      have hk : n.factorization 2 < 2 := by
        by_contra hk2
        have : 2 ^ 2 ∣ 2 ^ n.factorization 2 := Nat.pow_dvd_pow 2 (by omega)
        exact h4n (h_eq ▸ this)
      have : n ≤ 2 := by
        rw [h_eq]
        have : 2 ^ n.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have hm_gt1 : 1 < m := by
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpow) (by positivity)
      omega
    obtain ⟨p, hp_prime, hp_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      exact hm_odd hp_dvd_m
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    exact (hp p hp_prime hp_ge3).mono (dvd_trans hp_dvd_m hm_dvd)

/-- **Reduction of FLT to odd primes:** using Mathlib's `fermatLastTheoremFour`,
`FermatLastTheorem` reduces to `FermatLastTheoremFor p` for all odd primes `p ≥ 3`. -/
theorem flt_of_odd_prime
    (hp : ∀ p : ℕ, p.Prime → 3 ≤ p → FermatLastTheoremFor p) :
    FermatLastTheorem :=
  flt_of_four_and_odd_prime flt_four hp

/-- **Reduction of FLT to primes `p ≥ 5`:** using Mathlib's `fermatLastTheoremThree`
and `fermatLastTheoremFour`, `FermatLastTheorem` reduces to `FermatLastTheoremFor p`
for all primes `p ≥ 5`. -/
theorem flt_of_odd_prime_ge_five
    (hp : ∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p) :
    FermatLastTheorem := by
  refine flt_of_odd_prime fun p hp_prime hp3 => ?_
  by_cases hp3_eq : p = 3
  · subst hp3_eq; exact flt_three
  · have hp4 : p ≠ 4 := by
      intro h4; subst h4; exact absurd hp_prime (by decide)
    exact hp p hp_prime (by omega)

end PostMillenniumProblems.NumberTheory
