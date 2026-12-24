import Astra.Rational
import Theorems.Bridge.GeneralizedFermat
import Theorems.Bridge.Radical

/-!
# Tightened Explicit Fermat's Last Theorem Threshold

Using the sharpened `abc` constant `2 ^ 2 ^ (⌊23n/2⌋ + 84)` from `Astra.Rational`
(`Abc.abc_explicit_sharp`) instead of the original `2 ^ 2 ^ (12n + 89)`, we lower the
explicit FLT threshold from `n > 2 ^ 2 ^ 89 + 6` to `n > 2 ^ 2 ^ 84 + 6`.

At `n = 0` the sharpened constant is `23*0/2 + 84 = 84`, versus `12*0 + 89 = 89`.
-/

open UniqueFactorizationMonoid

namespace FermatSharp

/-- **Fermat's Last Theorem for `n > 2 ^ 2 ^ 84 + 6`.**
For every natural number `n > 2 ^ (2 ^ 84) + 6` and positive integers `x y z : ℕ`,
`x ^ n + y ^ n ≠ z ^ n`. This tightens the explicit threshold from `2 ^ 2 ^ 89 + 6`
to `2 ^ 2 ^ 84 + 6` by using the sharpened `abc` constant `⌊23n/2⌋ + 84` in place of
`12n + 89`. -/
theorem fermat_last_theorem_sharp {n : ℕ} (hn : 2 ^ 2 ^ 84 + 6 < n) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ n + y ^ n ≠ z ^ n := by
  have hflt : FermatLastTheoremFor n := by
    -- Sharpened abc at n = 0: constant is 2 ^ 2 ^ (23*0/2 + 84) = 2 ^ 2 ^ 84.
    have abc_one := @Abc.abc_explicit_sharp 0
    rw [show 23 * 0 / 2 + 84 = 84 by norm_num] at abc_one
    -- The tower is replaced by a variable so that Lean does not try to evaluate it.
    obtain ⟨E, hE⟩ : ∃ E : ℕ, 2 ^ 2 ^ 84 = E := exists_eq'
    have cast_eq : (2 : ℝ) ^ 2 ^ 84 = E := by rw [← hE, Nat.cast_pow, Nat.cast_ofNat]
    rw [hE] at hn
    rw [cast_eq] at abc_one
    clear hE cast_eq
    have n_ne : n ≠ 0 := by omega
    refine Theorems.Bridge.fermatLastTheoremFor_of_coprime n_ne
      fun x y z hx hy coprime add_eq ↦ ?_
    have x_lt : x < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hy n])
    have y_lt : y < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hx n])
    have three_le : 3 ≤ z := by
      -- Otherwise `x = y = 1` and `z = 2`, but `2 ^ n > 2`.
      by_contra lt
      obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = 2 := by omega
      have lt_pow : 2 ^ 1 < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
      simp [← add_eq] at lt_pow
    have bound : z ^ n ≤ 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2 := by
      have real_bound := abc_one (pow_pos hx n) (pow_pos hy n) (coprime.pow n n) add_eq
      grw [← Real.exp_one_pow, Real.exp_one_lt_three.le] at real_bound
      norm_num at real_bound
      exact_mod_cast real_bound
    refine bound.not_gt ?_
    calc 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2
        ≤ z ^ E * (z * z * z) ^ 2 := by
          grw [Theorems.Bridge.radical_pow_mul_pow_mul_pow_le hx hy (by omega), x_lt, y_lt, three_le]
      _ = z ^ (E + 6) := by ring
      _ < z ^ n := Nat.pow_lt_pow_right (by omega) hn
  exact hflt x y z (by omega) (by omega) (by omega)

end FermatSharp

#print axioms FermatSharp.fermat_last_theorem_sharp
