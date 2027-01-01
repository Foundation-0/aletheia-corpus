import Ising.Shared.Lattice.Periods.LatticePeriodWalks
import Ising.Shared.Lattice.Periods.LatticePeriodSeries

/-!
# The lattice period of the simple cubic lattice: closed formula and recurrences

The number `u_{2n} = cubicReturn (2 * n)` of closed walks of length `2n` on `ℤ³` from the origin
is `c_n = C(2n,n) a_n`, where `a_n = ∑_k C(n,k)² C(2k,k)` is an Apéry-like sequence.

* `cubicReturn_two_mul`: `cubicReturn (2 * n) = latticePeriodC n`;
* `latticePeriodReturn_eq`: `u_m = c_{m/2}` for even `m` and `u_m = 0` for odd `m`;
* `latticePeriodA_rec`: `(n+1)² a_{n+1} = (10n² + 10n + 3) a_n - 9n² a_{n-1}` for `n ≥ 1`
  (the case `n = 0` is `latticePeriodA_rec_zero`: `a_1 = 3 a_0`);
* `latticePeriodC_rec`:
  `N³ c_N - 2(2N-1)(10N² - 10N + 3) c_{N-1} + 36(N-1)(2N-1)(2N-3) c_{N-2} = 0` for `N ≥ 2`
  (the case `N = 1` is `latticePeriodC_rec_one`: `c_1 = 6 c_0`);
* `latticePeriodP_coeff_return`: the lattice period `𝒫 = ∑ c_n Xⁿ` is the generating series of
  the closed walks of even length, `[Xⁿ] 𝒫 = u_{2n}`.

The differential equations of the generating series `u = ∑ a_n Xⁿ` and `𝒫 = ∑ c_n Xⁿ` and the
corresponding uniqueness statements are in `IsingNonDFinite.LatticePeriodSeries`
(`latticePeriodU_ode`, `latticePeriodU_unique`, `latticePeriodP_ode`, `latticePeriodP_unique`).
-/

namespace Ising3D

/-- **Closed walks on the simple cubic lattice**: the number of closed walks of length `2n` on
`ℤ³` from the origin is `c_n = C(2n,n) ∑_k C(n,k)² C(2k,k)`. -/
theorem cubicReturn_two_mul (n : ℕ) : cubicReturn (2 * n) = latticePeriodC n :=
  latticePeriodReturn_two_mul n

/-- The return numbers of the simple cubic lattice: `u_m = c_{m/2}` for even `m`, and `u_m = 0`
for odd `m`. -/
theorem latticePeriodReturn_eq (m : ℕ) :
    cubicReturn m = if Even m then latticePeriodC (m / 2) else 0 := by
  by_cases h : Even m
  · simp only [h, ↓reduceIte]
    obtain ⟨n, rfl⟩ := h
    rw [← two_mul, cubicReturn_two_mul, Nat.mul_div_cancel_left n two_pos]
  · simp only [h, ↓reduceIte]
    exact cubicReturn_odd (Nat.not_even_iff_odd.1 h)

/-- **The three-term recurrence of the Apéry-like sequence** `a_n = ∑_k C(n,k)² C(2k,k)`:
`(n+1)² a_{n+1} = (10n² + 10n + 3) a_n - 9n² a_{n-1}` for `n ≥ 1`. -/
theorem latticePeriodA_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) + 1) ^ 2 * latticePeriodA (n + 1) =
      (10 * (n : ℤ) ^ 2 + 10 * n + 3) * latticePeriodA n -
        9 * (n : ℤ) ^ 2 * latticePeriodA (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := latticePeriodA_rec_succ m
  rw [Nat.add_sub_cancel]
  push_cast
  linear_combination h

/-- **The three-term recurrence of the lattice period coefficients** `c_n = C(2n,n) a_n`:
`N³ c_N - 2(2N-1)(10N² - 10N + 3) c_{N-1} + 36(N-1)(2N-1)(2N-3) c_{N-2} = 0` for `N ≥ 2`. -/
theorem latticePeriodC_rec (N : ℕ) (hN : 2 ≤ N) :
    (N : ℤ) ^ 3 * latticePeriodC N - 2 * (2 * N - 1) * (10 * (N : ℤ) ^ 2 - 10 * N + 3) *
        latticePeriodC (N - 1) + 36 * ((N : ℤ) - 1) * (2 * N - 1) * (2 * N - 3) *
        latticePeriodC (N - 2) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h := latticePeriodC_rec_succ m
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
  push_cast
  linear_combination h

/-- The lattice period `𝒫 = ∑ c_n Xⁿ` is the generating series of the closed walks of even
length on `ℤ³`: `[Xⁿ] 𝒫 = u_{2n}`. -/
theorem latticePeriodP_coeff_return (n : ℕ) :
    PowerSeries.coeff n latticePeriodP = (cubicReturn (2 * n) : ℚ) := by
  rw [latticePeriodP_coeff, cubicReturn_two_mul]

end Ising3D
