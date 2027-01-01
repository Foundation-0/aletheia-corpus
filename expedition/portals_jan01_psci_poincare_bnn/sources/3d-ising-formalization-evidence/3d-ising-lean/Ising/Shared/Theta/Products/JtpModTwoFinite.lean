import Ising.Shared.Theta.Products.JtpModTwoGauss

/-!
# Jacobi triple product: the finite form

The finite form of the Jacobi triple product, in the one-variable specialisation
`q ↦ X^b`, `z ↦ X^c` (`c ≤ b`), as an identity of formal power series (in fact of polynomials)
over an arbitrary commutative ring `R`:

`∏_{i < M} (1 - X^{b+c+2bi}) · ∏_{i < N} (1 - X^{b-c+2bi})
    = Σ_{k = -N}^{M} (-1)^k X^{b k² + c k} [M + N, N + k]_{X^{2b}}`

(`jtpModTwo_finite`; the sum is indexed by `j = N + k ∈ {0, …, M + N}` and the exponent
`b k² + c k` at `k = j - N` is the natural number `jtpModTwoExp b c N j`). For `N = 0` this is
Rothe's identity `jtpModTwo_rothe`; the induction on `N` uses the Pascal rule defining the
Gaussian binomial coefficients, so no negative powers of `X` and no division occur.
-/

open Finset PowerSeries

namespace Ising3D

/-- The exponent `b k² + c k` at `k = j - N`, as a natural number (for `c ≤ b` the integer
`b k² + c k` is nonnegative for every integer `k`). -/
def jtpModTwoExp (b c N j : ℕ) : ℕ :=
  ((b : ℤ) * ((j : ℤ) - N) ^ 2 + (c : ℤ) * ((j : ℤ) - N)).toNat

/-- For natural numbers `c ≤ b` and every integer `k`, `0 ≤ b k² + c k`. -/
theorem jtpModTwo_exp_nonneg (b c : ℕ) (hcb : c ≤ b) (k : ℤ) :
    0 ≤ (b : ℤ) * k ^ 2 + (c : ℤ) * k := by
  have hb : (0 : ℤ) ≤ (b : ℤ) - c := by omega
  have hc : (0 : ℤ) ≤ c := by positivity
  have hk : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith [mul_nonneg hb (sq_nonneg k), mul_nonneg hc hk]

/-- For natural numbers `c < b` and every integer `k`, `|k| ≤ b k² + c k`. -/
theorem jtpModTwo_natAbs_le (b c : ℕ) (hcb : c < b) (k : ℤ) :
    (k.natAbs : ℤ) ≤ (b : ℤ) * k ^ 2 + (c : ℤ) * k := by
  have hb : (0 : ℤ) ≤ (b : ℤ) - c - 1 := by omega
  have hc : (0 : ℤ) ≤ c := by positivity
  rcases le_or_gt 0 k with hk | hk
  · rw [Int.natAbs_of_nonneg hk]
    nlinarith [mul_nonneg hb (mul_nonneg hk hk), mul_nonneg hc hk,
      mul_nonneg hc (mul_nonneg hk hk), mul_nonneg hk (show (0 : ℤ) ≤ k - 1 + 1 by omega),
      sq_nonneg (k - 1), sq_nonneg k]
  · have h1 : (0 : ℤ) ≤ -k - 1 := by omega
    have h2 : (0 : ℤ) ≤ -k := by omega
    have h3 : (k.natAbs : ℤ) = -k := by omega
    rw [h3]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ b by positivity) h1) h2, mul_nonneg h2 hb]

/-- The natural number `jtpModTwoExp b c N j` is the integer `b k² + c k` at `k = j - N`. -/
theorem jtpModTwoExp_cast (b c : ℕ) (hcb : c ≤ b) (N j : ℕ) :
    ((jtpModTwoExp b c N j : ℕ) : ℤ) =
      (b : ℤ) * ((j : ℤ) - N) ^ 2 + (c : ℤ) * ((j : ℤ) - N) :=
  Int.toNat_of_nonneg (jtpModTwo_exp_nonneg b c hcb _)

/-- Shifting both indices: the exponent only depends on `k = j - N`. -/
theorem jtpModTwoExp_succ_succ (b c N j : ℕ) :
    jtpModTwoExp b c (N + 1) (j + 1) = jtpModTwoExp b c N j := by
  unfold jtpModTwoExp
  congr 1
  push_cast
  ring

/-- The exponent relation `E(k) + (b - c) + 2bN = E(k - 1) + 2bj` at `k = j - N`, where
`E(k) = b k² + c k`. -/
theorem jtpModTwoExp_shift (b c : ℕ) (hcb : c ≤ b) (N j : ℕ) :
    jtpModTwoExp b c N j + (b - c + 2 * b * N) = jtpModTwoExp b c (N + 1) j + 2 * b * j := by
  zify [hcb]
  rw [jtpModTwoExp_cast b c hcb, jtpModTwoExp_cast b c hcb]
  push_cast
  ring

/-- `j² = 2 · j(j-1)/2 + j`. -/
theorem jtpModTwo_two_mul_choose_two (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [jtpModTwo_choose_two_succ]
    nlinarith

/-- For `N = 0` the exponent is `b j² + c j = 2b · j(j-1)/2 + (b + c) j`. -/
theorem jtpModTwoExp_zero (b c j : ℕ) :
    jtpModTwoExp b c 0 j = 2 * b * j.choose 2 + (b + c) * j := by
  have h : 2 * (j.choose 2 : ℤ) + j = (j : ℤ) ^ 2 := by
    exact_mod_cast jtpModTwo_two_mul_choose_two j
  have e : (b : ℤ) * ((j : ℤ) - (0 : ℕ)) ^ 2 + (c : ℤ) * ((j : ℤ) - (0 : ℕ)) =
      ((2 * b * j.choose 2 + (b + c) * j : ℕ) : ℤ) := by
    push_cast
    linear_combination (-(b : ℤ)) * h
  rw [jtpModTwoExp, e, Int.toNat_natCast]

/-- The summation step of the induction for the finite Jacobi triple product: if
`t j · (-y) = u j`, `s (j+1) = t j + u (j+1)`, `s 0 = u 0` and `u (n+1) = 0`, then
`(Σ_{j ≤ n} t j) (1 - y) = Σ_{j ≤ n+1} s j`. -/
theorem jtpModTwo_sum_step {A : Type*} [CommRing A] (t u s : ℕ → A) (y : A) (n : ℕ)
    (hu : ∀ j, t j * -y = u j) (hs : ∀ j, s (j + 1) = t j + u (j + 1)) (hs0 : s 0 = u 0)
    (hun : u (n + 1) = 0) :
    (∑ j ∈ range (n + 1), t j) * (1 - y) = ∑ j ∈ range (n + 1 + 1), s j := by
  calc (∑ j ∈ range (n + 1), t j) * (1 - y)
      = ∑ j ∈ range (n + 1), t j + ∑ j ∈ range (n + 1), u j := by
        rw [sub_eq_add_neg, mul_add, mul_one, sum_mul]
        congr 1
        exact sum_congr rfl fun j _ ↦ hu j
    _ = ∑ j ∈ range (n + 1), t j + (∑ j ∈ range (n + 1), u (j + 1) + u 0) := by
        rw [← sum_range_succ' u (n + 1), sum_range_succ u (n + 1), hun, add_zero]
    _ = ∑ j ∈ range (n + 1), s (j + 1) + s 0 := by
        rw [hs0, ← add_assoc, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun j _ ↦ (hs j).symm
    _ = ∑ j ∈ range (n + 1 + 1), s j := (sum_range_succ' s (n + 1)).symm

variable (R : Type*) [CommRing R]

/-- **Finite Jacobi triple product**, one-variable form over a commutative ring: for `c ≤ b`,
`∏_{i < M} (1 - X^{b+c+2bi}) ∏_{i < N} (1 - X^{b-c+2bi})
  = Σ_{j ≤ M+N} (-1)^{j+N} X^{b k² + c k} [M + N, j]_{X^{2b}}` with `k = j - N`. -/
theorem jtpModTwo_finite (b c : ℕ) (hcb : c ≤ b) (M N : ℕ) :
    (∏ i ∈ range M, (1 - (X : R⟦X⟧) ^ (b + c + 2 * b * i))) *
        ∏ i ∈ range N, (1 - (X : R⟦X⟧) ^ (b - c + 2 * b * i)) =
      ∑ j ∈ range (M + N + 1), (-1) ^ (j + N) * X ^ jtpModTwoExp b c N j *
        jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (M + N) j := by
  induction N with
  | zero =>
    have h1 : ∏ i ∈ range M, (1 - (X : R⟦X⟧) ^ (b + c + 2 * b * i)) =
        ∏ i ∈ range M, (1 - X ^ (b + c) * (X ^ (2 * b)) ^ i) :=
      prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_add]
    rw [range_zero, prod_empty, mul_one, h1, jtpModTwo_rothe]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [jtpModTwoExp_zero, add_zero, add_zero]
    ring
  | succ N ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    refine jtpModTwo_sum_step _
      (fun j ↦ (-1) ^ (j + N + 1) * X ^ jtpModTwoExp b c (N + 1) j *
        ((X : R⟦X⟧) ^ (2 * b)) ^ j * jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (M + N) j)
      _ _ (M + N) ?_ ?_ ?_ ?_
    · intro j
      have hX : (X : R⟦X⟧) ^ jtpModTwoExp b c N j * X ^ (b - c + 2 * b * N) =
          X ^ jtpModTwoExp b c (N + 1) j * (X ^ (2 * b)) ^ j := by
        rw [← pow_mul, ← pow_add, ← pow_add, jtpModTwoExp_shift b c hcb]
      linear_combination
        (-(-1) ^ (j + N) * jtpModTwoGauss ((X : R⟦X⟧) ^ (2 * b)) (M + N) j) * hX
    · intro j
      rw [jtpModTwoExp_succ_succ, show M + (N + 1) = M + N + 1 from rfl,
        jtpModTwoGauss_succ_succ]
      ring
    · simp
    · rw [jtpModTwoGauss_of_lt _ _ _ (Nat.lt_succ_self _), mul_zero]

end Ising3D
