import Ising.Shared.Foundations.Prelude

/-!
# Paper II, stage P2D: the inverse moment transform as finite binomial identities

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`, proof of Theorem `thm:pressure-uniqueness`, lines 170-192) and
Appendix B.1 (`appendices/B-integer-reconstruction.tex`, lines 10-39). Pure algebra: no Ising
object occurs in this file.

The moment transform (eq:moment) is
`C_n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) G_m` (`p2D_fwd`), and the paper's inverse
(eq:inverse-moment) is
`G_m = (-1)^m + Σ_{j=1}^{m} (-1)^{m-j} (m/j) binom(m+j-1, m-j) C_j` (`p2D_inv`). The rational
number `(m/j) binom(m+j-1, m-j)` is the integer `2 binom(m+j, m-j) - binom(m+j-1, m-j)`
(`p2D_invKer`, `p2D_invKer_rat`).

* `p2D_coeff_inv_one_add_pow`: `[t^k] (1+t)^{-d} = (-1)^k binom(d+k-1, k)`, in particular
  `[t^{m-j}] (1+t)^{-2j} = (-1)^{m-j} binom(m+j-1, m-j)` (section 6.3, l.177-178);
* `p2D_invKer_rat`, `p2D_invKer_self`: the integrality identity and the unit diagonal (l.184-188);
* `p2D_factorial_identity`, `p2D_factorial_identity_rat`: the displayed identity of Appendix B.1
  (l.20-23), with `n = 0` included;
* `p2D_vandermonde`: the coefficient `[t^{m-n}] (1-t)^{m+n} (1-t)^{-(m+n)}` (l.24-33);
* `p2D_orthogonality`, `p2D_orthogonality_rat`: the displayed orthogonality relation (l.27-33);
* `p2D_constant_cancel`, `p2D_constant_cancel_rat`: the constant terms cancel (l.35-39);
* `p2D_inv_fwd`, `p2D_fwd_inv`, `p2D_moment_iff`, `p2D_fwd_determines`, `p2D_mutually_inverse`:
  the two transformations are mutually inverse, triangular, integral, with unit diagonal, and
  the first `N` terms of one sequence determine the first `N` terms of the other (l.189-192).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The integer kernel of the inverse moment transform (eq:inverse-moment):
`2 binom(m+j, m-j) - binom(m+j-1, m-j)` for `j ≤ m` and `0` for `j > m`. For `1 ≤ j ≤ m` it is
the paper's `(m/j) binom(m+j-1, m-j)` (`p2D_invKer_cast`); for `j = 0 < m` it is `2`, the value
used for the constant term in Appendix B.1. -/
def p2D_invKer (m j : ℕ) : ℤ :=
  if j ≤ m then 2 * (Nat.choose (m + j) (m - j) : ℤ) - (Nat.choose (m + j - 1) (m - j) : ℤ)
  else 0

/-- Absorption: for `1 ≤ j ≤ m`, `binom(m+j-1, m-j) (m+j) = binom(m+j, m-j) · 2j`. -/
theorem p2D_choose_absorb (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    Nat.choose (m + j - 1) (m - j) * (m + j) = Nat.choose (m + j) (m - j) * (2 * j) := by
  have h := Nat.choose_mul_succ_eq (m + j - 1) (m - j)
  have e1 : m + j - 1 + 1 = m + j := by omega
  have e2 : m + j - (m - j) = 2 * j := by omega
  rw [e1, e2] at h
  exact h

/-- **The integrality identity of section 6.3** (l.185-187): for `1 ≤ j ≤ m`,
`(m/j) binom(m+j-1, m-j) = 2 binom(m+j, m-j) - binom(m+j-1, m-j)`. -/
theorem p2D_invKer_rat (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (m : ℚ) / j * (Nat.choose (m + j - 1) (m - j) : ℚ) =
      2 * (Nat.choose (m + j) (m - j) : ℚ) - (Nat.choose (m + j - 1) (m - j) : ℚ) := by
  have h := p2D_choose_absorb m j hj hjm
  have hq : (Nat.choose (m + j - 1) (m - j) : ℚ) * ((m : ℚ) + j) =
      (Nat.choose (m + j) (m - j) : ℚ) * (2 * j) := by exact_mod_cast h
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linear_combination hq

/-- For `1 ≤ j ≤ m` the integer kernel is the paper's coefficient
`(m/j) binom(m+j-1, m-j)` of `C_j` in (eq:inverse-moment). -/
theorem p2D_invKer_cast (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    ((p2D_invKer m j : ℤ) : ℚ) = (m : ℚ) / j * (Nat.choose (m + j - 1) (m - j) : ℚ) := by
  rw [p2D_invKer_rat m j hj hjm]
  simp only [p2D_invKer, hjm, ↓reduceIte]
  push_cast
  ring

/-- **Unit diagonal** (section 6.3, l.184: "the coefficient of `C_m` is one"). -/
theorem p2D_invKer_self (m : ℕ) : p2D_invKer m m = 1 := by
  simp [p2D_invKer]

/-- The inverse kernel is triangular: it vanishes for `j > m`. -/
theorem p2D_invKer_of_lt (m j : ℕ) (h : m < j) : p2D_invKer m j = 0 := by
  simp [p2D_invKer, Nat.not_le.mpr h]

/-- The value `2` of the kernel at `j = 0 < m` (the term `j = 0` of the constant-term
convolution of Appendix B.1). -/
theorem p2D_invKer_zero (m : ℕ) (hm : 1 ≤ m) : p2D_invKer m 0 = 2 := by
  have h : Nat.choose (m - 1) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [p2D_invKer, h]

/-- For `1 ≤ j ≤ m`: `j K(m,j) = m binom(m+j-1, m-j)`, in the integers. -/
theorem p2D_invKer_mul (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (j : ℤ) * p2D_invKer m j = (m : ℤ) * (Nat.choose (m + j - 1) (m - j) : ℤ) := by
  have h := p2D_choose_absorb m j hj hjm
  have hz : (Nat.choose (m + j - 1) (m - j) : ℤ) * ((m : ℤ) + j) =
      (Nat.choose (m + j) (m - j) : ℤ) * (2 * j) := by exact_mod_cast h
  simp only [p2D_invKer, hjm, ↓reduceIte]
  linear_combination (-1 : ℤ) * hz

/-- The series `Σ_k (-1)^k binom(d+k-1, k) t^k` (Mathlib's `invOneSubPow` at `-t`) is inverse to
`(1+t)^d`. -/
theorem p2D_inv_one_add_pow_mul {R : Type*} [CommRing R] (d : ℕ) :
    rescale (-1 : R) (invOneSubPow R d).val * (1 + X) ^ d = 1 := by
  have h : rescale (-1 : R) ((1 - X : R⟦X⟧) ^ d) = (1 + X) ^ d := by
    rw [map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add]
  rw [← h, ← map_mul, ← invOneSubPow_inv_eq_one_sub_pow R d, (invOneSubPow R d).val_inv, map_one]

/-- The coefficients of `(1-t)^{-d}`: `[t^k] (1-t)^{-d} = binom(d+k-1, k)`, `d = 0` included. -/
theorem p2D_coeff_invOneSubPow {R : Type*} [CommRing R] (d k : ℕ) :
    coeff k (invOneSubPow R d).val = (Nat.choose (d + k - 1) k : R) := by
  cases d with
  | zero =>
    show coeff k (1 : R⟦X⟧) = _
    rw [coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : Nat.choose (k - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this, hk.ne']
  | succ d =>
    show coeff k (mk fun n => (Nat.choose (d + n) d : R)) = _
    rw [coeff_mk]
    have : d + 1 + k - 1 = d + k := by omega
    rw [this, Nat.choose_symm_add]

/-- **Coefficients of `(1+t)^{-d}`**: if `S (1+t)^d = 1`, then
`[t^k] S = (-1)^k binom(d+k-1, k)`, over every commutative ring. -/
theorem p2D_coeff_inv_one_add_pow {R : Type*} [CommRing R] (d k : ℕ) (S : R⟦X⟧)
    (hS : S * (1 + X) ^ d = 1) :
    coeff k S = (-1) ^ k * (Nat.choose (d + k - 1) k : R) := by
  have hT := p2D_inv_one_add_pow_mul (R := R) d
  have hST : S = rescale (-1 : R) (invOneSubPow R d).val := by
    calc S = S * (rescale (-1 : R) (invOneSubPow R d).val * (1 + X) ^ d) := by
          rw [hT, mul_one]
      _ = (S * (1 + X) ^ d) * rescale (-1 : R) (invOneSubPow R d).val := by ring
      _ = _ := by rw [hS, one_mul]
  rw [hST, coeff_rescale, p2D_coeff_invOneSubPow]

/-- **Section 6.3, l.177-178**: for `j ≤ m`,
`[t^{m-j}] (1+t)^{-2j} = (-1)^{m-j} binom(m+j-1, m-j)` (the paper states it for `1 ≤ j ≤ m`). -/
theorem p2D_coeff_inv_one_add_sq_pow {R : Type*} [CommRing R] (m j : ℕ) (hjm : j ≤ m)
    (S : R⟦X⟧) (hS : S * (1 + X) ^ (2 * j) = 1) :
    coeff (m - j) S = (-1) ^ (m - j) * (Nat.choose (m + j - 1) (m - j) : R) := by
  rw [p2D_coeff_inv_one_add_pow (2 * j) (m - j) S hS]
  have : 2 * j + (m - j) - 1 = m + j - 1 := by omega
  rw [this]

open Nat in
/-- A product of two binomial coefficients, compared by factorials: if `q + a = p + b`,
`b + s = q + 1` and `s + a = p + 1`, then
`(p+1) binom(q+a, a) binom(b+s, s) = (q+1) binom(s+a, a) binom(p+b, b)`. -/
theorem p2D_choose_aux (q a b s p : ℕ) (h1 : q + a = p + b) (h2 : b + s = q + 1)
    (h3 : s + a = p + 1) :
    (p + 1) * (Nat.choose (q + a) a * Nat.choose (b + s) s) =
      (q + 1) * (Nat.choose (s + a) a * Nat.choose (p + b) b) := by
  have e1 := Nat.add_choose_mul_factorial_mul_factorial q a
  have e2 : (b + s).choose s * b ! * s ! = (q + 1) * q ! := by
    rw [Nat.add_choose_mul_factorial_mul_factorial, h2, Nat.factorial_succ]
  have e3 : (s + a).choose a * s ! * a ! = (p + 1) * p ! := by
    rw [Nat.add_choose_mul_factorial_mul_factorial, h3, Nat.factorial_succ]
  have e4 : (p + b).choose b * p ! * b ! = (q + a)! := by
    rw [Nat.add_choose_mul_factorial_mul_factorial, h1]
  have hD : 0 < q ! * a ! * b ! * s ! * p ! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hD
  calc (p + 1) * ((q + a).choose a * (b + s).choose s) * (q ! * a ! * b ! * s ! * p !)
      = (p + 1) * ((q + a).choose a * q ! * a !) * ((b + s).choose s * b ! * s !) * p ! := by
        ring
    _ = (p + 1) * (q + a)! * ((q + 1) * q !) * p ! := by rw [e1, e2]
    _ = (q + 1) * ((p + 1) * p !) * (q + a)! * q ! := by ring
    _ = (q + 1) * ((s + a).choose a * s ! * a !) * ((p + b).choose b * p ! * b !) * q ! := by
        rw [e3, e4]
    _ = (q + 1) * ((s + a).choose a * (p + b).choose b) * (q ! * a ! * b ! * s ! * p !) := by
        ring

/-- **The displayed identity of Appendix B.1** (l.20-23) over the natural numbers, cleared of
denominators: for `1 ≤ j` and `n ≤ j ≤ m`,
`(m+n) binom(m+j-1, m-j) binom(2j, j+n) = 2j binom(m+n, m-j) binom(m+j-1, j-n)`. -/
theorem p2D_choose_identity (m j n : ℕ) (hj1 : 1 ≤ j) (hn : n ≤ j) (hj : j ≤ m) :
    (m + n) * (Nat.choose (m + j - 1) (m - j) * Nat.choose (2 * j) (j + n)) =
      (2 * j) * (Nat.choose (m + n) (m - j) * Nat.choose (m + j - 1) (j - n)) := by
  have h := p2D_choose_aux (2 * j - 1) (m - j) (j - n) (j + n) (m + n - 1) (by omega)
    (by omega) (by omega)
  have e1 : 2 * j - 1 + (m - j) = m + j - 1 := by omega
  have e2 : j - n + (j + n) = 2 * j := by omega
  have e3 : j + n + (m - j) = m + n := by omega
  have e4 : m + n - 1 + (j - n) = m + j - 1 := by omega
  have e5 : m + n - 1 + 1 = m + n := by omega
  have e6 : 2 * j - 1 + 1 = 2 * j := by omega
  rw [e1, e2, e3, e4, e5, e6] at h
  exact h

/-- **The displayed identity of Appendix B.1** (l.20-23), cleared of denominators and with the
integer kernel: for `m ≥ 1` and `n ≤ j ≤ m`,
`(m+n) K(m,j) binom(2j, j+n) = 2m binom(m+n, m-j) binom(m+j-1, j-n)`. The case `n = 0` is the
one the paper uses for the constant term (l.35-36). -/
theorem p2D_factorial_identity (m j n : ℕ) (hm : 1 ≤ m) (hn : n ≤ j) (hj : j ≤ m) :
    ((m + n : ℕ) : ℤ) * p2D_invKer m j * (Nat.choose (2 * j) (j + n) : ℤ) =
      2 * (m : ℤ) * (Nat.choose (m + n) (m - j) : ℤ) *
        (Nat.choose (m + j - 1) (j - n) : ℤ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain rfl : n = 0 := by omega
    rw [p2D_invKer_zero m hm]
    simp
    ring
  · have hk := p2D_invKer_mul m j hj1 hj
    have hc : ((m + n : ℕ) : ℤ) * ((Nat.choose (m + j - 1) (m - j) : ℤ) *
        (Nat.choose (2 * j) (j + n) : ℤ)) =
        (2 * (j : ℤ)) * ((Nat.choose (m + n) (m - j) : ℤ) *
          (Nat.choose (m + j - 1) (j - n) : ℤ)) := by
      exact_mod_cast p2D_choose_identity m j n hj1 hn hj
    have hj0 : (j : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hj0
    linear_combination (((m + n : ℕ) : ℤ) * (Nat.choose (2 * j) (j + n) : ℤ)) * hk +
      (m : ℤ) * hc

/-- **The displayed identity of Appendix B.1** (l.20-23) as printed:
`(m/j) binom(m+j-1, m-j) binom(2j, j+n) = (2m/(m+n)) binom(m+n, m-j) binom(m+j-1, j-n)` for
`1 ≤ j`, `n ≤ j ≤ m` (the paper has `1 ≤ n`; `n = 0` is its constant-term case). -/
theorem p2D_factorial_identity_rat (m j n : ℕ) (hj1 : 1 ≤ j) (hn : n ≤ j) (hj : j ≤ m) :
    (m : ℚ) / j * (Nat.choose (m + j - 1) (m - j) : ℚ) * (Nat.choose (2 * j) (j + n) : ℚ) =
      2 * (m : ℚ) / (m + n) * (Nat.choose (m + n) (m - j) : ℚ) *
        (Nat.choose (m + j - 1) (j - n) : ℚ) := by
  have hc : ((m : ℚ) + n) * ((Nat.choose (m + j - 1) (m - j) : ℚ) *
      (Nat.choose (2 * j) (j + n) : ℚ)) =
      (2 * (j : ℚ)) * ((Nat.choose (m + n) (m - j) : ℚ) *
        (Nat.choose (m + j - 1) (j - n) : ℚ)) := by
    exact_mod_cast p2D_choose_identity m j n hj1 hn hj
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn : ((m : ℚ) + n) ≠ 0 := by
    have : ((m + n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact_mod_cast this
  field_simp
  linear_combination (m : ℚ) * hc

/-- `[t^p] (1-t)^N = (-1)^p binom(N, p)`, over every commutative ring. -/
theorem p2D_coeff_one_sub_X_pow {R : Type*} [CommRing R] (N p : ℕ) :
    coeff p ((1 - X : R⟦X⟧) ^ N) = (-1) ^ p * (Nat.choose N p : R) := by
  have h : (1 - X : R⟦X⟧) ^ N =
      rescale (-1 : R) (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow,
      map_add, map_one, rescale_neg_one_X, sub_eq_add_neg]
  rw [h, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- **The convolution of Appendix B.1** (l.24-33): for `m ≥ 1` and `n ≤ m`,
`Σ_{j=n}^{m} (-1)^{m-j} binom(m+n, m-j) binom(m+j-1, j-n) = [t^{m-n}] (1-t)^{m+n} (1-t)^{-(m+n)}`,
which is `1` for `n = m` and `0` for `n < m`. -/
theorem p2D_vandermonde (m n : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) :
    ∑ j ∈ Finset.Icc n m, (-1 : ℤ) ^ (m - j) * (Nat.choose (m + n) (m - j) : ℤ) *
        (Nat.choose (m + j - 1) (j - n) : ℤ) = if n = m then 1 else 0 := by
  have hN : ((1 - X : ℤ⟦X⟧) ^ (m + n)) * (invOneSubPow ℤ (m + n)).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow ℤ (m + n)]
    exact (invOneSubPow ℤ (m + n)).inv_val
  have hc := congrArg (coeff (m - n)) hN
  rw [coeff_mul, coeff_one] at hc
  have hsum : ∑ j ∈ Finset.Icc n m, (-1 : ℤ) ^ (m - j) * (Nat.choose (m + n) (m - j) : ℤ) *
      (Nat.choose (m + j - 1) (j - n) : ℤ) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - n),
        coeff x.1 ((1 - X : ℤ⟦X⟧) ^ (m + n)) * coeff x.2 (invOneSubPow ℤ (m + n)).val := by
    refine Finset.sum_nbij' (fun j ↦ (m - j, j - n)) (fun x ↦ n + x.2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      show m - j + (j - n) = m - n
      omega
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      show n + (j - n) = j
      omega
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      ext
      · show m - (n + x.2) = x.1
        omega
      · show n + x.2 - n = x.2
        omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [p2D_coeff_one_sub_X_pow, p2D_coeff_invOneSubPow]
      have : m + n + (j - n) - 1 = m + j - 1 := by omega
      rw [this]
  rw [hsum, hc]
  have : (m - n = 0) ↔ (n = m) := by omega
  simp only [this]

/-- **The orthogonality relation of Appendix B.1** (l.27-33), integer form: for `1 ≤ n ≤ m`,
`Σ_{j=n}^{m} (-1)^{m-j} K(m,j) binom(2j, j+n) = [n = m]`. This is the statement that
(eq:inverse-moment) inverts (eq:moment). -/
theorem p2D_orthogonality (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ j ∈ Finset.Icc n m, (-1 : ℤ) ^ (m - j) * p2D_invKer m j *
        (Nat.choose (2 * j) (j + n) : ℤ) = if n = m then 1 else 0 := by
  have hm : 1 ≤ m := by omega
  have hV := p2D_vandermonde m n hm hnm
  have hmul : ((m + n : ℕ) : ℤ) * ∑ j ∈ Finset.Icc n m, (-1 : ℤ) ^ (m - j) * p2D_invKer m j *
      (Nat.choose (2 * j) (j + n) : ℤ) = 2 * (m : ℤ) * (if n = m then 1 else 0) := by
    rw [← hV, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have := p2D_factorial_identity m j n hm hj.1 hj.2
    linear_combination ((-1 : ℤ) ^ (m - j)) * this
  have hmn : ((m + n : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h : n = m
  · subst h
    simp only [↓reduceIte] at hmul ⊢
    apply mul_left_cancel₀ hmn
    rw [hmul]
    push_cast
    ring
  · simp only [h, ↓reduceIte] at hmul ⊢
    rw [mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hmn

/-- **The orthogonality relation of Appendix B.1** (l.27-33) as printed: for `1 ≤ n ≤ m`,
`Σ_{j=n}^{m} (-1)^{m-j} (m/j) binom(m+j-1, m-j) binom(2j, j+n)` is `1` for `n = m` and `0` for
`n < m`. -/
theorem p2D_orthogonality_rat (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ j ∈ Finset.Icc n m, (-1 : ℚ) ^ (m - j) * ((m : ℚ) / j) *
        (Nat.choose (m + j - 1) (m - j) : ℚ) * (Nat.choose (2 * j) (j + n) : ℚ) =
      if n = m then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (p2D_orthogonality m n hn hnm)
  rw [Int.cast_sum] at h
  rw [show ((if n = m then (1 : ℤ) else 0 : ℤ) : ℚ) = if n = m then 1 else 0 by
    split_ifs <;> simp] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [Int.cast_mul, Int.cast_mul, p2D_invKer_cast m j (by omega) hj.2]
  push_cast
  ring

/-- **The constant terms cancel** (Appendix B.1, l.35-39), integer form: for `m ≥ 1`,
`(-1)^m + Σ_{j=1}^{m} (-1)^{m-j} K(m,j) · ½ binom(2j, j) = 0`. -/
theorem p2D_constant_cancel (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℤ) ^ m + ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (m - j) * p2D_invKer m j *
        ((Nat.centralBinom j / 2 : ℕ) : ℤ) = 0 := by
  have hV := p2D_vandermonde m 0 hm (Nat.zero_le m)
  have h0 : ¬ (0 = m) := by omega
  simp only [h0, ↓reduceIte] at hV
  have hI : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.sum_insert (by simp)] at hV
  simp only [Nat.sub_zero, add_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
    mul_one] at hV
  rw [← hV]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hf := p2D_factorial_identity m j 0 hm (Nat.zero_le j) hj.2
  simp only [add_zero, Nat.sub_zero] at hf
  have hcb : ((Nat.centralBinom j / 2 : ℕ) : ℤ) * 2 = (Nat.choose (2 * j) j : ℤ) := by
    have h2 := Nat.div_mul_cancel (Nat.two_dvd_centralBinom_of_one_le (by omega : 0 < j))
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h2
  have h2 : (2 * (m : ℤ)) ≠ 0 := by
    have : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  apply mul_left_cancel₀ h2
  linear_combination ((-1 : ℤ) ^ (m - j) * (m : ℤ) * p2D_invKer m j) * hcb +
    ((-1 : ℤ) ^ (m - j)) * hf

/-- **The constant terms cancel** (Appendix B.1, l.35-39) as printed: for `m > 0`,
`(-1)^m + Σ_{j=1}^{m} (-1)^{m-j} (m/j) binom(m+j-1, m-j) · binom(2j, j)/2 = 0`. -/
theorem p2D_constant_cancel_rat (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℚ) ^ m + ∑ j ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (m - j) * ((m : ℚ) / j) *
        (Nat.choose (m + j - 1) (m - j) : ℚ) * ((Nat.choose (2 * j) j : ℚ) / 2) = 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (p2D_constant_cancel m hm)
  rw [Int.cast_add, Int.cast_sum, Int.cast_zero, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [Int.cast_mul, Int.cast_mul, p2D_invKer_cast m j hj.1 hj.2]
  have hcb : (((Nat.centralBinom j / 2 : ℕ) : ℤ) : ℚ) = (Nat.choose (2 * j) j : ℚ) / 2 := by
    rw [Int.cast_natCast, Nat.cast_div (Nat.two_dvd_centralBinom_of_one_le (by omega))
      (by norm_num), Nat.centralBinom_eq_two_mul_choose]
    norm_num
  rw [hcb]
  push_cast
  ring

/-! ### The two transformations on sequences -/

/-- The moment transform (eq:moment) on sequences in a commutative ring:
`(p2D_fwd G) n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) G_m`. For `n ≥ 1` the central
binomial coefficient is even; the term `n = 0` is `0` and is not used. -/
def p2D_fwd {R : Type*} [CommRing R] (G : ℕ → R) (n : ℕ) : R :=
  ((n.centralBinom / 2 : ℕ) : R) +
    ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * G m

/-- The inverse moment transform (eq:inverse-moment) on sequences in a commutative ring:
`(p2D_inv C) m = (-1)^m + Σ_{j=1}^{m} (-1)^{m-j} K(m,j) C_j`, with the integer kernel
`K(m,j) = (m/j) binom(m+j-1, m-j)`. -/
def p2D_inv {R : Type*} [CommRing R] (C : ℕ → R) (m : ℕ) : R :=
  (-1) ^ m + ∑ j ∈ Finset.Icc 1 m, ((-1) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) * C j

/-- `(p2D_inv C) m` depends only on `C_1, …, C_m`. -/
theorem p2D_inv_congr {R : Type*} [CommRing R] (C D : ℕ → R) (m : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → C j = D j) : p2D_inv C m = p2D_inv D m := by
  unfold p2D_inv
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [h j hj.1 hj.2]

/-- `(p2D_fwd G) n` depends only on `G_1, …, G_n`. -/
theorem p2D_fwd_congr {R : Type*} [CommRing R] (G H : ℕ → R) (n : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n → G m = H m) : p2D_fwd G n = p2D_fwd H n := by
  unfold p2D_fwd
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [h j hj.1 hj.2]

/-- **(eq:inverse-moment) inverts (eq:moment)**: for every sequence `G` and `m ≥ 1`,
`p2D_inv (p2D_fwd G) m = G m`. -/
theorem p2D_inv_fwd {R : Type*} [CommRing R] (G : ℕ → R) (m : ℕ) (hm : 1 ≤ m) :
    p2D_inv (p2D_fwd G) m = G m := by
  have hcc : (-1 : R) ^ m + ∑ j ∈ Finset.Icc 1 m,
      ((-1 : R) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) *
        ((Nat.centralBinom j / 2 : ℕ) : R) = 0 := by
    have h := congrArg (Int.cast : ℤ → R) (p2D_constant_cancel m hm)
    rw [Int.cast_add, Int.cast_sum, Int.cast_zero, Int.cast_pow, Int.cast_neg,
      Int.cast_one] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
  have hort : ∀ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc k m,
      ((-1 : R) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) * (Nat.choose (2 * j) (j + k) : R) =
        if k = m then 1 else 0 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have h := congrArg (Int.cast : ℤ → R) (p2D_orthogonality m k hk.1 hk.2)
    rw [Int.cast_sum] at h
    rw [show ((if k = m then (1 : ℤ) else 0 : ℤ) : R) = if k = m then 1 else 0 by
      split_ifs <;> simp] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
  unfold p2D_inv p2D_fwd
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← add_assoc, hcc, zero_add]
  rw [Finset.sum_comm' (s' := fun k ↦ Finset.Icc k m) (t' := Finset.Icc 1 m)
    (by intro j k; simp only [Finset.mem_Icc]; omega)]
  calc ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc k m,
        (-1 : R) ^ (m - j) * ((p2D_invKer m j : ℤ) : R) *
          ((Nat.choose (2 * j) (j + k) : R) * G k)
      = ∑ k ∈ Finset.Icc 1 m, (if k = m then 1 else 0) * G k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← hort k hk, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = G m := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc, hm,
          le_refl, and_self, ↓reduceIte]

/-- The inverse transform is injective on initial segments (unit triangularity): if `p2D_inv C`
and `p2D_inv D` agree in the terms `1, …, N`, then so do `C` and `D`. -/
theorem p2D_inv_inj {R : Type*} [CommRing R] (C D : ℕ → R) (N : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ N → p2D_inv C m = p2D_inv D m) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N → C m = D m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmN
    have hsplit : ∀ E : ℕ → R, p2D_inv E m = (-1) ^ m + ∑ j ∈ Finset.Icc 1 (m - 1),
        ((-1) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) * E j + E m := by
      intro E
      unfold p2D_inv
      have hI : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), p2D_invKer_self]
      simp only [Nat.sub_self, pow_zero, Int.cast_one, one_mul]
      ring
    have h1 := h m hm hmN
    rw [hsplit C, hsplit D] at h1
    have hsum : ∑ j ∈ Finset.Icc 1 (m - 1), ((-1) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) * C j =
        ∑ j ∈ Finset.Icc 1 (m - 1), ((-1) ^ (m - j) * ((p2D_invKer m j : ℤ) : R)) * D j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [ih j (by omega) hj.1 (by omega)]
    rw [hsum] at h1
    exact add_left_cancel h1

/-- **(eq:moment) inverts (eq:inverse-moment)**: for every sequence `C` and `n ≥ 1`,
`p2D_fwd (p2D_inv C) n = C n`. -/
theorem p2D_fwd_inv {R : Type*} [CommRing R] (C : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    p2D_fwd (p2D_inv C) n = C n :=
  p2D_inv_inj _ _ n (fun m hm _ ↦ p2D_inv_fwd (p2D_inv C) m hm) n hn le_rfl

/-- **The two transformations are mutually inverse and triangular** (section 6.3, l.189-192):
for sequences `G`, `C` and every `N`, the relations `C_n = (eq:moment)` for `1 ≤ n ≤ N` hold if
and only if the relations `G_m = (eq:inverse-moment)` hold for `1 ≤ m ≤ N`. -/
theorem p2D_moment_iff {R : Type*} [CommRing R] (G C : ℕ → R) (N : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ N → C n = p2D_fwd G n) ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ N → G m = p2D_inv C m := by
  constructor
  · intro h m hm hmN
    rw [← p2D_inv_fwd G m hm]
    exact p2D_inv_congr _ _ m fun j hj hjm ↦ (h j hj (by omega)).symm
  · intro h n hn hnN
    rw [← p2D_fwd_inv C n hn]
    exact p2D_fwd_congr _ _ n fun j hj hjn ↦ (h j hj (by omega)).symm

/-- **"Determine ... and conversely"** (section 6.3, l.190-192): two sequences agree in the
terms `1, …, N` if and only if their moment transforms agree in the terms `1, …, N`. -/
theorem p2D_fwd_determines {R : Type*} [CommRing R] (G G' : ℕ → R) (N : ℕ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ N → G m = G' m) ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ N → p2D_fwd G n = p2D_fwd G' n := by
  constructor
  · intro h n hn hnN
    exact p2D_fwd_congr _ _ n fun j hj hjn ↦ h j hj (by omega)
  · intro h m hm hmN
    rw [← p2D_inv_fwd G m hm, ← p2D_inv_fwd G' m hm]
    exact p2D_inv_congr _ _ m fun j hj hjm ↦ h j hj (by omega)

/-- The matrix of the linear part of (eq:moment), truncated at order `N`: the entry `(n, m)`,
`1 ≤ n, m ≤ N` (indices shifted by one), is `binom(2n, n+m)`. -/
def p2D_fwdMat (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ (Nat.choose (2 * ((i : ℕ) + 1)) (((i : ℕ) + 1) + ((j : ℕ) + 1)) : ℤ)

/-- The matrix of the linear part of (eq:inverse-moment), truncated at order `N`: the entry
`(m, j)`, `1 ≤ m, j ≤ N` (indices shifted by one), is `(-1)^{m-j} K(m,j)`. -/
def p2D_invMat (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ (-1) ^ ((i : ℕ) - (j : ℕ)) * p2D_invKer ((i : ℕ) + 1) ((j : ℕ) + 1)

/-- The matrix form of the orthogonality relation of Appendix B.1:
`p2D_invMat N * p2D_fwdMat N = 1`. -/
theorem p2D_invMat_mul_fwdMat (N : ℕ) : p2D_invMat N * p2D_fwdMat N = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [p2D_invMat, p2D_fwdMat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℤ) ^ ((i : ℕ) - j) *
    p2D_invKer ((i : ℕ) + 1) (j + 1) *
      (Nat.choose (2 * (j + 1)) (j + 1 + ((k : ℕ) + 1)) : ℤ)) N]
  have hF : ∀ j ∈ Finset.range N, j ∉ Finset.Icc (k : ℕ) (i : ℕ) →
      (-1 : ℤ) ^ ((i : ℕ) - j) * p2D_invKer ((i : ℕ) + 1) (j + 1) *
        (Nat.choose (2 * (j + 1)) (j + 1 + ((k : ℕ) + 1)) : ℤ) = 0 := by
    intro j _ hj
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hj | hj
    · have : Nat.choose (2 * (j + 1)) (j + 1 + ((k : ℕ) + 1)) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [this, Nat.cast_zero, mul_zero]
    · rw [p2D_invKer_of_lt ((i : ℕ) + 1) (j + 1) (by omega), mul_zero, zero_mul]
  rw [← Finset.sum_subset (s₁ := Finset.Icc (k : ℕ) (i : ℕ)) (by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega) hF]
  rw [Matrix.one_apply]
  by_cases hki : (k : ℕ) ≤ i
  · have ho := p2D_orthogonality ((i : ℕ) + 1) ((k : ℕ) + 1) (by omega) (by omega)
    have hre : ∑ j ∈ Finset.Icc ((k : ℕ) + 1) ((i : ℕ) + 1),
        (-1 : ℤ) ^ ((i : ℕ) + 1 - j) * p2D_invKer ((i : ℕ) + 1) j *
          (Nat.choose (2 * j) (j + ((k : ℕ) + 1)) : ℤ) =
        ∑ j ∈ Finset.Icc (k : ℕ) (i : ℕ), (-1 : ℤ) ^ ((i : ℕ) - j) *
          p2D_invKer ((i : ℕ) + 1) (j + 1) *
            (Nat.choose (2 * (j + 1)) (j + 1 + ((k : ℕ) + 1)) : ℤ) := by
      refine Finset.sum_nbij' (fun j ↦ j - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        show j - 1 + 1 = j
        omega
      · intro j _
        show j + 1 - 1 = j
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    rw [← hre, ho]
    have : ((k : ℕ) + 1 = (i : ℕ) + 1) ↔ i = k := by
      rw [Fin.ext_iff]
      omega
    simp only [this]
  · have hik : i ≠ k := by
      intro h
      apply hki
      rw [h]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    simp [hik]

/-- **"Mutually inverse triangular transformations with integral coefficients and unit
diagonal"** (section 6.3, l.189-190): the integer matrices of the linear parts of (eq:moment)
and (eq:inverse-moment), truncated at any order, are inverse to each other, lower triangular,
with ones on the diagonal. -/
theorem p2D_mutually_inverse (N : ℕ) :
    p2D_invMat N * p2D_fwdMat N = 1 ∧ p2D_fwdMat N * p2D_invMat N = 1 ∧
      (∀ i j : Fin N, i < j → p2D_fwdMat N i j = 0 ∧ p2D_invMat N i j = 0) ∧
      ∀ i : Fin N, p2D_fwdMat N i i = 1 ∧ p2D_invMat N i i = 1 := by
  have h1 := p2D_invMat_mul_fwdMat N
  refine ⟨h1, mul_eq_one_comm.mp h1, ?_, ?_⟩
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    constructor
    · simp only [p2D_fwdMat, Matrix.of_apply]
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
    · simp only [p2D_invMat, Matrix.of_apply]
      rw [p2D_invKer_of_lt _ _ (by omega), mul_zero]
  · intro i
    constructor
    · simp only [p2D_fwdMat, Matrix.of_apply]
      rw [← two_mul, Nat.choose_self, Nat.cast_one]
    · simp only [p2D_invMat, Matrix.of_apply]
      rw [p2D_invKer_self]
      simp

end Ising3D
