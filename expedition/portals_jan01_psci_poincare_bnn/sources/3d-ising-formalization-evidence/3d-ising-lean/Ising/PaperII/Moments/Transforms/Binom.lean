import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: binomial identities and inequalities

Generic binomial facts used by `cubic_ising_onsager.tex` (inventory entries J79 and J103, generic
parts; the circle identity behind (ons:moment-poly)):

* tex 867: "The array of binomial coefficients has rational generating function
  `1/(1 - U(1+V))`": `exAA_binomSeries`, `exAA_binomSeries_mul`;
* tex 867: `n binom(k, n) = k binom(k-1, n-1)`: `exAA_choose_absorb`;
* tex 3926-3933 (the height estimate):
  `Σ_{j=0}^{k} binom(n+j-1, j) = binom(n+k, k)` (`exAA_hockey`),
  `binom(n+k, k) ≤ binom(3n, n)` for `k ≤ 2n` (`exAA_choose_le_three`),
  `binom(3n, n) ≤ (27/4)^n` (`exAA_choose_three`, `exAA_choose_three_real`; "the binomial
  probability with `3n` trials and success probability `1/3`"), and
  `(37 · 27/4)^n = (999/4)^n < 2^{8n}` for `n ≥ 1` (`exAA_height_const`);
* the circle identity (`exAA_circle_identity`): for `z` on the unit circle,
  `((1 + Re z)/2)^n = 4^{-n} (binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) Re z^m)`, the expansion
  of `(2 + z + z⁻¹)^n` that turns the power sums `q_m` into the moments `M_n` (tex 555-560).
-/

set_option autoImplicit false

namespace Ising3D

/-- The binomial array as a two-variable integer power series
`Σ_{k,j} binom(k, j) U^k V^j` (variable `0` is `U`, variable `1` is `V`). -/
noncomputable def exAA_binomSeries : MvPowerSeries (Fin 2) ℤ :=
  fun e ↦ (Nat.choose (e 0) (e 1) : ℤ)

/-- The coefficient of `U^k V^j` in the binomial series is `binom(k, j)`. -/
theorem exAA_binomSeries_coeff (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e exAA_binomSeries = (Nat.choose (e 0) (e 1) : ℤ) := by
  rfl

/-- Pascal's rule with its boundary cases, over `ℤ`:
`binom(k, j) - [k ≥ 1] binom(k-1, j) - [k ≥ 1, j ≥ 1] binom(k-1, j-1) = [k = 0 and j = 0]`,
the coefficient of `U^k V^j` in `(Σ binom(k, j) U^k V^j) (1 - U - U V)`. -/
theorem exAA_bn_pascal (k j : ℕ) :
    (Nat.choose k j : ℤ) - (if 1 ≤ k then (Nat.choose (k - 1) j : ℤ) else 0)
      - (if 1 ≤ k ∧ 1 ≤ j then (Nat.choose (k - 1) (j - 1) : ℤ) else 0)
      = if k = 0 ∧ j = 0 then 1 else 0 := by
  cases k with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ k =>
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_succ_succ']

/-- **The rational generating function of the binomial array (tex 867):**
`Σ_{k,j} binom(k, j) U^k V^j = 1/(1 - U(1+V))`, as the identity
`(Σ binom(k, j) U^k V^j) · (1 - U (1 + V)) = 1` in `ℤ⟦U, V⟧`. -/
theorem exAA_binomSeries_mul :
    exAA_binomSeries * (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) = 1 := by
  have h : exAA_binomSeries * (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) =
      exAA_binomSeries - MvPowerSeries.monomial (Finsupp.single 0 1) 1 * exAA_binomSeries
        - MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 *
          exAA_binomSeries := by
    rw [← mul_one (1 : ℤ), ← MvPowerSeries.monomial_mul_monomial, mul_one,
      ← MvPowerSeries.X_def, ← MvPowerSeries.X_def]
    ring
  rw [h]
  ext e
  have h1 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≤ e ↔ 1 ≤ e 0 := Finsupp.single_le_iff
  have h2 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≤ e ↔
      1 ≤ e 0 ∧ 1 ≤ e 1 := by
    rw [Finsupp.le_def, Fin.forall_fin_two]
    simp
  have h3 : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  rw [map_sub, map_sub, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_one, exAA_binomSeries_coeff]
  simp only [h1, h2, h3, exAA_binomSeries_coeff, one_mul, Finsupp.tsub_apply,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
  simpa using exAA_bn_pascal (e 0) (e 1)

/-- The absorption identity `n binom(k, n) = k binom(k-1, n-1)` for `n ≥ 1` (tex 867; natural
subtraction, both sides vanish for `k = 0`). -/
theorem exAA_choose_absorb (n k : ℕ) (hn : 1 ≤ n) :
    n * Nat.choose k n = k * Nat.choose (k - 1) (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]

/-- The hockey-stick identity of tex 3930: `Σ_{j=0}^{k} binom(n+j-1, j) = binom(n+k, k)`, the
coefficient sum of the expansion of `(1-y)^{-n}` (natural subtraction; for `n = 0` both sides
are `1`). -/
theorem exAA_hockey (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (n + j - 1) j = Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, Nat.add_sub_cancel,
      Nat.choose_succ_succ' (n + k) k]

/-- `binom(n+k, k) ≤ binom(3n, n)` for `k ≤ 2n` (tex 3931). -/
theorem exAA_choose_le_three (n k : ℕ) (hk : k ≤ 2 * n) :
    Nat.choose (n + k) k ≤ Nat.choose (3 * n) n := by
  rw [Nat.add_comm n k, Nat.choose_symm_add]
  exact Nat.choose_le_choose n (by omega)

/-- `binom(3n, n) ≤ (27/4)^n` (tex 3932), from the binomial probability with `3n` trials and
success probability `1/3`. -/
theorem exAA_choose_three (n : ℕ) : (Nat.choose (3 * n) n : ℚ) ≤ (27 / 4) ^ n := by
  have h := add_pow ((1 : ℚ) / 3) (2 / 3) (3 * n)
  have h1 : ((1 : ℚ) / 3 + 2 / 3) ^ (3 * n) = 1 := by norm_num
  rw [h1] at h
  have h2 : ((1 : ℚ) / 3) ^ n * (2 / 3) ^ (3 * n - n) * (Nat.choose (3 * n) n : ℚ) ≤ 1 := by
    refine le_of_le_of_eq ?_ h.symm
    exact Finset.single_le_sum
      (f := fun m ↦ ((1 : ℚ) / 3) ^ m * (2 / 3) ^ (3 * n - m) * (Nat.choose (3 * n) m : ℚ))
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (show n < 3 * n + 1 by omega))
  have h3 : 3 * n - n = 2 * n := by omega
  have h4 : ((1 : ℚ) / 3) ^ n * (2 / 3) ^ (2 * n) = (4 / 27) ^ n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [h3, h4] at h2
  have h5 : ((27 : ℚ) / 4) ^ n * (4 / 27) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have h6 : (0 : ℚ) < (4 / 27) ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  rw [h5, mul_comm]
  exact h2

/-- `binom(3n, n) ≤ (27/4)^n` over the reals. -/
theorem exAA_choose_three_real (n : ℕ) : (Nat.choose (3 * n) n : ℝ) ≤ (27 / 4) ^ n := by
  have h2 : ((Nat.choose (3 * n) n : ℚ) : ℝ) ≤ (((27 / 4 : ℚ) ^ n : ℚ) : ℝ) := by
    exact_mod_cast exAA_choose_three n
  push_cast at h2
  exact h2

/-- The constant of the height bound (tex 3932): `(37 · 27/4)^n = (999/4)^n < 2^{8n}` for
`n ≥ 1`. -/
theorem exAA_height_const (n : ℕ) (hn : 1 ≤ n) :
    ((37 : ℚ) * (27 / 4)) ^ n = (999 / 4) ^ n ∧ ((999 : ℚ) / 4) ^ n < 2 ^ (8 * n) := by
  refine ⟨by norm_num, ?_⟩
  rw [pow_mul]
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- Splitting a sum over `0 ≤ k ≤ 2n` around its centre `k = n`:
`Σ_{k=0}^{2n} f(k) = f(n) + Σ_{m=1}^{n} (f(n-m) + f(n+m))`. -/
theorem exAA_bn_sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), f k =
      f n + ∑ m ∈ Finset.Icc 1 n, (f (n - m) + f (n + m)) := by
  have ha : ∑ k ∈ Finset.Ico 0 n, f k = ∑ m ∈ Finset.Icc 1 n, f (n - m) := by
    refine Finset.sum_nbij' (fun k ↦ n - k) (fun m ↦ n - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 1
      omega
  have hb : ∑ k ∈ Finset.Ico (n + 1) (2 * n + 1), f k =
      ∑ m ∈ Finset.Icc 1 n, f (n + m) := by
    refine Finset.sum_nbij' (fun k ↦ k - n) (fun m ↦ n + m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
    · intro m _
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 1
      omega
  rw [Finset.sum_add_distrib, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive f (Nat.zero_le n) (show n ≤ 2 * n + 1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show n < 2 * n + 1 by omega), ha, hb]
  abel

open ComplexConjugate in
/-- The complex form of the circle identity: for `w ∈ ℂ` with `w · conj w = 1`,
`(2 + w + conj w)^n = binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) (w^m + conj(w^m))`,
the binomial expansion of `(1 + w)^{2n} (conj w)^n`. -/
theorem exAA_bn_circle_complex (w : ℂ) (hw : w * conj w = 1) (n : ℕ) :
    (2 + w + conj w) ^ n = (Nat.centralBinom n : ℂ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℂ) * (w ^ m + conj (w ^ m)) := by
  have h1 : (2 + w + conj w) ^ n = (w + 1) ^ (2 * n) * conj w ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    linear_combination (-(2 : ℂ) - w) * hw
  rw [h1, add_pow, Finset.sum_mul, exAA_bn_sum_split]
  congr 1
  · rw [one_pow, mul_one, Nat.centralBinom_eq_two_mul_choose, mul_right_comm, ← mul_pow, hw,
      one_pow, one_mul]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have e1 : w ^ (n + m) * conj w ^ n = w ^ m := by
      rw [pow_add, mul_right_comm, ← mul_pow, hw, one_pow, one_mul]
    have e2 : w ^ (n - m) * conj w ^ n = conj (w ^ m) := by
      have h2 : conj w ^ n = conj w ^ (n - m) * conj w ^ m := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul, map_pow]
    rw [Nat.choose_symm_of_eq_add (show 2 * n = (n - m) + (n + m) by omega), one_pow, one_pow]
    linear_combination (Nat.choose (2 * n) (n + m) : ℂ) * e2
      + (Nat.choose (2 * n) (n + m) : ℂ) * e1

open ComplexConjugate in
/-- The real form of the circle identity before normalisation: for `w ∈ ℂ` with `|w|² = 1`,
`(2 + 2 Re w)^n = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) Re(w^m)`. -/
theorem exAA_bn_circle_real (w : ℂ) (hw : Complex.normSq w = 1) (n : ℕ) :
    (2 + 2 * w.re) ^ n = (Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * (w ^ m).re := by
  have hc : w * conj w = 1 := by
    rw [Complex.mul_conj, hw, Complex.ofReal_one]
  have h2 : (2 : ℂ) + 2 * (w.re : ℂ) = 2 + w + conj w := by
    rw [add_assoc, Complex.add_conj]
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.mul_sum, h2, exAA_bn_circle_complex w hc n]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.add_conj]
  push_cast
  ring

/-- **The circle identity.** For `z` on the unit circle and `n ≥ 0`,
`((1 + Re z)/2)^n = 4^{-n} (binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) Re(z^m))`.
With `z = e^{iθ}` the left side is `cos^{2n}(θ/2)`; the identity is the expansion of
`(2 + z + z⁻¹)^n = z^{-n} (1 + z)^{2n}`. -/
theorem exAA_circle_identity (z : Circle) (n : ℕ) :
    ((1 + (z : ℂ).re) / 2) ^ n = (4 : ℝ)⁻¹ ^ n * ((Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * ((z : ℂ) ^ m).re) := by
  rw [← exAA_bn_circle_real (z : ℂ) (Circle.normSq_coe z) n, ← mul_pow]
  congr 1
  ring

end Ising3D
