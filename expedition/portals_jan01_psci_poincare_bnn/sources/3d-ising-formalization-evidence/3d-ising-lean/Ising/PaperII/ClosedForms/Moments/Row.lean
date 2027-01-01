import Ising.PaperII.ClosedForms.Moments.Back

/-!
# Stage ExAS (shared facts): the row formula and the two generating functions

The positive side of the question "does `a(n, k) = [y^k] B_n` have a closed form": for a fixed
column index `k` the dependence on the row index `n` IS a closed form, a finite sum of products
of binomial coefficients whose number of terms depends on `k` only.

* `exAS_row_B`: `a(n, k) = Σ_{j ≤ k} binom(n+j-1, j) [y^{k-j}] C_n` for `n ≥ 1` (division by
  `(1 - y)^n`; `binom(n+j-1, j)` is the coefficient of `y^j` in `(1 - y)^{-n}`,
  `exAS_neg_binomial`);
* `exAS_row_C_full`, `exAS_row_C`:
  `[y^r] C_n = [r = 0] ½ binom(2n, n) + Σ_m binom(2n, n+m) [y^r] q_m`, the sum over
  `1 ≤ m ≤ n`, or cut at the support bound `27 m² ≤ r³` (that is `m ≤ ⌊√(r³/27)⌋`,
  `exAS_mem_cut`) uniformly in `n`;
* `exAS_q_support`: the support law `[y^r] q_m = 0` unless `27 m² ≤ r³`;
* `exAS_row_formula`: the two steps combined; `exAS_row_closed_form`: for fixed `k` the
  constants `[y^{k-j}] q_m` (`j ≤ k`, `m ≤ ⌊√(k³/27)⌋`) are finitely many integers, and
  `a(n, k)` is the same finite binomial sum for every `n ≥ 1`.

The constants `[y^r] q_m` are the high-field coefficients of the model (cluster sums); the
formula is a closed form in `n` only.

The two generating functions `A = exAR_gf` (of `B_n`) and `Ã = exAR_Cgf` (of
`C_n = (1 - y)^n B_n`) on the level of coefficients:

* `exAS_C_coeff_arr`, `exAS_Cgf_coeff_gf`:
  `[σ^n y^k] Ã = Σ_{j ≤ k} (-1)^j binom(n, j) a(n, k - j)` for ALL `n` (the row `n = 0` is zero
  on both sides);
* `exAS_gf_coeff_Cgf`: conversely `[s^n y^k] A = Σ_{j ≤ k} binom(n+j-1, j) [σ^n y^{k-j}] Ã` for
  `n ≥ 1`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### Conventions -/

/-- The row `n = 0` of the array vanishes (`B_0 = 0` by convention; the paper uses `n ≥ 1`). -/
theorem exAS_arr_zero (k : ℕ) : exAR_arr 0 k = 0 := by
  rw [exAR_arr, exAO_B_zero, coeff_zero]

/-- The coefficients of `A = exAR_gf`: `[s^n y^k] A = a(n, k)`. -/
theorem exAS_gf_coeff (n k : ℕ) :
    MvPowerSeries.coeff (lowT_mono n k) exAR_gf = ((exAR_arr n k : ℤ) : ℂ) := by
  rw [MvPowerSeries.coeff_apply, exAR_gf, lowTM_mono_zero, lowTM_mono_one]

/-- The coefficients of `Ã = exAR_Cgf`: `[σ^n y^k] Ã = [y^k] C_n`. -/
theorem exAS_Cgf_coeff (n k : ℕ) :
    MvPowerSeries.coeff (lowT_mono n k) exAR_Cgf = (((exAE_C n).coeff k : ℤ) : ℂ) := by
  rw [MvPowerSeries.coeff_apply, exAR_Cgf, lowTM_mono_zero, lowTM_mono_one]

/-- **The negative binomial series at `n ≥ 1`:** `binom(n+j-1, j)` is the coefficient of `y^j`
in `(1 - y)^{-n}`, that is `(Σ_j binom(n+j-1, j) y^j) (1 - y)^n = 1` over `ℤ`. (For `n = 0`
the truncated subtraction would give `binom(j-1, j)`, which is `[j = 0]`, also correct.) -/
theorem exAS_neg_binomial (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.mk fun j ↦ ((Nat.choose (n + j - 1) j : ℕ) : ℤ)) *
      (1 - PowerSeries.X) ^ n = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have e : (fun j : ℕ ↦ ((Nat.choose (d + 1 + j - 1) j : ℕ) : ℤ)) =
      fun j : ℕ ↦ ((Nat.choose (d + j) d : ℕ) : ℤ) := by
    funext j
    rw [show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]
  rw [e]
  exact h

/-- The binomial theorem for `(1 - y)^n`: `[y^i] (1 - y)^n = (-1)^i binom(n, i)`. -/
theorem exAS_one_sub_pow_coeff (n i : ℕ) :
    ((1 - X : ℤ[X]) ^ n).coeff i = (-1) ^ i * (n.choose i : ℤ) := by
  induction n generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hi0 : i ≠ 0 := by omega
      rw [pow_zero, coeff_one, Nat.choose_eq_zero_of_lt hi]
      simp [hi0]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [coeff_zero_eq_eval_zero (_ * X), eval_mul, eval_X, mul_zero, ih]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- The constant `½ binom(2n, n)` of the row formula is the natural number
`n.centralBinom / 2`; the division is exact for `n ≥ 1`:
`2 · (n.centralBinom / 2) = binom(2n, n)`. -/
theorem exAS_half_centralBinom (n : ℕ) (hn : 1 ≤ n) :
    2 * (n.centralBinom / 2) = Nat.choose (2 * n) n :=
  Nat.mul_div_cancel' (Nat.two_dvd_centralBinom_of_one_le hn)

/-! ### The support law -/

/-- **The support law for the moment polynomials:** `[y^r] q_m = 0` unless `27 m² ≤ r³`
(a cluster of `m` sites has at least `6 m^{2/3}` boundary bonds; `[y^r] q_m = -[y^r ζ^m] ρ`). -/
theorem exAS_q_support (m r : ℕ) (h : r ^ 3 < 27 * m ^ 2) : (exAE_q m).coeff r = 0 := by
  have hq := exAO_coeff_rho_q r m
  rw [exAO_coeff_rho_eq_zero r m (Or.inr (Or.inl h))] at hq
  exact neg_eq_zero.1 hq.symm

/-- The cut of the range of `m` at the support bound: `m ≤ ⌊√(⌊r³/27⌋)⌋` iff `27 m² ≤ r³`
(that is `m ≤ (r/3)^{3/2}`). -/
theorem exAS_mem_cut (m r : ℕ) : m ≤ Nat.sqrt (r ^ 3 / 27) ↔ 27 * m ^ 2 ≤ r ^ 3 := by
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (by norm_num), mul_comm]

/-! ### The row formula -/

/-- **Row formula, first step** (division by `(1 - y)^n`): for `n ≥ 1` and all `k`,
`a(n, k) = Σ_{j=0}^{k} binom(n+j-1, j) [y^{k-j}] C_n`. -/
theorem exAS_row_B (n k : ℕ) (hn : 1 ≤ n) :
    exAR_arr n k = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose (n + j - 1) j : ℤ) * (exAE_C n).coeff (k - j) :=
  exAO_B_coeff n k hn

/-- **Row formula, second step, full range:** for all `n, r`,
`[y^r] C_n = [r = 0] ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) [y^r] q_m` (the definition
(ons:moment-poly) of `C_n` read coefficientwise; `½ binom(2n, n)` is the integer
`n.centralBinom / 2 = binom(2n-1, n-1)` for `n ≥ 1`, `exAO_half_centralBinom`). -/
theorem exAS_row_C_full (n r : ℕ) :
    (exAE_C n).coeff r = (if r = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
  rw [exAE_C, coeff_add, coeff_C, finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_C_mul]

/-- **Row formula, second step, cut at the support bound:** for all `n, r`,
`[y^r] C_n = [r = 0] ½ binom(2n, n) + Σ_{1 ≤ m, 27 m² ≤ r³} binom(2n, n+m) [y^r] q_m`. The range
of `m` depends on `r` only: `[y^r] q_m = 0` for `27 m² > r³` by the support law, and
`binom(2n, n+m) = 0` for `m > n`. -/
theorem exAS_row_C (n r : ℕ) :
    (exAE_C n).coeff r = (if r = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (r ^ 3 / 27)),
        (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
  rw [exAO_C_coeff]
  congr 1
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl ?_) fun m _ hm ↦ ?_
  · exact (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _))
  · rw [Finset.mem_Icc, not_and] at hm
    by_cases h1 : 1 ≤ m
    · have h2 : ¬ 27 * m ^ 2 ≤ r ^ 3 := fun h ↦ hm h1 ((exAS_mem_cut m r).2 h)
      rw [exAS_q_support m r (by omega), mul_zero]
    · have h0 : m = 0 := by omega
      subst h0
      rw [exAO_q_zero, coeff_zero, mul_zero]

/-- **The row formula: a closed form in `n` for fixed `k`.** For every `n ≥ 1` and every `k`,
`a(n, k) = Σ_{j=0}^{k} binom(n+j-1, j) ( [j = k] ½ binom(2n, n)
  + Σ_{1 ≤ m, 27 m² ≤ (k-j)³} binom(2n, n+m) [y^{k-j}] q_m )`.
The range of `m` is cut at the support bound `m ≤ ⌊√((k-j)³/27)⌋`, so that the number of terms
depends on `k` only. -/
theorem exAS_row_formula (n k : ℕ) (hn : 1 ≤ n) :
    exAR_arr n k = ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℤ) *
      ((if k - j = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt ((k - j) ^ 3 / 27)),
          (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff (k - j)) := by
  rw [exAS_row_B n k hn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exAS_row_C]

/-- **The row formula with constants independent of `n`.** For every `k` there are finitely
many integer constants `c j m` (`j ≤ k`, `1 ≤ m ≤ ⌊√(k³/27)⌋`; they are `[y^{k-j}] q_m`) such
that for EVERY `n ≥ 1`
`a(n, k) = Σ_{j=0}^{k} binom(n+j-1, j) ( [j = k] ½ binom(2n, n)
  + Σ_{m=1}^{⌊√(k³/27)⌋} binom(2n, n+m) c j m )`:
a finite sum of products of binomial coefficients in `n` with a number of terms that depends on
`k` only. -/
theorem exAS_row_closed_form (k : ℕ) :
    ∃ c : ℕ → ℕ → ℤ, ∀ n : ℕ, 1 ≤ n → exAR_arr n k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℤ) *
        ((if j = k then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
          ∑ m ∈ Finset.Icc 1 (Nat.sqrt (k ^ 3 / 27)),
            (Nat.choose (2 * n) (n + m) : ℤ) * c j m) := by
  refine ⟨fun j m ↦ (exAE_q m).coeff (k - j), fun n hn ↦ ?_⟩
  rw [exAS_row_formula n k hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have e : (k - j = 0) ↔ (j = k) := by omega
  simp only [e]
  congr 2
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl ?_) fun m hm hm2 ↦ ?_
  · exact Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.sub_le k j) 3))
  · rw [Finset.mem_Icc] at hm hm2
    have h2 : ¬ 27 * m ^ 2 ≤ (k - j) ^ 3 := fun h ↦ hm2 ⟨hm.1, (exAS_mem_cut m (k - j)).2 h⟩
    rw [exAS_q_support m (k - j) (by omega), mul_zero]

/-! ### The two generating functions, coefficientwise -/

/-- **From `B_n` to `C_n`** (binomial theorem for `(1 - y)^n`): for ALL `n` and `k`,
`[y^k] C_n = Σ_{j=0}^{k} (-1)^j binom(n, j) a(n, k - j)`. For `n ≥ 1` this is
`C_n = (1 - y)^n B_n`; for `n = 0` both sides vanish. -/
theorem exAS_C_coeff_arr (n k : ℕ) :
    (exAE_C n).coeff k =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (n.choose j : ℤ) * exAR_arr n (k - j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [exAO_C_zero, coeff_zero]
    simp only [exAS_arr_zero, mul_zero, Finset.sum_const_zero]
  · rw [(exAE_height_divisibility n hn).1, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [exAS_one_sub_pow_coeff, exAR_arr]

/-- **The connection of the two generating functions, coefficientwise:** for ALL `n, k`,
`[σ^n y^k] Ã = Σ_{j=0}^{k} (-1)^j binom(n, j) [s^n y^{k-j}] A` (formally
`Ã(σ, y) = A((1 - y) σ, y)`). -/
theorem exAS_Cgf_coeff_gf (n k : ℕ) :
    MvPowerSeries.coeff (lowT_mono n k) exAR_Cgf =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (n.choose j : ℂ) *
        MvPowerSeries.coeff (lowT_mono n (k - j)) exAR_gf := by
  rw [exAS_Cgf_coeff, exAS_C_coeff_arr]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exAS_gf_coeff]

/-- **The converse (row formula for the generating functions):** for `n ≥ 1` and all `k`,
`[s^n y^k] A = Σ_{j=0}^{k} binom(n+j-1, j) [σ^n y^{k-j}] Ã`. -/
theorem exAS_gf_coeff_Cgf (n k : ℕ) (hn : 1 ≤ n) :
    MvPowerSeries.coeff (lowT_mono n k) exAR_gf =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℂ) *
        MvPowerSeries.coeff (lowT_mono n (k - j)) exAR_Cgf := by
  rw [exAS_gf_coeff, exAS_row_B n k hn]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exAS_Cgf_coeff]

end Ising3D
