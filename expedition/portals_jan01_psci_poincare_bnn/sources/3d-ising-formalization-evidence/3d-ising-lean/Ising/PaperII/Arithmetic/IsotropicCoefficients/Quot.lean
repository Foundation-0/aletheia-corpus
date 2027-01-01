import Ising.PaperII.Arithmetic.IsotropicCoefficients.Isotropic

set_option autoImplicit false

/-!
# Paper II, stage P2O: the height of the isotropic coefficients `a^{(4)}_{n,k}`

Source: Appendix H of the paper, l.218-239 (`appendices/H-four-dimensional-model.tex`).

* `p2O_a_bound`: `|a^{(4)}_{n,k}| < 54^n Σ_{j ≤ k} binom(n+j-1, j) = 54^n binom(n+k, k)` (H.23).
* `p2O_small_k`: for `k ≤ 5n/4`, `|a^{(4)}_{n,k}| < (54·47/10)^n < 256^n` (H.24).
* `p2O_circle_four`: on `|y| = 3/2` the sum over a leaf is at most `43/3`, `|G_m^{(4)}| ≤ A^m` with
  `A = 12771/64`, `|B_n^{(4)}(y)| < [2(A + 2 + A⁻¹)]^n < 405^n`; `p2O_large_k`: for `k > 5n/4`,
  `|a^{(4)}_{n,k}| < 405^n (2/3)^k < 256^n` (H.25).
* `p2O_a_height`: `|a^{(4)}_{n,k}| < 256^n = 2^{8n}` for all `k`.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Expanding `(1 - y)^{-n}` (H.23) -/

/-- The coefficients of the quotient: `a^{(4)}_{n,k} = Σ_{j=0}^k binom(n+j-1, j) [y^{k-j}]
C_n^{(4)}(y, y, y, y)`, from the expansion of `(1 - y)^{-n}`. -/
theorem p2O_a_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    p2O_a n k = ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℤ) *
      (p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n)).coeff (k - j) := by
  set f : ℤ[X] := p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n) with hf
  have h1 : ((p2O_B n : ℤ[X]) : ℤ⟦X⟧) =
      (PowerSeries.invOneSubPow ℤ n).val * ((f : ℤ[X]) : ℤ⟦X⟧) := by
    rw [hf, (p2O_B_spec n hn).1, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, ← mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul]
  rw [p2O_a, ← Polynomial.coeff_coe, h1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [p2D_coeff_invOneSubPow, Polynomial.coeff_coe]

/-- "The one-variable Cauchy estimate bounds each coefficient of `C_n^{(4)}(y, y, y, y)` by `54^n`"
(Appendix H l.220-221). -/
theorem p2O_diag_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n)).coeff k : ℤ) : ℝ)| < 54 ^ n := by
  have h := exAF_cauchy_int (p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n)) 1
    ((51 + 2 + 51⁻¹) ^ n) one_pos (fun z hz ↦ by
      rw [p2O_aeval_diag]
      exact (p2O_C_norm_lt n hn _ fun _ ↦ hz).le) k
  rw [one_pow, div_one] at h
  exact h.trans_lt (p2O_raw_height n hn).2.2.2

/-- **(Appendix H l.220-225)** "Expanding `(1 - y)^{-n}` now gives
`|a^{(4)}_{n,k}| < 54^n Σ_{j=0}^k binom(n+j-1, j) = 54^n binom(n+k, k)`", `n ≥ 1`. -/
theorem p2O_a_bound (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(p2O_a n k : ℝ)| <
        54 ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) ∧
      (54 : ℝ) ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) =
        54 ^ n * (Nat.choose (n + k) k : ℝ) := by
  constructor
  · rw [p2O_a_eq n hn k, Int.cast_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, by simp, ?_⟩
    · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, mul_comm]
      exact mul_le_mul_of_nonneg_right (p2O_diag_coeff_lt n hn _).le (Nat.cast_nonneg _)
    · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, mul_comm]
      refine mul_lt_mul_of_pos_right (p2O_diag_coeff_lt n hn _) ?_
      simp
  · congr 1
    norm_cast
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show n + (k + 1) - 1 = n + k by omega,
        show n + (k + 1) = n + k + 1 by omega, Nat.choose_succ_succ]

/-! ### The range `k ≤ 5n/4` (H.24) -/

/-- **(Appendix H l.226-230)** For `k ≤ 5n/4` "the `k`th term of `(1 + 5/4)^{n+k}` gives the bound
`binom(n+k, k) ≤ (9/4)^n (9/5)^k ≤ [(9/4)(9/5)^{5/4}]^n < (47/10)^n`. Hence
`|a^{(4)}_{n,k}| < (54·47/10)^n < 256^n`", `n ≥ 1`. The first inequality holds for every `k`. -/
theorem p2O_small_k (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 4 * k ≤ 5 * n) :
    (Nat.choose (n + k) k : ℝ) ≤ (9 / 4) ^ n * (9 / 5) ^ k ∧
      ((9 / 4) ^ n * (9 / 5) ^ k : ℝ) ≤ (9 / 4 * (9 / 5 : ℝ) ^ (5 / 4 : ℝ)) ^ n ∧
      (9 / 4 * (9 / 5 : ℝ) ^ (5 / 4 : ℝ)) ^ n < (47 / 10) ^ n ∧
      |(p2O_a n k : ℝ)| < (54 * (47 / 10)) ^ n ∧ (54 * (47 / 10) : ℝ) ^ n < 256 ^ n := by
  have h1 : (Nat.choose (n + k) k : ℝ) ≤ (9 / 4) ^ n * (9 / 5) ^ k := by
    have h := Finset.single_le_sum (f := fun j ↦ (5 / 4 : ℝ) ^ j * 1 ^ (n + k - j) *
      (Nat.choose (n + k) j : ℝ)) (fun j _ ↦ by positivity)
      (Finset.mem_range.2 (show k < n + k + 1 by omega))
    rw [← add_pow] at h
    rw [one_pow, mul_one] at h
    have h2 : ((9 / 4) ^ n * (9 / 5) ^ k : ℝ) = (5 / 4 + 1) ^ (n + k) * (4 / 5) ^ k := by
      rw [pow_add, mul_assoc, ← mul_pow]
      norm_num
    have h3 : (Nat.choose (n + k) k : ℝ) =
        (5 / 4) ^ k * (Nat.choose (n + k) k : ℝ) * (4 / 5) ^ k := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hr : (0 : ℝ) < (9 / 5 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : ((9 / 4) ^ n * (9 / 5) ^ k : ℝ) ≤ (9 / 4 * (9 / 5 : ℝ) ^ (5 / 4 : ℝ)) ^ n := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h3 : (4 * k : ℝ) ≤ 5 * n := by exact_mod_cast hk
    linarith
  have hlt : (9 / 5 : ℝ) ^ (5 / 4 : ℝ) < 94 / 45 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
    norm_num
  have h3 : (9 / 4 * (9 / 5 : ℝ) ^ (5 / 4 : ℝ)) ^ n < (47 / 10) ^ n := by
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    linarith
  refine ⟨h1, h2, h3, ?_, pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)⟩
  obtain ⟨h4, h5⟩ := p2O_a_bound n hn k
  rw [h5] at h4
  rw [mul_pow]
  refine h4.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact h1.trans (h2.trans h3.le)

/-! ### The range `k > 5n/4` (H.25) -/

/-- **(Appendix H l.232-238)** "Take `|y| = 3/2`. The sum over a leaf is now at most `1 + 8(1 + 2/3)
= 43/3`" (and `|1 + f| ≤ 1` since `|y⁻¹| = 2/3`). "Using `e < 11/4` in the tree-graph inequality
gives `|G_m^{(4)}| ≤ A^m` with `A = (3/2)^4 (11/4)(43/3) = 12771/64`. Since `|1 - y| ≥ 1/2`, we
obtain `|B_n^{(4)}(y)| < [2(A + 2 + A⁻¹)]^n < 405^n`", `m, n ≥ 1`. -/
theorem p2O_circle_four (y : ℂ) (hy : ‖y‖ = 3 / 2) :
    (1 + 2 * ∑ _i : Fin 4, ‖y⁻¹ - 1‖ ≤ 43 / 3) ∧
      ((3 / 2) ^ 4 * (11 / 4) * (43 / 3) : ℝ) = 12771 / 64 ∧
      (∀ m : ℕ, 1 ≤ m → ‖p2N_ev (fun _ : Fin 4 ↦ y) (p2N_G 4 m)‖ ≤ (12771 / 64) ^ m) ∧
      1 / 2 ≤ ‖1 - y‖ ∧
      ∀ n : ℕ, 1 ≤ n → ‖aeval y (p2O_B n)‖ < (2 * (12771 / 64 + 2 + (12771 / 64)⁻¹)) ^ n ∧
        (2 * (12771 / 64 + 2 + (12771 / 64)⁻¹) : ℝ) ^ n < 405 ^ n := by
  have hleaf : 1 + 2 * ∑ _i : Fin 4, ‖y⁻¹ - 1‖ ≤ 43 / 3 := by
    have h1 : ‖y⁻¹ - 1‖ ≤ 5 / 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_inv, hy, norm_one]
      norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hA : ((3 / 2) ^ 4 * (11 / 4) * (43 / 3) : ℝ) = 12771 / 64 := by norm_num
  have hG : ∀ m : ℕ, 1 ≤ m →
      ‖p2N_ev (fun _ : Fin 4 ↦ y) (p2N_G 4 m)‖ ≤ (12771 / 64) ^ m := by
    intro m hm
    refine (p2O_treebound (fun _ : Fin 4 ↦ y) (fun _ ↦ by rw [hy]; norm_num) m hm).trans ?_
    have h1 := (p2K_tree_constants m hm).2.2.2
    have h0 : (0 : ℝ) ≤ 1 + 2 * ∑ _i : Fin 4, ‖y⁻¹ - 1‖ := by positivity
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hy]
    calc ((3 / 2 : ℝ) ^ 4) ^ m * ((m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ)) *
          (1 + 2 * ∑ _i : Fin 4, ‖y⁻¹ - 1‖) ^ (m - 1)
        ≤ ((3 / 2 : ℝ) ^ 4) ^ m * (11 / 4) ^ (m - 1) * (43 / 3) ^ (m - 1) := by gcongr
      _ ≤ ((3 / 2 : ℝ) ^ 4) ^ m * (11 / 4) ^ m * (43 / 3) ^ m := by
          have h2 : (11 / 4 : ℝ) ^ (m - 1) ≤ (11 / 4) ^ m :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (43 / 3 : ℝ) ^ (m - 1) ≤ (43 / 3) ^ m :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
      _ = (12771 / 64) ^ m := by rw [← mul_pow, ← mul_pow, hA]
  have hy1 := p2K_one_sub_norm_ge y hy
  refine ⟨hleaf, hA, hG, hy1, fun n hn ↦ ⟨?_, pow_lt_pow_left₀ (by norm_num) (by norm_num)
    (by omega)⟩⟩
  have h1 : (1 - y) ^ n * aeval y (p2O_B n) = p2N_ev (fun _ : Fin 4 ↦ y) (p2N_C 4 n) := by
    have h := congrArg (aeval y) (p2O_B_spec n hn).1
    rw [map_mul, map_pow, map_sub, map_one, aeval_X, p2O_aeval_diag] at h
    exact h.symm
  have h2 : ‖p2N_ev (fun _ : Fin 4 ↦ y) (p2N_C 4 n)‖ < (12771 / 64 + 2 + (12771 / 64)⁻¹) ^ n := by
    rw [p2O_C_moment _ n hn]
    have h3 := p2O_bilateral_lt n (12771 / 64) (by norm_num)
    refine lt_of_le_of_lt ?_ (h3.1.trans_eq h3.2)
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat, Nat.centralBinom]
    · refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [norm_mul, Complex.norm_natCast]
      have h4 := hG m (Finset.mem_Icc.1 hm).1
      gcongr
  rw [← h1, norm_mul, norm_pow] at h2
  have h5 : (1 / 2 : ℝ) ^ n * ‖aeval y (p2O_B n)‖ ≤ ‖1 - y‖ ^ n * ‖aeval y (p2O_B n)‖ := by
    gcongr
  have h6 := h5.trans_lt h2
  rw [mul_pow]
  have h7 : ‖aeval y (p2O_B n)‖ = 2 ^ n * ((1 / 2) ^ n * ‖aeval y (p2O_B n)‖) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [h7]
  exact mul_lt_mul_of_pos_left h6 (by positivity)

/-- **(Appendix H l.232-239)** For `k > 5n/4`, `n ≥ 1`: `|a^{(4)}_{n,k}| < 405^n (2/3)^k <
[405 (2/3)^{5/4}]^n < 256^n`. The first inequality holds for every `k`. -/
theorem p2O_large_k (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 5 * n < 4 * k) :
    |(p2O_a n k : ℝ)| < 405 ^ n * (2 / 3) ^ k ∧
      (405 ^ n * (2 / 3) ^ k : ℝ) < (405 * (2 / 3 : ℝ) ^ (5 / 4 : ℝ)) ^ n ∧
      (405 * (2 / 3 : ℝ) ^ (5 / 4 : ℝ)) ^ n < 256 ^ n := by
  have h1 : |(p2O_a n k : ℝ)| < 405 ^ n * (2 / 3) ^ k := by
    have h2 := exAF_cauchy_int (p2O_B n) (3 / 2) ((2 * (12771 / 64 + 2 + (12771 / 64)⁻¹)) ^ n)
      (by norm_num) (fun y hy ↦ ((p2O_circle_four y hy).2.2.2.2 n hn).1.le) k
    refine h2.trans_lt ?_
    rw [div_eq_mul_inv, ← inv_pow, show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
      (by positivity)
  have hr : (0 : ℝ) < (2 / 3 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨h1, ?_, ?_⟩
  · rw [mul_pow]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
    have h3 : (5 * n : ℝ) < 4 * k := by exact_mod_cast hk
    linarith
  · refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    have hlt : (2 / 3 : ℝ) ^ (5 / 4 : ℝ) < 256 / 405 := by
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h3 : (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
      norm_num
    linarith

/-- The two ranges together: `|a^{(4)}_{n,k}| < 256^n = 2^{8n}` for `n ≥ 1` and every `k`. -/
theorem p2O_a_height (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(p2O_a n k : ℝ)| < 256 ^ n ∧ |p2O_a n k| < 2 ^ (8 * n) := by
  have h : |(p2O_a n k : ℝ)| < 256 ^ n := by
    rcases le_or_gt (4 * k) (5 * n) with hk | hk
    · obtain ⟨-, -, -, h1, h2⟩ := p2O_small_k n hn k hk
      exact h1.trans h2
    · obtain ⟨h1, h2, h3⟩ := p2O_large_k n hn k hk
      exact h1.trans (h2.trans h3)
  refine ⟨h, ?_⟩
  have h1 : (2 : ℤ) ^ (8 * n) = 256 ^ n := by
    rw [pow_mul]
    norm_num
  rw [h1]
  exact_mod_cast h

end Ising3D
