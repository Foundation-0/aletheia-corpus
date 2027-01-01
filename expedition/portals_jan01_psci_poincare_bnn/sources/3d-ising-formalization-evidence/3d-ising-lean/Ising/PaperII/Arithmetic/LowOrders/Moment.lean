import Ising.PaperII.Arithmetic.LowOrders.Box
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Arithmetic.Reconstruction.Main

set_option autoImplicit false

/-!
# Paper II, stage P2V: the first three moment polynomials and the reconstruction at `N = 3`

Source: `appendices/A-finite-lattice.tex`, l.369-409 (A.41 with (eq:first-moment-polynomials), and
A.42) of the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2V_G_mayer`: `G_1, G_2, G_3` from the library's Mayer coefficients, `G_m = -m b_m`
  (`mayerCoeff_one`, `mayerCoeff_two`, `mayerCoeff_three`); the same polynomials as in the shell
  sums `p2V_shell_two`, `p2V_shell_three`;
* `p2V_C_values`, `p2V_B_values`, `p2V_B_quotient`, `p2V_at_one` (A.41);
* `p2V_array`: the fifteen coefficients `a_{n,k}`, `n ≤ 3`;
* `p2V_recon_g`, `p2V_recon_W`, `p2V_recon_entry`, `p2V_recon_all` (A.42), with
  `M = 2^{27}`, `W_n = p2L_W n 3 = B_n(M)`; the integer `W_3` is stated as the polynomial
  `10 + 30M + … + 64M⁶` in `M`, not in decimal digits.
-/

open Polynomial

namespace Ising3D

/-! ### The polynomials `G_1`, `G_2`, `G_3` from the Mayer coefficients -/

/-- A polynomial `P ∈ ℤ[y]` with `P(e^{-4K}) = -m b_m(K)` for every real `K` is `G_m`. -/
theorem p2V_q_unique (m : ℕ) (P : ℤ[X])
    (h : ∀ K : ℝ, aeval (exAE_y K) P = -(m : ℝ) * mayerCoeff m K) : exAE_q m = P := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  have hS : (Set.range fun K : ℝ ↦ Real.exp (-4 * K)).Infinite := by
    refine Set.infinite_range_of_injective fun a b h ↦ ?_
    have h1 : -4 * a = -4 * b := Real.exp_injective h
    linarith
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono ?_)
  rintro _ ⟨K, rfl⟩
  have h1 := (exAH_q_eval m K).trans (h K).symm
  rw [exAE_y, Polynomial.aeval_def, Polynomial.aeval_def, algebraMap_int_eq,
    ← Polynomial.eval_map, ← Polynomial.eval_map] at h1
  exact h1

/-- `G_m = -m b_m` for `m = 1, 2, 3`, from the library's values of the Mayer coefficients `b_1`,
`b_2`, `b_3`: `G_1 = -y³`, `G_2 = 7y⁶ - 6y⁵`, `G_3 = -45y⁷ + 108y⁸ - 64y⁹`. This derivation does not
use the box polynomials; it agrees with the shell sums of A.34 and A.35. -/
theorem p2V_G_mayer : exAE_q 1 = -X ^ 3 ∧ exAE_q 2 = 7 * X ^ 6 - 6 * X ^ 5 ∧
    exAE_q 3 = -45 * X ^ 7 + 108 * X ^ 8 - 64 * X ^ 9 := by
  have hy : ∀ (K : ℝ) (j : ℕ), exAE_y K ^ j = Real.exp (-(4 * j) * K) := fun K j ↦ by
    rw [exAE_y, ← Real.exp_natCast_mul]
    congr 1
    ring
  refine ⟨p2V_q_unique 1 _ fun K ↦ ?_, p2V_q_unique 2 _ fun K ↦ ?_, p2V_q_unique 3 _ fun K ↦ ?_⟩
  · rw [mayerCoeff_one]
    simp only [map_neg, map_pow, aeval_X, hy]
    norm_num
  · rw [mayerCoeff_two]
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X, hy]
    norm_num
    ring
  · rw [mayerCoeff_three]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, aeval_X, hy]
    norm_num
    ring

/-! ### The moment transform (A.41) -/

/-- **A.41** (l.369-376): the moment transform (eq:moment) gives `C_1 = 1 + G_1 = 1 - y³`,
`C_2 = 3 + 4G_1 + G_2 = 3 - 4y³ - 6y⁵ + 7y⁶` and
`C_3 = 10 + 15G_1 + 6G_2 + G_3 = 10 - 15y³ - 36y⁵ + 42y⁶ - 45y⁷ + 108y⁸ - 64y⁹`. -/
theorem p2V_C_values :
    (exAE_C 1 = 1 + exAE_q 1 ∧ exAE_C 1 = 1 - X ^ 3) ∧
      (exAE_C 2 = 3 + 4 * exAE_q 1 + exAE_q 2 ∧
        exAE_C 2 = 3 - 4 * X ^ 3 - 6 * X ^ 5 + 7 * X ^ 6) ∧
      exAE_C 3 = 10 + 15 * exAE_q 1 + 6 * exAE_q 2 + exAE_q 3 ∧
        exAE_C 3 = 10 - 15 * X ^ 3 - 36 * X ^ 5 + 42 * X ^ 6 - 45 * X ^ 7 + 108 * X ^ 8 -
          64 * X ^ 9 := by
  obtain ⟨g1, g2, g3⟩ := p2V_G_mayer
  have h1 : exAE_C 1 = 1 + exAE_q 1 := p2C_example_one.2.1
  have h2 : exAE_C 2 = 3 + 4 * exAE_q 1 + exAE_q 2 := by
    rw [exAE_C, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      show Nat.centralBinom 2 / 2 = 3 by decide, show Nat.choose (2 * 2) (2 + 1) = 4 by decide,
      show Nat.choose (2 * 2) (2 + (1 + 1)) = 1 by decide]
    simp only [Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one]
    ring
  have h3 : exAE_C 3 = 10 + 15 * exAE_q 1 + 6 * exAE_q 2 + exAE_q 3 := by
    rw [exAE_C, Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton,
      show Nat.centralBinom 3 / 2 = 10 by decide, show Nat.choose (2 * 3) (3 + 1) = 15 by decide,
      show Nat.choose (2 * 3) (3 + (1 + 1)) = 6 by decide,
      show Nat.choose (2 * 3) (3 + (2 + 1)) = 1 by decide]
    simp only [Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one]
    ring
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, h3, ?_⟩
  · rw [h1, g1]
    ring
  · rw [h2, g1, g2]
    ring
  · rw [h3, g1, g2, g3]
    ring

/-- **A.41, (eq:first-moment-polynomials)** (l.377-382): `B_1 = 1 + y + y²`,
`B_2 = 3 + 6y + 9y² + 8y³ + 7y⁴`, `B_3 = 10 + 30y + 60y² + 85y³ + 105y⁴ + 84y⁵ + 64y⁶`. -/
theorem p2V_B_values :
    exAE_B 1 = 1 + X + X ^ 2 ∧ exAE_B 2 = 3 + 6 * X + 9 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4 ∧
      exAE_B 3 = 10 + 30 * X + 60 * X ^ 2 + 85 * X ^ 3 + 105 * X ^ 4 + 84 * X ^ 5 +
        64 * X ^ 6 := by
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := p2V_C_values
  refine ⟨(exAE_B_unique 1 le_rfl _ ?_).symm, (exAE_B_unique 2 (by norm_num) _ ?_).symm,
    (exAE_B_unique 3 (by norm_num) _ ?_).symm⟩
  · rw [c1]
    ring
  · rw [c2]
    ring
  · rw [c3]
    ring

/-- **A.41** (l.377): "Dividing `C_n` by `(1 - y)^n` yields" the polynomials `B_n`: the division is
exact, `C_n = (1 - y)^n B_n`, for `n = 1, 2, 3` with the displayed polynomials. -/
theorem p2V_B_quotient :
    (1 - X ^ 3 : ℤ[X]) = (1 - X) ^ 1 * (1 + X + X ^ 2) ∧
      (3 - 4 * X ^ 3 - 6 * X ^ 5 + 7 * X ^ 6 : ℤ[X]) =
        (1 - X) ^ 2 * (3 + 6 * X + 9 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4) ∧
      (10 - 15 * X ^ 3 - 36 * X ^ 5 + 42 * X ^ 6 - 45 * X ^ 7 + 108 * X ^ 8 - 64 * X ^ 9 : ℤ[X]) =
        (1 - X) ^ 3 * (10 + 30 * X + 60 * X ^ 2 + 85 * X ^ 3 + 105 * X ^ 4 + 84 * X ^ 5 +
          64 * X ^ 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **A.41** (l.383-384): "In particular, `B_1(1) = 3`, `B_2(1) = 33` and `B_3(1) = 438`, although
all three numerators vanish at `y = 1`." -/
theorem p2V_at_one :
    ((exAE_B 1).eval 1 = 3 ∧ (exAE_B 2).eval 1 = 33 ∧ (exAE_B 3).eval 1 = 438) ∧
      (exAE_C 1).eval 1 = 0 ∧ (exAE_C 2).eval 1 = 0 ∧ (exAE_C 3).eval 1 = 0 := by
  obtain ⟨b1, b2, b3⟩ := p2V_B_values
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := p2V_C_values
  rw [b1, b2, b3, c1, c2, c3]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num

/-- The fifteen coefficients `a_{n,k} = [y^k] B_n`, `n = 1, 2, 3`, `0 ≤ k ≤ 2n`. -/
theorem p2V_array :
    (exAR_arr 1 0 = 1 ∧ exAR_arr 1 1 = 1 ∧ exAR_arr 1 2 = 1) ∧
      (exAR_arr 2 0 = 3 ∧ exAR_arr 2 1 = 6 ∧ exAR_arr 2 2 = 9 ∧ exAR_arr 2 3 = 8 ∧
        exAR_arr 2 4 = 7) ∧
      exAR_arr 3 0 = 10 ∧ exAR_arr 3 1 = 30 ∧ exAR_arr 3 2 = 60 ∧ exAR_arr 3 3 = 85 ∧
        exAR_arr 3 4 = 105 ∧ exAR_arr 3 5 = 84 ∧ exAR_arr 3 6 = 64 := by
  obtain ⟨b1, b2, b3⟩ := p2V_B_values
  simp only [exAR_arr, b1, b2, b3]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_one, coeff_X, coeff_ofNat_mul, coeff_X_pow]

/-- Every coefficient `a_{n,k}` with `1 ≤ n ≤ 3` and `k ≤ 2n` is at most `105` in absolute value. -/
theorem p2V_array_le (n k : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (hk : k ≤ 2 * n) :
    |exAR_arr n k| ≤ 105 := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2, b3, b4⟩, c0, c1, c2, c3, c4, c5, c6⟩ := p2V_array
  interval_cases n <;> interval_cases k <;>
    simp only [a0, a1, a2, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, c5, c6] <;> norm_num

/-! ### The integer reconstruction at `N = 3` (A.42) -/

/-- `g_m`: the shell sum (eq:shell) at `N = 3`, with the polynomials of the four boxes evaluated at
`y = M` before the logarithmic recursion is applied. -/
noncomputable def p2V_g (M : ℤ) (m : ℕ) : ℤ :=
  -∑ p ∈ p2J_shellBoxes 3, p2J_omega 3 p.1 p.2.1 p.2.2 *
    p2B_H ((p2J_Qbox p.1 p.2.1 p.2.2).map (evalRingHom M)) m

/-- **A.42** (l.386-389): "take `N = 3` and evaluate the normalized partition functions of the four
boxes at `M = 2^{27}` before applying (eq:logarithmic-recursion). Equation (eq:shell) gives
`g_m = G_m(M)` for all three orders" (here at every integer `M`). -/
theorem p2V_recon_g (M : ℤ) (m : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    p2V_g M m = (exAE_q m).eval M ∧
      (p2J_shellBoxes 3).card = 4 ∧ (2 : ℤ) ^ (9 * 3) = 2 ^ 27 := by
  refine ⟨?_, by decide +kernel, rfl⟩
  rw [p2J_shell 3 m hm hm3, p2V_g, eval_neg, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [p2B_H_map _ _ (p2J_Qbox_coeff_zero _ _ _), eval_mul, eval_intCast]
  rfl

/-- **A.42** (l.389-395), the quotients of (eq:main-W) at `M = 2^{27}`:
`W_1 = (1 + g_1)/(1 - M)`, `W_2 = (3 + 4g_1 + g_2)/(1 - M)²`,
`W_3 = (10 + 15g_1 + 6g_2 + g_3)/(1 - M)³`, and the integer `W_3` is
`10 + 30M + 60M² + 85M³ + 105M⁴ + 84M⁵ + 64M⁶` (the paper displays its decimal expansion).
`W_n = p2L_W n 3 = B_n(M)`. -/
theorem p2V_recon_W (M : ℤ) (hM : M = 2 ^ 27) :
    (p2L_W 1 3 : ℚ) = (1 + p2V_g M 1) / (1 - M) ∧
      (p2L_W 2 3 : ℚ) = (3 + 4 * p2V_g M 1 + p2V_g M 2) / (1 - M) ^ 2 ∧
      (p2L_W 3 3 : ℚ) = (10 + 15 * p2V_g M 1 + 6 * p2V_g M 2 + p2V_g M 3) / (1 - M) ^ 3 ∧
      p2L_W 3 3 = 10 + 30 * M + 60 * M ^ 2 + 85 * M ^ 3 + 105 * M ^ 4 + 84 * M ^ 5 +
        64 * M ^ 6 := by
  have hM1 : (1 : ℚ) - M ≠ 0 := by
    rw [hM]
    norm_num
  have hW : ∀ n, 1 ≤ n → (((exAE_C n).eval M : ℤ) : ℚ) / (1 - M) ^ n = p2L_W n 3 := by
    intro n hn
    have h := congrArg (fun P : ℤ[X] ↦ ((P.eval M : ℤ) : ℚ)) (exAE_height_divisibility n hn).1
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X] at h
    rw [h, p2L_W, show (2 : ℤ) ^ (9 * 3) = M by rw [hM]]
    push_cast
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n hM1)]
  obtain ⟨⟨c1, -⟩, ⟨c2, -⟩, c3, -⟩ := p2V_C_values
  have g1 := (p2V_recon_g M 1 le_rfl (by norm_num)).1
  have g2 := (p2V_recon_g M 2 (by norm_num) (by norm_num)).1
  have g3 := (p2V_recon_g M 3 (by norm_num) le_rfl).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hW 1 le_rfl, c1, g1]
    simp
  · rw [← hW 2 (by norm_num), c2, g1, g2]
    simp
  · rw [← hW 3 (by norm_num), c3, g1, g2, g3]
    simp
  · rw [p2L_W, show (2 : ℤ) ^ (9 * 3) = M by rw [hM], p2V_B_values.2.2]
    simp

/-- **A.42** (l.396-405), the recovery of `a_{3,3}`, `M = 2^{27} = R_3`:
`W_3/M³ = 85 + 105M + 84M² + 64M³ + 60/M + 30/M² + 10/M³`; "the last three terms sum to less than
`100/M < 1/2`, so rounding in (eq:packfull) leaves the first four terms. Reduction modulo `R_3 = M`
gives `85`, already in the interval `[-R_3/2, R_3/2)`. Thus `a_{3,3} = 85`." -/
theorem p2V_recon_entry (M : ℤ) (hM : M = 2 ^ 27) :
    (p2L_W 3 3 : ℚ) / M ^ 3 = 85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3 +
        (60 / M + 30 / M ^ 2 + 10 / M ^ 3) ∧
      (60 / M + 30 / M ^ 2 + 10 / M ^ 3 : ℚ) < 100 / M ∧ (100 / M : ℚ) < 1 / 2 ∧
      p2L_round (p2L_W 3 3) M 3 = 85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3 ∧
      p2L_rem M (85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3) = 85 ∧
      (-(M : ℚ) / 2 ≤ 85 ∧ (85 : ℚ) < M / 2) ∧ exAA_bal M 85 = 85 ∧
      exAA_bal M (p2L_rem M (p2L_round (p2L_W 3 3) M 3)) = 85 ∧ exAR_arr 3 3 = 85 := by
  have hMz : (1000 : ℤ) < M := by
    rw [hM]
    norm_num
  have hMq : (1000 : ℚ) < M := by exact_mod_cast hMz
  have hM0 : (0 : ℚ) < M := by linarith
  have hW := (p2V_recon_W M hM).2.2.2
  have a33 : exAR_arr 3 3 = 85 := p2V_array.2.2.2.2.2.1
  have hdiv : (p2L_W 3 3 : ℚ) / M ^ 3 = 85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3 +
      (60 / M + 30 / M ^ 2 + 10 / M ^ 3) := by
    rw [hW]
    push_cast
    field_simp
    ring
  have hlt : (60 / M + 30 / M ^ 2 + 10 / M ^ 3 : ℚ) < 100 / M := by
    have h1 : (60 / M + 30 / M ^ 2 + 10 / M ^ 3 : ℚ) = (60 * M ^ 2 + 30 * M + 10) / M ^ 3 := by
      field_simp
    have h2 : (100 / M : ℚ) = 100 * M ^ 2 / M ^ 3 := by field_simp
    rw [h1, h2, div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hhalf : (100 / M : ℚ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hM0 (by norm_num)]
    linarith
  have hround : p2L_round (p2L_W 3 3) M 3 = 85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3 := by
    have h1 : (2 * (p2L_W 3 3 : ℚ) + M ^ 3) / (2 * M ^ 3) = (p2L_W 3 3 : ℚ) / M ^ 3 + 1 / 2 := by
      field_simp
    have h2 : (0 : ℚ) < 60 / M + 30 / M ^ 2 + 10 / M ^ 3 := by positivity
    rw [p2L_round, h1, hdiv, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hrem : p2L_rem M (85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3) = 85 := by
    rw [p2L_rem_eq_emod _ _ (by linarith), show 85 + 105 * M + 84 * M ^ 2 + 64 * M ^ 3 =
      85 + M * (105 + 84 * M + 64 * M ^ 2) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by norm_num) (by linarith)
  have hbal : exAA_bal M 85 = 85 :=
    exAA_bal_unique M 85 85 (by linarith) (Int.ModEq.refl _) (by linarith) (by linarith)
  exact ⟨hdiv, hlt, hhalf, hround, hrem, ⟨by linarith, by linarith⟩, hbal,
    by rw [hround, hrem, hbal], a33⟩

/-- **A.42** (l.405-409): "For `n = 1, 2, 3` the discarded fraction is at most `105/(M - 1)` by
(eq:first-moment-polynomials). Since `R_n ∣ M` and `105 < R_1/2`, the same rounding and reduction
recover all fifteen coefficients." (`M = 2^{27}`, `R_n = 2^{9n}`; `p2L_lower` is the discarded part
of `W_n/M^k`.) The proof uses only `|a_{n,k}| ≤ 105`, not the general height bound. -/
theorem p2V_recon_all (M : ℤ) (hM : M = 2 ^ 27) :
    (∑ n ∈ Finset.Icc 1 3, (2 * n + 1) = 15 ∧ (105 : ℚ) < 2 ^ (9 * 1) / 2) ∧
      ∀ n k : ℕ, 1 ≤ n → n ≤ 3 → k ≤ 2 * n →
        (2 : ℤ) ^ (9 * n) ∣ M ∧ |exAR_arr n k| ≤ 105 ∧
        (p2L_W n 3 : ℚ) / M ^ k = p2L_upper (exAR_arr n) M (2 * n) k + p2L_lower (exAR_arr n) M k ∧
        |p2L_lower (exAR_arr n) M k| ≤ 105 / (M - 1) ∧
        p2L_round (p2L_W n 3) M k = p2L_upper (exAR_arr n) M (2 * n) k ∧
        exAA_bal (2 ^ (9 * n)) (p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_W n 3) M k)) =
          exAR_arr n k := by
  have hMz : (1000 : ℤ) < M := by
    rw [hM]
    norm_num
  refine ⟨⟨by decide, by norm_num⟩, fun n k hn hn3 hk ↦ ?_⟩
  have hM' : (2 : ℤ) ^ (9 * 3) = M := by rw [hM]
  have hdvd : (2 : ℤ) ^ (9 * n) ∣ M := by
    rw [← hM']
    exact pow_dvd_pow 2 (by omega)
  have ha : ∀ j ≤ 2 * n, |exAR_arr n j| < 106 := fun j hj ↦
    lt_of_le_of_lt (p2V_array_le n j hn hn3 hj) (by norm_num)
  have hWsum : p2L_W n 3 = ∑ j ∈ Finset.range (2 * n + 1), exAR_arr n j * M ^ j := by
    rw [p2L_W_eq_sum n 3 hn, hM']
  have hR : 2 * (106 : ℤ) ≤ 2 ^ (9 * n) :=
    le_trans (by norm_num : 2 * (106 : ℤ) ≤ 2 ^ (9 * 1))
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlow := p2L_pack_lower_bound (exAR_arr n) 106 M (by norm_num) k
    (fun j hj ↦ ha j (by omega)) (by linarith)
  have hround := p2L_pack_round (exAR_arr n) 106 M (by norm_num) (2 * n) k hk
    (fun j hj ↦ ha j (by omega)) (by linarith)
  have hgen := p2L_pack_general (exAR_arr n) 106 M (2 ^ (9 * n)) (2 * n) k hk ha (by linarith)
    (by positivity) hdvd hR
  rw [← hWsum] at hround hgen
  refine ⟨hdvd, p2V_array_le n k hn hn3 hk, ?_, ?_, hround.1.trans hround.2, hgen.2⟩
  · rw [hWsum]
    exact p2L_pack_split (exAR_arr n) M (by linarith) (2 * n) k hk
  · refine hlow.1.trans (hlow.2.1.trans (le_of_eq ?_))
    norm_num

end Ising3D
