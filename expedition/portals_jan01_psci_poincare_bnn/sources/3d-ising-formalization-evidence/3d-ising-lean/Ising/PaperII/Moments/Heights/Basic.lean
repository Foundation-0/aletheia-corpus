import Ising.PaperII.Moments.Heights.Definitions

/-!
# Stage ExAE: first properties of the moment polynomials `q_m` and `C_n`

Section 3.3 of `cubic_ising_onsager.tex` (tex 534-561; inventory entries J33 and J35, the parts
that do not involve tori).

* `exAE_y_pos`, `exAE_y_le_one`, `exAE_d_nonneg`, `exAE_d_lt`: `0 < y`, and `y ≤ 1`,
  `0 ≤ d < 1/4` for `K ≥ 0` (ons:temperature);
* `exAE_q_natDegree_le`: `deg q_m ≤ 3m` (tex 538, 549);
* `exAE_q_eval`, `exAE_q_eval_y`: `q_m(e^{-4K}) = -m b_m(K)` for every real `K`, where
  `b_m = mayerCoeff m` is the Mayer coefficient of the high-field expansion;
* `exAE_q_comp_sq_eval`: the same in the variable `w = e^{-2K}`;
* `exAE_centralBinom_even`: the central binomial coefficient is even for `n ≥ 1` (tex 561);
* `exAE_two_mul_C`: `2 C_n = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) q_m` for `n ≥ 1`, the
  relation between (ons:moment-power) and (ons:moment-poly);
* `exAE_C_natDegree_le`: `deg C_n ≤ 3n` (tex 561).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-- `y = e^{-4K} > 0`. -/
theorem exAE_y_pos (K : ℝ) : 0 < exAE_y K := Real.exp_pos _

/-- `y = e^{-4K} ≤ 1` for `K ≥ 0`. -/
theorem exAE_y_le_one (K : ℝ) (hK : 0 ≤ K) : exAE_y K ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith)

/-- `d(K) = (1 - y)/4 ≥ 0` for `K ≥ 0`. -/
theorem exAE_d_nonneg (K : ℝ) (hK : 0 ≤ K) : 0 ≤ exAE_d K := by
  have := exAE_y_le_one K hK
  rw [exAE_d]
  linarith

/-- `d(K) = (1 - y)/4 < 1/4`. -/
theorem exAE_d_lt (K : ℝ) : exAE_d K < 1 / 4 := by
  have := exAE_y_pos K
  rw [exAE_d]
  linarith

/-- `deg q_m ≤ 3m` (ons:power-sums, ons:local-moment): a set of `m` sites has at most `6m`
boundary bonds. -/
theorem exAE_q_natDegree_le (m : ℕ) : (exAE_q m).natDegree ≤ 3 * m := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
    (RingHom.injective_int _), exAE_q_map]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [isoFld_fieldCoeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_monomial_le _).trans (by
    have := Finset.mem_range.1 hk
    omega)

/-- `q_m(e^{-4K}) = -m b_m(K)` for every real `K`, with `b_m = mayerCoeff m` the Mayer
coefficient of the high-field expansion of the pressure. -/
theorem exAE_q_eval (m : ℕ) (K : ℝ) :
    aeval (Real.exp (-4 * K)) (exAE_q m) = -(m : ℝ) * mayerCoeff m K := by
  rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, exAE_q_map, map_smul,
    ← isoFld_mayerCoeff_eq, Rat.smul_def]
  push_cast
  ring

/-- `q_m(y) = -m b_m(K)` at `y = exAE_y K = e^{-4K}`. -/
theorem exAE_q_eval_y (m : ℕ) (K : ℝ) :
    aeval (exAE_y K) (exAE_q m) = -(m : ℝ) * mayerCoeff m K :=
  exAE_q_eval m K

/-- In the variable `w = e^{-2K}`: `q_m(w²) = -m b_m(K)`. -/
theorem exAE_q_comp_sq_eval (m : ℕ) (K : ℝ) :
    aeval (Real.exp (-2 * K)) ((exAE_q m).comp (X ^ 2)) = -(m : ℝ) * mayerCoeff m K := by
  have h : Real.exp (-2 * K) ^ 2 = Real.exp (-4 * K) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, h, exAE_q_eval m K]

/-- The central binomial coefficient `binom(2n, n)` is even for `n ≥ 1` (tex 561). -/
theorem exAE_centralBinom_even (n : ℕ) (hn : 1 ≤ n) : 2 ∣ Nat.centralBinom n :=
  Nat.two_dvd_centralBinom_of_one_le hn

/-- For `n ≥ 1`, `2 C_n = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) q_m`: the right side of
(ons:moment-power) is twice the integer polynomial of (ons:moment-poly). -/
theorem exAE_two_mul_C (n : ℕ) (hn : 1 ≤ n) :
    2 * exAE_C n = Polynomial.C ((Nat.centralBinom n : ℕ) : ℤ) +
      2 * ∑ m ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) *
        exAE_q m := by
  obtain ⟨c, hc⟩ := exAE_centralBinom_even n hn
  have h2 : Nat.centralBinom n / 2 = c := by omega
  rw [exAE_C, h2, hc, mul_add]
  congr 1
  rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
  push_cast
  rfl

/-- `deg C_n ≤ 3n` (tex 561). -/
theorem exAE_C_natDegree_le (n : ℕ) : (exAE_C n).natDegree ≤ 3 * n := by
  rw [exAE_C]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le _
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((exAE_q_natDegree_le m).trans ?_)
    have := (Finset.mem_Icc.1 hm).2
    omega

end Ising3D
