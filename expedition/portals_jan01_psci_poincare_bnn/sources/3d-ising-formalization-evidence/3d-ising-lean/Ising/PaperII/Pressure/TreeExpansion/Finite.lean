import Ising.PaperII.Pressure.TreeExpansion.Germ
import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.MagneticField.Transforms.Unit

/-!
# Paper II, stage P2K: the bound `|B_{V,n}(y)| ≤ 227^n` on every periodic cube

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C.1
(`appendices/C-series-expansions.tex`, l.22-27, audit C.05): "replace `G_m` by `-H_m[Q_V]/V` in the
proofs of (eq:ratioheight), (eq:divisibility) and (eq:height). The same arguments give
`|B_{V,n}(y)| ≤ 227^n` for `|y| ≤ 3/2` on every periodic cube."

`B_{V,n} = p2C_BV L n ∈ ℚ(y)` is the paper's `(2V)⁻¹ Tr(α^n)` of (eq:fold), `V = L³`.

* `p2K_H_natDegree`, `p2K_qL_natDegree`: `deg_y H_m[Q_V] ≤ 3m`;
* `p2K_BVnum_dvd`: the finite-volume divisibility `(1 - y)^n ∣ (1 - y)^n B_{V,n}` in `ℚ[y]` for
  `L ≥ 3` and every `n` (also outside the stable range), from the finite unit `Ĝ_L` of the library;
* `p2K_BVpoly`, `p2K_BVpoly_spec`: `B_{V,n}` is a polynomial in `ℚ[y]` of degree at most `2n`;
* `p2K_BV_bound`: the bounds of C.05, for the circle, the closed disk and the coefficients;
* `p2K_BVpoly_stable`: `B_{V,n} = B_n` for `2n ≤ L`.

The hypothesis `L ≥ 3` is the paper's: for `L = 1, 2` the periodic cube is not a simple graph, and
the bound on the occupation ratios is proved for simple graphs of maximum degree six.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Degrees -/

/-- The coefficient of `t^j` of `Q_V` has degree at most `3j` in `y` (eq:Qdef). -/
theorem p2K_Q_coeff_natDegree (L : ℕ) [NeZero L] (j : ℕ) :
    ((exAH_Q L).coeff j).natDegree ≤ 3 * j := by
  rw [exAH_Q, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
  rcases eq_or_ne S.card j with rfl | h
  · rw [coeff_monomial_same, natDegree_X_pow]
    omega
  · rw [coeff_monomial_of_ne _ h.symm, natDegree_zero]
    omega

/-- `deg_y H_m[Q_V] ≤ 3m`, by the recursion for `H_m`. -/
theorem p2K_H_natDegree (L : ℕ) [NeZero L] (m : ℕ) :
    (p2B_H (exAH_Q L) m).natDegree ≤ 3 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [p2B_H_rec _ (exAH_Q_coeff_zero L)]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← C_eq_natCast]
      exact (natDegree_C_mul_le _ _).trans (p2K_Q_coeff_natDegree L m)
    · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      refine natDegree_mul_le.trans ?_
      have h1 := p2K_Q_coeff_natDegree L j
      have h2 := ih (m - j) (by omega)
      omega

/-- `deg_y (V⁻¹ H_m[Q_V]) ≤ 3m`. -/
theorem p2K_qL_natDegree (L : ℕ) [NeZero L] (m : ℕ) : (exAH_qL L m).natDegree ≤ 3 * m := by
  rw [p2B_qL_eq, natDegree_neg]
  exact (natDegree_smul_le _ _).trans (natDegree_map_le.trans (p2K_H_natDegree L m))

/-! ### Divisibility at finite volume -/

/-- For `n ≥ 1` the numerator `½ binom(2n, n) + Σ_m binom(2n, n+m) q_{L,m}` is the coefficient of
`ξ^n` of the transformed density `D_L` of the library. -/
theorem p2K_BVnum_eq_DL (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) :
    p2E_BVnum L n = PowerSeries.coeff n (exAI_DL L) := by
  rw [exAI_DL_coeff L n hn, p2E_BVnum]
  congr 1
  obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
  rw [hk, Nat.mul_div_cancel_left k (by norm_num), ← C_eq_natCast]
  congr 1
  push_cast
  ring

/-- **The finite-volume form of (eq:divisibility)** (App. C l.24-26): for `L ≥ 3` and every
`n ≥ 1`, `(1 - y)^n` divides `½ binom(2n, n) - V⁻¹ Σ_{m=1}^n binom(2n, n+m) H_m[Q_V](y)` in `ℚ[y]`,
without any restriction `L > 2n`. -/
theorem p2K_BVnum_dvd (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    (1 - X : ℚ[X]) ^ n ∣ p2E_BVnum L n := by
  obtain ⟨E, hE1, -⟩ := exAI_un_logDeriv L hL
  have h1 : exAE_cl_IsLogDeriv (exAI_Gser L) (PowerSeries.rescale (1 - X : ℚ[X]) E) := by
    rw [exAI_un_Gser_rescale L hL]
    exact exAI_ug_rescale _ _ _ hE1
  have h2 : exAE_cl_IsLogDeriv (exAI_Gser L)
      (-(((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * exAI_DL L)) := by
    unfold exAE_cl_IsLogDeriv
    linear_combination exAI_DL_mul L
  have h3 := exAI_ug_logDeriv_unique _ _ _ (exAI_Gser_constantCoeff L) h1 h2
  have hN : ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) = PowerSeries.C ((L ^ 3 : ℕ) : ℚ[X]) :=
    (map_natCast _ _).symm
  have h4 := congrArg (PowerSeries.coeff n) h3
  rw [PowerSeries.coeff_rescale, map_neg, hN, PowerSeries.coeff_C_mul,
    ← p2K_BVnum_eq_DL L n hn] at h4
  have hL0 : ((L ^ 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero 3 (NeZero.ne L))
  refine ⟨-(C ((L ^ 3 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff n E), ?_⟩
  have h5 : C ((L ^ 3 : ℕ) : ℚ)⁻¹ * ((L ^ 3 : ℕ) : ℚ[X]) = 1 := by
    rw [← C_eq_natCast, ← C_mul, inv_mul_cancel₀ hL0, C_1]
  linear_combination (C ((L ^ 3 : ℕ) : ℚ)⁻¹) * h4 - p2E_BVnum L n * h5

/-! ### The polynomials `B_{V,n}` -/

/-- The finite-volume polynomial `B_{V,n}(y) ∈ ℚ[y]`, `V = L³`: the quotient of
`½ binom(2n, n) - V⁻¹ Σ_m binom(2n, n+m) H_m[Q_V](y)` by `(1 - y)^n`, written with the monic divisor
`(y - 1)^n`. For `L ≥ 3` the division is exact and this is the element `(2V)⁻¹ Tr(α^n)` of `ℚ(y)`
(`p2K_BVpoly_spec`). -/
def p2K_BVpoly (L : ℕ) [NeZero L] (n : ℕ) : ℚ[X] := (-1) ^ n * (p2E_BVnum L n /ₘ (X - 1) ^ n)

/-- **`B_{V,n}` is a polynomial** (App. C l.24-27). For `L ≥ 3` and `n ≥ 1`:
`½ binom(2n, n) - V⁻¹ Σ_m binom(2n, n+m) H_m[Q_V] = (1 - y)^n B_{V,n}` with `B_{V,n} ∈ ℚ[y]` of
degree at most `2n`, and `B_{V,n} = (2V)⁻¹ Tr(α^n)` (eq:fold) in `ℚ(y)`. -/
theorem p2K_BVpoly_spec (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    p2E_BVnum L n = (1 - X) ^ n * p2K_BVpoly L n ∧ (p2K_BVpoly L n).natDegree ≤ 2 * n ∧
      p2C_BV L n = algebraMap ℚ[X] (RatFunc ℚ) (p2K_BVpoly L n) := by
  have hmonic : ((X - 1 : ℚ[X]) ^ n).Monic := by
    have h := (monic_X_sub_C (1 : ℚ)).pow n
    rwa [C_1] at h
  have hpow : (1 - X : ℚ[X]) ^ n * (-1) ^ n = (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have h11 : ((-1 : ℚ[X]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hdvd : (X - 1 : ℚ[X]) ^ n ∣ p2E_BVnum L n := by
    rw [← hpow]
    obtain ⟨c, hc⟩ := p2K_BVnum_dvd L hL n hn
    refine ⟨(-1) ^ n * c, ?_⟩
    rw [hc]
    linear_combination (-(1 - X) ^ n * c) * h11
  have hmod := (modByMonic_eq_zero_iff_dvd hmonic).2 hdvd
  have hdiv := modByMonic_add_div (p2E_BVnum L n) ((X - 1 : ℚ[X]) ^ n)
  rw [hmod, zero_add] at hdiv
  have h1 : p2E_BVnum L n = (1 - X) ^ n * p2K_BVpoly L n := by
    rw [p2K_BVpoly, ← mul_assoc, hpow, hdiv]
  have hnum : (p2E_BVnum L n).natDegree ≤ 3 * n := by
    rw [p2E_BVnum]
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have h2 := (Finset.mem_Icc.mp hm).2
    exact (natDegree_C_mul_le _ _).trans ((p2K_qL_natDegree L m).trans (by omega))
  have hX : (1 - X : ℚ[X]) ^ n ≠ 0 := by
    refine pow_ne_zero n fun h ↦ ?_
    have h0 := congrArg (eval 0) h
    simp at h0
  refine ⟨h1, ?_, ?_⟩
  · rw [p2K_BVpoly]
    have h3 : ((-1 : ℚ[X]) ^ n * (p2E_BVnum L n /ₘ (X - 1) ^ n)).natDegree ≤
        (p2E_BVnum L n /ₘ (X - 1) ^ n).natDegree := by
      have h4 : (-1 : ℚ[X]) ^ n = C ((-1) ^ n) := by simp
      rw [h4]
      exact natDegree_C_mul_le _ _
    refine h3.trans ?_
    rw [natDegree_divByMonic _ hmonic]
    have h5 : ((X - 1 : ℚ[X]) ^ n).natDegree = n := by
      rw [← C_1, natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  · rw [p2E_BV_eq_div, h1, map_mul, mul_comm, mul_div_assoc, div_self, mul_one]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hX

/-- `B_{V,n} = B_n` for `n ≥ 1` and `2n ≤ L` (Theorem `thm:moment`; the paper has `L > 2n`), as
polynomials in `ℚ[y]`. -/
theorem p2K_BVpoly_stable (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n)
    (hnL : 2 * n ≤ L) : p2K_BVpoly L n = (exAE_B n).map (Int.castRingHom ℚ) := by
  have h := p2C_BV_stable L n hn hnL
  rw [(p2K_BVpoly_spec L hL n hn).2.2] at h
  exact RatFunc.algebraMap_injective ℚ h

/-- (eq:moment) at finite volume and at a complex point:
`(1 - y)^n B_{V,n}(y) = ½ binom(2n, n) - V⁻¹ Σ_m binom(2n, n+m) H_m[Q_V](y)`, in the notation
`q_{L,m} = -V⁻¹ H_m[Q_V]`. -/
theorem p2K_BV_moment (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) (y : ℂ) :
    (1 - y) ^ n * aeval y (p2K_BVpoly L n) = (Nat.centralBinom n : ℂ) / 2 +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℂ) * aeval y (exAH_qL L m) := by
  have h := congrArg (aeval y) (p2K_BVpoly_spec L hL n hn).1
  rw [map_mul, map_pow, map_sub, map_one, aeval_X] at h
  rw [← h, p2E_BVnum, map_add, map_sum, aeval_C, map_div₀, map_natCast, map_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, map_natCast]

/-- The value of the rational function `B_{V,n}` at a complex point is the value of the polynomial
`B_{V,n}`, for `L ≥ 3`. -/
theorem p2K_BV_eval (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) (y : ℂ) :
    RatFunc.eval (algebraMap ℚ ℂ) y (p2C_BV L n) = aeval y (p2K_BVpoly L n) := by
  rw [(p2K_BVpoly_spec L hL n hn).2.2, RatFunc.eval_algebraMap, aeval_def]
  rfl

/-- `B_{V,n}` as a complex polynomial has the values of `B_{V,n}`. -/
theorem p2K_BV_map_eval (L : ℕ) [NeZero L] (n : ℕ) (y : ℂ) :
    ((p2K_BVpoly L n).map (algebraMap ℚ ℂ)).eval y = aeval y (p2K_BVpoly L n) := by
  rw [eval_map, aeval_def]

/-- The bound on the circle: for `L ≥ 3`, `n ≥ 1` and `|y| = 3/2`,
`|B_{V,n}(y)| ≤ [2 (108 + 2 + 1/108)]^n`. -/
theorem p2K_BV_norm_circle (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) (y : ℂ)
    (hy : ‖y‖ = 3 / 2) : ‖aeval y (p2K_BVpoly L n)‖ ≤ (2 * (108 + 2 + 1 / 108)) ^ n := by
  refine (p2K_moment_norm_le n y _ (fun m ↦ aeval y (exAH_qL L m)) 108 (1 / 2) (by norm_num)
    (by norm_num) (p2K_one_sub_norm_ge y hy) (fun m _ ↦ ?_) (p2K_BV_moment L hL n hn y)).trans_eq ?_
  · exact (p2K_qL_norm_le L hL m y hy).2.trans (div_le_self (by positivity) (by norm_num))
  · norm_num

/-- **`|B_{V,n}(y)| ≤ 227^n` for `|y| ≤ 3/2` on every periodic cube** (App. C l.22-27, audit C.05):
for every side `L ≥ 3`, every `n ≥ 1` (no relation between `n` and `L`) and every complex `y` with
`|y| ≤ 3/2`, the value at `y` of `B_{V,n} = (2V)⁻¹ Tr(α^n) ∈ ℚ(y)` has modulus at most `227^n`. The
same arguments give the coefficient bound `|[y^k] B_{V,n}| < 227^n (2/3)^k` of (eq:height) at finite
volume. -/
theorem p2K_BV_bound (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ ≤ 3 / 2 → ‖RatFunc.eval (algebraMap ℚ ℂ) y (p2C_BV L n)‖ ≤ 227 ^ n) ∧
      (∀ y : ℂ, ‖y‖ ≤ 3 / 2 → ‖aeval y (p2K_BVpoly L n)‖ ≤ 227 ^ n) ∧
      ∀ k : ℕ, ‖((p2K_BVpoly L n).map (algebraMap ℚ ℂ)).coeff k‖ < 227 ^ n * (2 / 3) ^ k := by
  have hlt : ((2 * (108 + 2 + 1 / 108) : ℝ)) ^ n < 227 ^ n :=
    pow_lt_pow_left₀ p2K_height_const.2.1 (by norm_num) (by omega)
  have h1 : ∀ y : ℂ, ‖y‖ ≤ 3 / 2 → ‖aeval y (p2K_BVpoly L n)‖ ≤ 227 ^ n := by
    intro y hy
    rw [← p2K_BV_map_eval]
    refine p2K_maxmod _ (3 / 2) _ (by norm_num) (fun z hz ↦ ?_) y hy
    rw [p2K_BV_map_eval]
    exact (p2K_BV_norm_circle L hL n hn z hz).trans hlt.le
  refine ⟨fun y hy ↦ by rw [p2K_BV_eval L hL n hn]; exact h1 y hy, h1, fun k ↦ ?_⟩
  have h2 := exAF_cauchy_poly ((p2K_BVpoly L n).map (algebraMap ℚ ℂ)) (3 / 2) _ (by norm_num)
    (fun z hz ↦ by
      rw [p2K_BV_map_eval]
      exact p2K_BV_norm_circle L hL n hn z hz) k
  refine h2.trans_lt ?_
  have h3 : ((3 / 2 : ℝ) ^ k)⁻¹ = (2 / 3) ^ k := by
    rw [← inv_pow]
    norm_num
  rw [div_eq_mul_inv, h3]
  exact mul_lt_mul_of_pos_right hlt (by positivity)

end

end Ising3D
