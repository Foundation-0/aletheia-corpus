import Ising.PaperII.Pressure.Analyticity.Series
import Ising.Shared.Analysis.PowerSeries.LineLogSeries
import Ising.Shared.Analysis.PowerSeries.LogCoeffComplex

/-!
# Paper II, stage P2M: the logarithm of a polynomial without zeros in a disk

General lemmas for the low-temperature expansion (appendix C of Paper II,
`appendices/C-series-expansions.tex` l.84-102). For `P ∈ ℂ[X]` with `P(0) = 1`,
`p2M_logC P n` is the coefficient of `X^n` in the formal logarithm `log P`.

* `p2M_logC_bound`: if `P` has no zero in `|z| < ρ`, then `|p2M_logC P n| ρ^n ≤ deg P`;
* `p2M_exp_log`: then `exp(Σ_n p2M_logC P n z^n) = P(z)` for `|z| < ρ`;
* `p2M_log_unique`: a logarithm of a given function on a disk is determined by its value at `0`.
-/

open Filter Topology Metric
open scoped Polynomial PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- The coefficient of `X^n` in the formal logarithm of `P ∈ ℂ[X]`, `P(0) = 1`. -/
noncomputable def p2M_logC (P : ℂ[X]) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((PowerSeries.log ℂ).subst ((P : ℂ⟦X⟧) - 1) : ℂ⟦X⟧)

/-- `P - 1` has no constant term. -/
theorem p2M_constantCoeff_sub_one (P : ℂ[X]) (h0 : P.coeff 0 = 1) :
    PowerSeries.constantCoeff ((P : ℂ⟦X⟧) - 1) = 0 := by
  rw [map_sub, map_one, Polynomial.constantCoeff_coe, h0, sub_self]

/-- The formal logarithm has no constant term. -/
theorem p2M_logC_zero (P : ℂ[X]) (h0 : P.coeff 0 = 1) : p2M_logC P 0 = 0 := by
  rw [p2M_logC, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.constantCoeff_subst_eq_zero (p2M_constantCoeff_sub_one P h0) _
    PowerSeries.constantCoeff_log

/-- The formal logarithm of `P(ρ X)`: its coefficients are `ρ^n [X^n] log P`. -/
theorem p2M_logC_scale (P : ℂ[X]) (h0 : P.coeff 0 = 1) (ρ : ℂ) (n : ℕ) :
    p2M_logC (P.comp (Polynomial.C ρ * Polynomial.X)) n = ρ ^ n * p2M_logC P n := by
  have hg : PowerSeries.HasSubst ((P : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (p2M_constantCoeff_sub_one P h0)
  have hres : ((P.comp (Polynomial.C ρ * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) - 1 =
      PowerSeries.rescale ρ ((P : ℂ⟦X⟧) - 1) := by
    rw [map_sub, map_one]
    congr 1
    ext k
    rw [Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff, PowerSeries.coeff_rescale,
      Polynomial.coeff_coe, mul_comm]
  rw [p2M_logC, p2M_logC, hres, ← PowerSeries.coeff_rescale]
  congr 1
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hg (PowerSeries.HasSubst.smul_X' ρ)]

/-- **Coefficient bound.** If `P(0) = 1` and `P` has no zero in `|z| < ρ`, every coefficient of the
formal logarithm satisfies `|[X^n] log P| ρ^n ≤ deg P`. -/
theorem p2M_logC_bound (P : ℂ[X]) (h0 : P.coeff 0 = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ z : ℂ, ‖z‖ < ρ → P.eval z ≠ 0) (n : ℕ) :
    ‖p2M_logC P n‖ * ρ ^ n ≤ P.natDegree := by
  set Q : ℂ[X] := P.comp (Polynomial.C (ρ : ℂ) * Polynomial.X) with hQ
  have h1 : Q.coeff 0 = 1 := by
    rw [hQ, Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one, h0]
  have h2 : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0 := by
    intro z hz1
    rw [hQ, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine hz _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith
  have h3 : ‖p2M_logC Q n‖ ≤ Q.natDegree := norm_coeff_log_le_of_zero_free Q h1 h2 n
  have h4 : Q.natDegree ≤ P.natDegree := by
    rw [hQ, Polynomial.natDegree_comp]
    calc P.natDegree * (Polynomial.C (ρ : ℂ) * Polynomial.X : ℂ[X]).natDegree
        ≤ P.natDegree * 1 := Nat.mul_le_mul_left _
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      _ = P.natDegree := mul_one _
  rw [hQ, p2M_logC_scale P h0, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, mul_comm] at h3
  exact h3.trans (by exact_mod_cast h4)

/-- **The logarithmic derivative**: `P'(z) = P(z) Σ_n (n + 1) [X^{n+1}] log P · z^n` in `|z| < ρ`.
-/
theorem p2M_logderiv (P : ℂ[X]) (h0 : P.coeff 0 = 1) (ρ C : ℝ) (hρ : 0 < ρ)
    (hb : ∀ n, ‖p2M_logC P n‖ * ρ ^ n ≤ C) (z : ℂ) (hz : ‖z‖ < ρ) :
    P.derivative.eval z =
      P.eval z * ∑' n : ℕ, ((n : ℂ) + 1) * p2M_logC P (n + 1) * z ^ n := by
  have hcoeff : ∀ n : ℕ, P.derivative.coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        P.coeff ij.1 * (((ij.2 : ℂ) + 1) * p2M_logC P (ij.2 + 1)) := by
    intro n
    have h := natCast_mul_coeff_eq_sum_log_subst P h0 (n + 1)
    rw [Finset.Nat.sum_antidiagonal_succ'] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add] at h
    rw [Polynomial.coeff_derivative, mul_comm]
    push_cast at h
    rw [h]
    rfl
  have hfin : ∀ Q : ℂ[X], HasSum (fun n : ℕ ↦ Q.coeff n * z ^ n) (Q.eval z) ∧
      Summable fun n : ℕ ↦ ‖Q.coeff n * z ^ n‖ := by
    intro Q
    have hzero : ∀ n ∉ Finset.range (Q.natDegree + 1), Q.coeff n * z ^ n = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    refine ⟨?_, summable_of_ne_finset_zero (s := Finset.range (Q.natDegree + 1)) fun n hn ↦ by
      rw [hzero n hn, norm_zero]⟩
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero hzero
  have hs := (p2M_ser_hasDerivAt (p2M_logC P) ρ C hρ hb z hz).1.norm
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hfin P).2 hs
  rw [(hfin P).1.tsum_eq] at h1
  rw [h1, ← (hfin P.derivative).1.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [← hij, pow_add]
  ring

/-- **Exponentiation.** If `P(0) = 1` and `P` has no zero in `|z| < ρ`, the sum
`ℓ(z) = Σ_n [X^n] log P · z^n` converges for `|z| < ρ` and `exp ℓ(z) = P(z)`. -/
theorem p2M_exp_log (P : ℂ[X]) (h0 : P.coeff 0 = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ z : ℂ, ‖z‖ < ρ → P.eval z ≠ 0) (z : ℂ) (hz1 : ‖z‖ < ρ) :
    Complex.exp (p2M_ser (p2M_logC P) z) = P.eval z := by
  have hb := p2M_logC_bound P h0 ρ hρ hz
  set ℓ := p2M_ser (p2M_logC P) with hℓ
  have hd : ∀ w ∈ ball (0 : ℂ) ρ, HasDerivAt (fun w ↦ P.eval w * Complex.exp (-ℓ w)) 0 w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := (p2M_ser_hasDerivAt (p2M_logC P) ρ _ hρ hb w hw).2
    have h2 := p2M_logderiv P h0 ρ _ hρ hb w hw
    refine ((P.hasDerivAt w).fun_mul h1.fun_neg.cexp).congr_deriv ?_
    rw [h2]
    ring
  have hconst : P.eval z * Complex.exp (-ℓ z) = P.eval 0 * Complex.exp (-ℓ 0) := by
    refine (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w ↦ P.eval w * Complex.exp (-ℓ w))
      (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_)
      (mem_ball_zero_iff.2 hz1) (mem_ball_self hρ)
    rw [fderivWithin_of_isOpen isOpen_ball hw]
    have h3 := (hd w hw).hasFDerivAt.fderiv
    rw [h3]
    ext
    simp
  have hℓ0 : ℓ 0 = 0 := by
    rw [hℓ, p2M_ser, tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero],
      p2M_logC_zero P h0, zero_mul]
  rw [hℓ0, neg_zero, Complex.exp_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero, h0,
    Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hconst
  exact hconst.symm

/-- **Uniqueness of the logarithm on a disk.** Two analytic functions on `|z| < ρ` with the same
exponential and the same value at `0` are equal. -/
theorem p2M_log_unique (f g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball 0 ρ)) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (h : ∀ z ∈ ball (0 : ℂ) ρ, Complex.exp (f z) = Complex.exp (g z)) (h0 : f 0 = g 0) :
    ∀ z ∈ ball (0 : ℂ) ρ, f z = g z := by
  intro z hz
  have hd : ∀ w ∈ ball (0 : ℂ) ρ, HasDerivAt (fun w ↦ f w - g w) 0 w := by
    intro w hw
    have hfw := (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hgw := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h1 : (fun w ↦ Complex.exp (f w)) =ᶠ[𝓝 w] fun w ↦ Complex.exp (g w) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact h v hv
    have h2 := (hfw.cexp.congr_of_eventuallyEq h1.symm).unique hgw.cexp
    rw [h w hw] at h2
    have h3 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    exact (hfw.fun_sub hgw).congr_deriv (by rw [h3, sub_self])
  have hconst : f z - g z = f 0 - g 0 := by
    refine (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w ↦ f w - g w)
      (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_)
      hz (mem_ball_self hρ)
    rw [fderivWithin_of_isOpen isOpen_ball hw]
    have h3 := (hd w hw).hasFDerivAt.fderiv
    rw [h3]
    ext
    simp
  rw [h0, sub_self] at hconst
  exact sub_eq_zero.1 hconst

end Ising3D
