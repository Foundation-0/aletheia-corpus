import Ising.PaperI.Anisotropic.Resolvent.Analytic
import Ising.Shared.Anisotropic.Domain.FormalLogarithm
import Ising.PaperI.Anisotropic.Resolvent.Strip

/-!
# The stabilised slope is the coefficient of `Λ = log λ`: complex lines

Combined manuscript, proof of Lemma `aniso:rationality`, the last sentence of the resolvent
paragraph: "By Cauchy's estimates, every Taylor coefficient of `E_N` tends to zero; since an
affine function of `N` with this property necessarily has zero slope, the stabilized
longitudinal slope coincides exactly with the corresponding coefficient of `Λ_{L,M}`."

This file is glue (complete relative to the locked statements of the files it imports). It
works on a complex line `t ↦ t p` through the origin such that `t p` is good (`combRZ_good`)
for `|t| < 1`; Taylor coefficients are those of the restriction to the line
(`combRZ_lineCoeff`), and the corresponding quantity of a formal series is the value at `p` of
its homogeneous component (`combRZ_homEval`).

* `combRZ_lineCoeff_identity`: coefficientwise form of `log Z_N = N Λ + log a + E_N`;
* `combRZ_norm_lineCoeff_stripErr_le`: Cauchy's estimate on the circle `|t| = 1/2`, giving
  `|[t^d] E_N(t p)| ≤ 2^d (2/7)^N`;
* `combRZ_homEval_htLog_succ_sub`: for `N ≥ d` the increment in `N` of the degree-`d` part of
  `log Z_N` is the degree-`d` part of `log stripRatio` (the stabilised slope);
* `combRZ_strip_slope_line`: the Taylor coefficients of `E_N` tend to `0`, and the Taylor
  coefficients of `Λ` along the line are the stabilised slopes.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-! ### Holomorphy along the line -/

/-- A point of a polydisc of good points stays good along the closed unit disc of its line. -/
theorem combRZ_good_smul (W W' : ℕ) (ε : ℝ)
    (hgood : ∀ p : Fin 3 → ℂ, (∀ i, ‖p i‖ ≤ ε) → combRZ_good W W' p) (p : Fin 3 → ℂ)
    (hp : ∀ i, ‖p i‖ ≤ ε) (t : ℂ) (ht : ‖t‖ ≤ 1) : combRZ_good W W' (t • p) := by
  refine hgood _ fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖t‖ * ‖p i‖ ≤ 1 * ε := mul_le_mul ht (hp i) (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

/-- The eigenvalue is holomorphic along a good line. -/
theorem combRZ_differentiableOn_stripEig_line (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) :
    DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripEig W W' (t • p)) (Metric.ball 0 1) :=
  combRZ_differentiableOn_eig (combRZ_vac W W') _ Metric.isOpen_ball
    (fun t ↦ combRZ_T W W' (t • p))
    (fun i j ↦ (combRZ_T_differentiable W W' p i j).differentiableOn)
    (fun t ht ↦ hp t (mem_ball_zero_iff.mp ht))

/-- `Λ = Log λ` is holomorphic along a good line. -/
theorem combRZ_differentiableOn_stripLog_line (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) :
    DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripLog W W' (t • p)) (Metric.ball 0 1) := by
  refine (combRZ_differentiableOn_stripEig_line W W' p hp).clog fun t ht ↦ ?_
  have h := combRZ_norm_eig_sub_one_le (combRZ_vac W W') _ (hp t (mem_ball_zero_iff.mp ht))
  have e : combRZ_stripEig W W' (t • p) = 1 + (combRZ_stripEig W W' (t • p) - 1) := by ring
  rw [e]
  exact Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt h (by norm_num))

/-- `Log a` is holomorphic along a good line. -/
theorem combRZ_differentiableOn_stripLogAmp_line (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) :
    DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) (Metric.ball 0 1) := by
  have hamp : DifferentiableOn ℂ
      (fun t : ℂ ↦ combRZ_amp (combRZ_T W W' (t • p)) (combRZ_vac W W')) (Metric.ball 0 1) :=
    combRZ_differentiableOn_amp (combRZ_vac W W') _ Metric.isOpen_ball
      (fun t ↦ combRZ_T W W' (t • p))
      (fun i j ↦ (combRZ_T_differentiable W W' p i j).differentiableOn)
      (fun t ht ↦ hp t (mem_ball_zero_iff.mp ht))
  refine hamp.clog fun t ht ↦ ?_
  have h := combRZ_norm_amp_sub_one_le (combRZ_vac W W') _ (hp t (mem_ball_zero_iff.mp ht))
  have e : combRZ_amp (combRZ_T W W' (t • p)) (combRZ_vac W W') =
      1 + (combRZ_amp (combRZ_T W W' (t • p)) (combRZ_vac W W') - 1) := by ring
  rw [e]
  exact Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt h (by norm_num))

/-- The error term `E_N` is holomorphic along a good line. -/
theorem combRZ_differentiableOn_stripErr_line (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) (N : ℕ) :
    DifferentiableOn ℂ (fun t : ℂ ↦ combRZ_stripErr W W' N (t • p)) (Metric.ball 0 1) :=
  combRZ_differentiableOn_err (combRZ_vac W W') _ Metric.isOpen_ball
    (fun t ↦ combRZ_T W W' (t • p))
    (fun i j ↦ (combRZ_T_differentiable W W' p i j).differentiableOn)
    (fun t ht ↦ hp t (mem_ball_zero_iff.mp ht)) N

/-! ### The branches at the origin -/

/-- `Λ(0) = 0`. -/
theorem combRZ_stripLog_zero (W W' : ℕ) : combRZ_stripLog W W' 0 = 0 := by
  rw [combRZ_stripLog, combRZ_stripEig, combRZ_T_zero, combRZ_eig_single, Complex.log_one]

/-- `Log a(0) = 0`. -/
theorem combRZ_stripLogAmp_zero (W W' : ℕ) : combRZ_stripLogAmp W W' 0 = 0 := by
  rw [combRZ_stripLogAmp, combRZ_T_zero, combRZ_amp_single, Complex.log_one]

/-- `E_N(0) = 0`. -/
theorem combRZ_stripErr_zero (W W' N : ℕ) : combRZ_stripErr W W' N 0 = 0 := by
  rw [combRZ_stripErr, combRZ_T_zero, combRZ_err_single]

/-- **`log Z_N = N Λ + log a + E_N`** at a good point: the exponential of the right-hand side
is the value of the partition polynomial `Z_N = stripVec W W' N ∅` of the strip of length
`N`. -/
theorem combRZ_exp_strip (W W' : ℕ) (p : Fin 3 → ℂ) (hp : combRZ_good W W' p) (N : ℕ) :
    Complex.exp (N * combRZ_stripLog W W' p + combRZ_stripLogAmp W W' p +
      combRZ_stripErr W W' N p) = MvPolynomial.aeval p (stripVec W W' N ∅) := by
  have h := (combRZ_log_identity (combRZ_vac W W') _ hp N).2.2.2.2.1
  rw [combRZ_T_pow_apply] at h
  exact h

/-! ### Coefficients along the line -/

/-- **Coefficientwise form of `log Z_N = N Λ + log a + E_N`.** Along a good line, the value at
`p` of the degree-`d` part of the formal logarithm `htLog` of the strip of length `N` is
`N [t^d] Λ + [t^d] log a + [t^d] E_N`. -/
theorem combRZ_lineCoeff_identity (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) (N d : ℕ) :
    combRZ_homEval (htLog (box ![N, W, W'])) p d =
      N * combRZ_lineCoeff (combRZ_stripLog W W') p d +
        combRZ_lineCoeff (combRZ_stripLogAmp W W') p d +
        combRZ_lineCoeff (combRZ_stripErr W W' N) p d := by
  have hg1 := combRZ_differentiableOn_stripLog_line W W' p hp
  have hg2 := combRZ_differentiableOn_stripLogAmp_line W W' p hp
  have hg3 := combRZ_differentiableOn_stripErr_line W W' p hp N
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hc1 : ContDiffAt ℂ d (fun t : ℂ ↦ combRZ_stripLog W W' (t • p)) 0 :=
    (hg1.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hc2 : ContDiffAt ℂ d (fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) 0 :=
    (hg2.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hc3 : ContDiffAt ℂ d (fun t : ℂ ↦ combRZ_stripErr W W' N (t • p)) 0 :=
    (hg3.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hfd : DifferentiableOn ℂ (fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p) +
      combRZ_stripLogAmp W W' (t • p) + combRZ_stripErr W W' N (t • p)) (Metric.ball 0 1) :=
    ((hg1.const_mul (N : ℂ)).add hg2).add hg3
  have hf0 : (N : ℂ) * combRZ_stripLog W W' ((0 : ℂ) • p) +
      combRZ_stripLogAmp W W' ((0 : ℂ) • p) + combRZ_stripErr W W' N ((0 : ℂ) • p) = 0 := by
    rw [zero_smul, combRZ_stripLog_zero, combRZ_stripLogAmp_zero, combRZ_stripErr_zero]
    ring
  have hH := combRZ_lineCoeff_log (stripVec W W' N ∅) (constantCoeff_stripVec_empty W W' N) p
    (fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p) +
      combRZ_stripLogAmp W W' (t • p) + combRZ_stripErr W W' N (t • p)) 1 one_pos hfd hf0
    (fun t ht ↦ combRZ_exp_strip W W' (t • p) (hp t (mem_ball_zero_iff.mp ht)) N) d
  have hlog : htLog (box ![N, W, W']) =
      (PowerSeries.log ℚ).subst (toSeries (stripVec W W' N ∅) - 1) := by
    rw [htLog, htPolynomial_box_eq_stripVec]
    rfl
  have hlin : iteratedDeriv d (fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p) +
      combRZ_stripLogAmp W W' (t • p) + combRZ_stripErr W W' N (t • p)) 0 =
      N * iteratedDeriv d (fun t : ℂ ↦ combRZ_stripLog W W' (t • p)) 0 +
        iteratedDeriv d (fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) 0 +
        iteratedDeriv d (fun t : ℂ ↦ combRZ_stripErr W W' N (t • p)) 0 := by
    have e1 : (fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p) +
        combRZ_stripLogAmp W W' (t • p) + combRZ_stripErr W W' N (t • p)) =
        ((fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p)) +
          fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) +
          fun t : ℂ ↦ combRZ_stripErr W W' N (t • p) := rfl
    have hA : ContDiffAt ℂ d (fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p)) 0 :=
      contDiffAt_const.mul hc1
    have hAB : ContDiffAt ℂ d ((fun t : ℂ ↦ (N : ℂ) * combRZ_stripLog W W' (t • p)) +
        fun t : ℂ ↦ combRZ_stripLogAmp W W' (t • p)) 0 := hA.add hc2
    rw [e1, iteratedDeriv_add hAB hc3, iteratedDeriv_add hA hc2, iteratedDeriv_const_mul_field]
  rw [hlog, ← hH, hlin, combRZ_lineCoeff, combRZ_lineCoeff, combRZ_lineCoeff]
  ring

/-- **Cauchy's estimate for `E_N`.** Along a good line, `|[t^d] E_N(t p)| ≤ 2^d (2/7)^N`
(Cauchy's estimate on the circle `|t| = 1/2` and `|E_N| ≤ (2/7)^N`). -/
theorem combRZ_norm_lineCoeff_stripErr_le (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) (N d : ℕ) :
    ‖combRZ_lineCoeff (combRZ_stripErr W W' N) p d‖ ≤ 2 ^ d * (2 / 7) ^ N := by
  have hg3 := combRZ_differentiableOn_stripErr_line W W' p hp N
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hdc := hg3.diffContOnCl_ball hsub
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
      ‖combRZ_stripErr W W' N (z • p)‖ ≤ (2 / 7) ^ N := by
    intro z hz
    have hz' : ‖z‖ < 1 := by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hz]
      norm_num
    exact (combRZ_log_identity (combRZ_vac W W') _ (hp z hz') N).2.2.2.2.2
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d
    (by norm_num : (0 : ℝ) < 1 / 2) hdc hbound
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [combRZ_lineCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv d (fun t : ℂ ↦ combRZ_stripErr W W' N (t • p)) 0‖
      ≤ d.factorial * (2 / 7) ^ N / (1 / 2) ^ d := h
    _ = 2 ^ d * (2 / 7) ^ N * d.factorial := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        ring

/-! ### The formal side: the stabilised slope -/

/-- The coefficient of `log stripRatio` at `n` is the increment of the coefficients of `log Z`
between the lengths `L` and `L + 1`, for every `L ≥ n 0` (the library's `coeff_log_stripRatio`
is the case `L = n 0`): the increment is stable. -/
theorem combRZ_coeff_log_stripRatio_of_le (W W' L : ℕ) (n : Fin 3 →₀ ℕ) (hn : n 0 ≤ L) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) =
      MvPowerSeries.coeff n (htLog (box ![L + 1, W, W'])) -
        MvPowerSeries.coeff n (htLog (box ![L, W, W'])) := by
  have hZ : ∀ i, htLog (box ![i, W, W']) =
      (PowerSeries.log ℚ).subst (toSeries (stripVec W W' i ∅) - 1) := by
    intro i
    rw [htLog, htPolynomial_box_eq_stripVec]
    rfl
  have hμ : MvPowerSeries.constantCoeff
      (toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹) = 1 := by
    rw [map_mul, MvPowerSeries.constantCoeff_inv, constantCoeff_toSeries_stripVec_empty,
      constantCoeff_toSeries_stripVec_empty, inv_one, mul_one]
  have hmul : toSeries (stripVec W W' (L + 1) ∅) =
      toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹ *
        toSeries (stripVec W W' L ∅) := by
    rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_toSeries_stripVec_empty]; exact one_ne_zero), mul_one]
  rw [hZ, hZ, hmul, log_subst_mul _ _ hμ (constantCoeff_toSeries_stripVec_empty W W' _),
    map_add, add_sub_cancel_right]
  exact coeff_log_subst_eq_of_X_zero_pow_dvd_sub (constantCoeff_stripRatio W W') hμ
    (X_pow_dvd_stripRatio_sub W W' L) (Nat.lt_succ_of_le hn)

/-- For `N ≥ d`, the increment in `N` of the degree-`d` part of `log Z_N` is the degree-`d` part
of `log stripRatio`: in degree `d` the coefficients of `log Z_N` are affine in `N ≥ d`, with
slope the coefficients of `log stripRatio`. -/
theorem combRZ_homEval_htLog_succ_sub (W W' N d : ℕ) (p : Fin 3 → ℂ) (hd : d ≤ N) :
    combRZ_homEval (htLog (box ![N + 1, W, W'])) p d -
        combRZ_homEval (htLog (box ![N, W, W'])) p d =
      combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d := by
  rw [combRZ_homEval, combRZ_homEval, combRZ_homEval, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hn
  have hn0 : n 0 ≤ N := by
    have h1 : n 0 ≤ Finset.univ.sum n :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    omega
  rw [combRZ_coeff_log_stripRatio_of_le W W' N n hn0, Rat.cast_sub, sub_mul]

/-! ### The slope identity along a line -/

/-- **The stabilised slope is the coefficient of `Λ` (line form).** Let `t p` be good for
`|t| < 1`. Then, for every degree `d`:

* the `d`-th Taylor coefficient of `t ↦ E_N(t p)` tends to `0` as `N → ∞` (Cauchy's estimate);
* the `d`-th Taylor coefficient of `t ↦ Λ(t p) = Log λ(t p)` is the value at `p` of the
  degree-`d` part of `log stripRatio`, i.e. `Σ_{|n| = d} s_n p^n` where `s_n` is the stabilised
  longitudinal slope of the coefficient of `x^n` in `log Z_N` (`coeff_log_stripRatio`). -/
theorem combRZ_strip_slope_line (W W' : ℕ) (p : Fin 3 → ℂ)
    (hp : ∀ t : ℂ, ‖t‖ < 1 → combRZ_good W W' (t • p)) (d : ℕ) :
    Tendsto (fun N ↦ combRZ_lineCoeff (combRZ_stripErr W W' N) p d) atTop (𝓝 0) ∧
      combRZ_lineCoeff (combRZ_stripLog W W') p d =
        combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d := by
  have hlim : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ d * (2 / 7) ^ N) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 7)
      (by norm_num : (2 : ℝ) / 7 < 1)).const_mul ((2 : ℝ) ^ d)
    simpa using h
  refine ⟨squeeze_zero_norm (fun N ↦ combRZ_norm_lineCoeff_stripErr_le W W' p hp N d) hlim, ?_⟩
  have hkey : ∀ N, d ≤ N → ‖combRZ_lineCoeff (combRZ_stripLog W W') p d -
      combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d‖ ≤
      2 * ((2 : ℝ) ^ d * (2 / 7) ^ N) := by
    intro N hN
    have h1 := combRZ_lineCoeff_identity W W' p hp N d
    have h2 := combRZ_lineCoeff_identity W W' p hp (N + 1) d
    have h3 := combRZ_homEval_htLog_succ_sub W W' N d p hN
    have e : combRZ_lineCoeff (combRZ_stripLog W W') p d -
        combRZ_homEval ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) p d =
        combRZ_lineCoeff (combRZ_stripErr W W' N) p d -
          combRZ_lineCoeff (combRZ_stripErr W W' (N + 1)) p d := by
      rw [← h3, h1, h2]
      push_cast
      ring
    have b1 := combRZ_norm_lineCoeff_stripErr_le W W' p hp N d
    have b2 := combRZ_norm_lineCoeff_stripErr_le W W' p hp (N + 1) d
    have hmono : (2 : ℝ) ^ d * (2 / 7) ^ (N + 1) ≤ (2 : ℝ) ^ d * (2 / 7) ^ N :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)) (by positivity)
    rw [e]
    calc ‖combRZ_lineCoeff (combRZ_stripErr W W' N) p d -
          combRZ_lineCoeff (combRZ_stripErr W W' (N + 1)) p d‖
        ≤ ‖combRZ_lineCoeff (combRZ_stripErr W W' N) p d‖ +
          ‖combRZ_lineCoeff (combRZ_stripErr W W' (N + 1)) p d‖ := norm_sub_le _ _
      _ ≤ 2 * ((2 : ℝ) ^ d * (2 / 7) ^ N) := by linarith
  have hlim2 : Tendsto (fun N : ℕ ↦ 2 * ((2 : ℝ) ^ d * (2 / 7) ^ N)) atTop (𝓝 0) := by
    simpa using hlim.const_mul 2
  have hle := ge_of_tendsto hlim2 ((eventually_ge_atTop d).mono hkey)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Ising3D
