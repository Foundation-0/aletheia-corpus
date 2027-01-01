import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.ClosedForms.Moments.Main

/-!
# Stage P2F: two consequences of (eq:error) stated in the appendices

* Appendix B (`B-integer-reconstruction.tex`, lines 733-774): the centred second difference
  `D_{N,δ}(x)` of the truncated pressure in the variable `x = -log y = 4K` differs from the
  second difference of the pressure by at most `2/(δ² √N)`: `p2F_second_difference_bound`;
* Appendix C (`C-series-expansions.tex`, lines 59-72): `B_n(0) = ½ binom(2n, n)` and
  `lim_{K → ∞} [ψ_{3D}(y, 0) - 3K] = log 2 - ½ Σ_{n ≥ 1} binom(2n, n)/(n 4^n) = 0`:
  `p2F_B_eval_zero`, `p2F_binomial_series`, `p2F_low_temperature_limit`.

Definitions: `p2F_PN N x = P_N(x) = ψ^{[N]}(e^{-x}, 0)`, `p2F_Pinf x = ψ_{3D}(e^{-x}, 0)`,
`p2F_D f δ x = (f(x + δ) - 2 f(x) + f(x - δ))/δ²`, so that `D_{N,δ}(x) = p2F_D (p2F_PN N) δ x`.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The truncated zero-field pressure `P_N(x) = ψ^{[N]}(e^{-x}, 0)` in the variable
`x = -log y = 4K` (appendix B, lines 733-738). -/
def p2F_PN (N : ℕ) (x : ℝ) : ℝ := p2F_psiN N (Real.exp (-x)) 0

/-- The zero-field pressure `ψ_{3D}(e^{-x}, 0)` in the variable `x = -log y = 4K`. -/
def p2F_Pinf (x : ℝ) : ℝ := p2F_psi3D (Real.exp (-x)) 0

/-- The centred second difference `(f(x + δ) - 2 f(x) + f(x - δ))/δ²`; the paper's
`D_{N,δ}(x)` of (eq:thermal-difference) is `p2F_D (p2F_PN N) δ x`. -/
def p2F_D (f : ℝ → ℝ) (δ x : ℝ) : ℝ := (f (x + δ) - 2 * f x + f (x - δ)) / δ ^ 2

end

/-! ### The second difference of the pressure -/

/-- `P_N(x)` at `x = 4K` is the truncated zero-field pressure at the coupling `K`, and
`ψ_{3D}(e^{-x}, 0)` is the zero-field pressure at `K = x/4`. -/
theorem p2F_PN_eq (N : ℕ) (x : ℝ) :
    p2F_PN N x = exAP_psiSeries N (x / 4) 0 ∧ p2F_Pinf x = isoPressure (x / 4) := by
  have h : Real.exp (-x) = exAE_y (x / 4) := by
    rw [exAE_y]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [p2F_PN, h, p2F_psiN_eq]
  · rw [p2F_Pinf, h, p2F_psi3D_eq]
    rfl

/-- **The errors at the three points** (appendix B, lines 765-766): for `N ≥ 1` and `0 < δ ≤ x`,
"both the sum of the two endpoint errors and twice the error at the centre lie in
`[0, 2/√N]`". -/
theorem p2F_three_errors (N : ℕ) (hN : 1 ≤ N) (δ x : ℝ) (hδ : 0 < δ) (hx : δ ≤ x) :
    (p2F_PN N (x + δ) - p2F_Pinf (x + δ)) + (p2F_PN N (x - δ) - p2F_Pinf (x - δ)) ∈
        Set.Icc 0 (2 / Real.sqrt N) ∧
      2 * (p2F_PN N x - p2F_Pinf x) ∈ Set.Icc 0 (2 / Real.sqrt N) := by
  have h : ∀ z : ℝ, 0 ≤ z → 0 ≤ p2F_PN N z - p2F_Pinf z ∧
      p2F_PN N z - p2F_Pinf z ≤ 1 / Real.sqrt N := fun z hz ↦ by
    rw [(p2F_PN_eq N z).1, (p2F_PN_eq N z).2]
    exact p2F_error (z / 4) (by linarith) N hN
  have h1 := h (x + δ) (by linarith)
  have h2 := h (x - δ) (by linarith)
  have h3 := h x (by linarith)
  have h4 : 2 / Real.sqrt (N : ℝ) = 2 * (1 / Real.sqrt N) := by ring
  rw [h4]
  constructor <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The second difference of the pressure** (appendix B, lines 764-772): for `N ≥ 1` and
`0 < δ < x` (also `δ = x`),
`|D_{N,δ}(x) - (ψ(e^{-(x+δ)}, 0) - 2ψ(e^{-x}, 0) + ψ(e^{-(x-δ)}, 0))/δ²| ≤ 2/(δ² √N)`,
`ψ = ψ_{3D}`. -/
theorem p2F_second_difference_bound (N : ℕ) (hN : 1 ≤ N) (δ x : ℝ) (hδ : 0 < δ) (hx : δ ≤ x) :
    |p2F_D (p2F_PN N) δ x - p2F_D p2F_Pinf δ x| ≤ 2 / (δ ^ 2 * Real.sqrt N) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p2F_three_errors N hN δ x hδ hx
  have hd : 0 < δ ^ 2 := by positivity
  have h5 : p2F_D (p2F_PN N) δ x - p2F_D p2F_Pinf δ x =
      ((p2F_PN N (x + δ) - p2F_Pinf (x + δ)) + (p2F_PN N (x - δ) - p2F_Pinf (x - δ)) -
        2 * (p2F_PN N x - p2F_Pinf x)) / δ ^ 2 := by
    rw [p2F_D, p2F_D]
    ring
  have h6 : 2 / (δ ^ 2 * Real.sqrt N) = 2 / Real.sqrt N / δ ^ 2 := by
    rw [div_div, mul_comm]
  rw [h5, h6, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [abs_le]
  constructor <;> linarith

/-- **`N → ∞` at fixed `δ`** (appendix B, lines 763-764 and 773): for `0 < δ ≤ x`, `D_{N,δ}(x)`
converges to the centred second difference of the pressure. -/
theorem p2F_second_difference_tendsto (δ x : ℝ) (hδ : 0 < δ) (hx : δ ≤ x) :
    Tendsto (fun N : ℕ ↦ p2F_D (p2F_PN N) δ x) atTop (𝓝 (p2F_D p2F_Pinf δ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ 2 / δ ^ 2 * (Real.sqrt (N : ℝ))⁻¹) atTop
      (𝓝 (2 / δ ^ 2 * 0)) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul _
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (p2F_second_difference_bound N hN δ x hδ hx).trans (le_of_eq ?_)
  rw [← div_div, div_eq_mul_inv (2 / δ ^ 2)]

/-! ### The zero-temperature limit -/

/-- **`B_n(0) = ½ binom(2n, n)`** (appendix C, lines 62-64), for `n ≥ 1`: in `ℤ` as
`2 B_n(0) = binom(2n, n)`, and as a real number. -/
theorem p2F_B_eval_zero (n : ℕ) (hn : 1 ≤ n) :
    2 * (exAE_B n).eval 0 = (Nat.centralBinom n : ℤ) ∧
      aeval (0 : ℝ) (exAE_B n) = 1 / 2 * (Nat.centralBinom n : ℝ) := by
  have h1 := congrArg (eval 0) (exAE_height_divisibility n hn).1
  rw [eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow, one_mul] at h1
  have h2 := congrArg (eval 0) (exAE_two_mul_C n hn)
  have h3 : ∀ m ∈ Finset.Icc 1 n,
      eval 0 (C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * exAE_q m) = 0 := fun m hm ↦ by
    have hm1 := (Finset.mem_Icc.1 hm).1
    rw [eval_mul, ← coeff_zero_eq_eval_zero (exAE_q m), exAS_q_support m 0 (by positivity),
      mul_zero]
  rw [eval_mul, eval_add, eval_mul, eval_finsetSum, Finset.sum_eq_zero h3, mul_zero, add_zero,
    eval_C, eval_ofNat, h1] at h2
  refine ⟨h2, ?_⟩
  have h4 : aeval (0 : ℝ) (exAE_B n) = (((exAE_B n).eval 0 : ℤ) : ℝ) := by
    have h5 := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (0 : ℤ) (exAE_B n)
    rwa [map_zero] at h5
  rw [h4]
  have h5 : (2 : ℝ) * (((exAE_B n).eval 0 : ℤ) : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast h2
  linarith

/-- **The limit `y ↓ 0` of the moments**: `m_n(y) → binom(2n, n)/4^n` as `K → ∞`, every `n`. -/
theorem p2F_M_tendsto (n : ℕ) :
    Tendsto (fun K : ℝ ↦ exAE_M n K) atTop (𝓝 ((Nat.centralBinom n : ℝ) / 4 ^ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [exAP_M_zero, Nat.centralBinom_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  have hy : Tendsto exAE_y atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h1 : Continuous fun y : ℝ ↦ 2 * ((1 - y) / 4) ^ n * aeval y (exAE_B n) := by
    have h2 : Continuous fun y : ℝ ↦ aeval y (exAE_B n) := (exAE_B n).continuous_aeval
    fun_prop
  have h3 := (h1.tendsto 0).comp hy
  have h4 : 2 * ((1 - (0 : ℝ)) / 4) ^ n * aeval (0 : ℝ) (exAE_B n) =
      (Nat.centralBinom n : ℝ) / 4 ^ n := by
    rw [(p2F_B_eval_zero n hn).2, sub_zero, div_pow, one_pow]
    ring
  rw [h4] at h3
  refine h3.congr fun K ↦ ?_
  rw [exAG_M_eq K n hn, exAE_d]
  rfl

/-- `a/n ≤ n^{-3/2}` if `a ≤ 1/√(n+1)`, `n ≥ 1`. -/
theorem p2F_div_le_rpow (a : ℝ) (n : ℕ) (hn : 1 ≤ n) (ha : a ≤ 1 / Real.sqrt ((n : ℝ) + 1)) :
    a / (n : ℝ) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hpos
  have h2 : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / Real.sqrt n :=
    one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt (by linarith))
  rw [exAB_gam_rpow_neg _ hpos, div_le_iff₀ hpos]
  refine (ha.trans h2).trans (le_of_eq ?_)
  field_simp

/-- The binomial sum converges: the bound of lem:uniform passes to the limit `y ↓ 0`. -/
theorem p2F_binomial_summable :
    Summable fun n : ℕ ↦
      (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (exAB_summable_tail 0)
  have h1 : (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) ≤
      1 / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := by
    refine le_of_tendsto (p2F_M_tendsto (n + 1)) ?_
    filter_upwards [eventually_ge_atTop 0] with K hK
    exact (p2F_lem_uniform_limit K hK (n + 1)).2
  have h2 := p2F_div_le_rpow _ (n + 1) (by omega) h1
  rw [div_div, mul_comm ((4 : ℝ) ^ (n + 1))] at h2
  push_cast at h2 ⊢
  rw [add_zero]
  exact h2

/-- `∫_0^π cos^{2n} x dx = π binom(2n, n)/4^n`. -/
theorem p2F_integral_cos_pow (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * n) =
      Real.pi * ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [mul_add, mul_one, integral_cos_pow, ih, Real.sin_pi, Real.sin_zero]
    have h2 : (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * Nat.centralBinom n / ((n : ℝ) + 1) := by
      rw [← h1]
      field_simp
    rw [h2]
    push_cast
    field_simp
    ring

/-- **The binomial sum** (appendix C, lines 68-71): `Σ_{n ≥ 1} binom(2n, n)/(n 4^n) = 2 log 2`. -/
theorem p2F_binomial_series :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)))
      (2 * Real.log 2) := by
  have hc := p2F_integral_cos_pow
  have hint : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ ↦ Real.cos x ^ (2 * n)) volume 0 Real.pi :=
    fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.cos x ^ (2 * n)).intervalIntegrable _ _
  have hval : ∀ n : ℕ, ∫ x in Set.Ioc 0 Real.pi, (Real.cos x ^ 2) ^ (n + 1) / ((n : ℝ) + 1) =
      Real.pi * ((Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1))) := fun n ↦ by
    simp_rw [← pow_mul]
    rw [integral_div, ← intervalIntegral.integral_of_le Real.pi_pos.le, hc (n + 1)]
    field_simp
  obtain ⟨-, h2⟩ := exAB_integral_tsum_nonneg (volume.restrict (Set.Ioc 0 Real.pi))
    (fun (n : ℕ) (x : ℝ) ↦ (Real.cos x ^ 2) ^ (n + 1) / ((n : ℝ) + 1))
    (fun n ↦ by
      simp_rw [← pow_mul]
      exact ((hint (n + 1)).1).div_const _)
    (fun n ↦ Eventually.of_forall fun x ↦ by positivity)
    (by
      simp only [hval]
      exact p2F_binomial_summable.mul_left _)
  simp only [hval] at h2
  have h3 : ∫ x in Set.Ioc 0 Real.pi, ∑' n : ℕ, (Real.cos x ^ 2) ^ (n + 1) / ((n : ℝ) + 1) =
      Real.pi * (2 * Real.log 2) := by
    have h4 : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 Real.pi)),
        ∑' n : ℕ, (Real.cos x ^ 2) ^ (n + 1) / ((n : ℝ) + 1) =
          -2 * Real.log (Real.sin x) := by
      have h5 : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 Real.pi)), x ≠ Real.pi :=
        ae_restrict_of_ae (Measure.ae_ne volume Real.pi)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h5] with x hx hx1
      have hs : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_of_le_of_ne hx.2 hx1)
      have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq x]
      have hlt : |Real.cos x ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg _), hcs]
        linarith [pow_pos hs 2]
      rw [(Real.hasSum_pow_div_log_of_abs_lt_one hlt).tsum_eq, hcs, sub_sub_cancel, Real.log_pow]
      push_cast
      ring
    rw [integral_congr_ae h4, integral_const_mul,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_log_sin_zero_pi]
    ring
  rw [h3] at h2
  have h6 := h2.mul_left Real.pi⁻¹
  simp only [inv_mul_cancel_left₀ Real.pi_ne_zero] at h6
  exact h6

/-- **The zero-temperature limit** (appendix C, lines 65-71):
`lim_{K → ∞} [ψ_{3D}(y, 0) - 3K] = log 2 - ½ Σ_{n ≥ 1} binom(2n, n)/(n 4^n) = 0`, also as the
limit `y ↓ 0` of `ψ_{3D}(y, 0) + (3/4) log y`. -/
theorem p2F_low_temperature_limit :
    Tendsto (fun K : ℝ ↦ isoPressure K - 3 * K) atTop
      (𝓝 (Real.log 2 - 1 / 2 *
        ∑' n : ℕ, (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)))) ∧
    Real.log 2 - 1 / 2 *
      ∑' n : ℕ, (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)) = 0 ∧
    Tendsto (fun y : ℝ ↦ p2F_psi3D y 0 + 3 / 4 * Real.log y) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun K : ℝ ↦ isoPressure K - 3 * K) atTop
      (𝓝 (Real.log 2 - 1 / 2 *
        ∑' n : ℕ, (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)))) := by
    have h1 : Tendsto (fun K : ℝ ↦ ∑' n : ℕ, exAE_M (n + 1) K / ((n : ℝ) + 1)) atTop
        (𝓝 (∑' n : ℕ, (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)))) := by
      refine tendsto_tsum_of_dominated_convergence (exAB_summable_tail 0) (fun n ↦ ?_) ?_
      · have h2 := (p2F_M_tendsto (n + 1)).div_const ((n : ℝ) + 1)
        rwa [div_div, mul_comm ((4 : ℝ) ^ (n + 1))] at h2
      · filter_upwards [eventually_ge_atTop 0] with K hK n
        obtain ⟨h3, h4⟩ := p2F_lem_uniform_limit K hK (n + 1)
        rw [Real.norm_of_nonneg (div_nonneg h3 (by positivity))]
        have h5 := p2F_div_le_rpow (exAE_M (n + 1) K) (n + 1) (by omega) h4
        push_cast at h5 ⊢
        rw [add_zero]
        exact h5
    refine (tendsto_const_nhds.sub (h1.const_mul (1 / 2))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with K hK
    obtain ⟨-, -, h2, h3, -⟩ := exAG_main_J49 K hK
    rw [h2.tsum_eq, h3]
    ring
  have hzero : Real.log 2 - 1 / 2 *
      ∑' n : ℕ, (Nat.centralBinom (n + 1) : ℝ) / (((n : ℝ) + 1) * 4 ^ (n + 1)) = 0 := by
    rw [p2F_binomial_series.tsum_eq]
    ring
  refine ⟨hlim, hzero, ?_⟩
  rw [hzero] at hlim
  have hK : Tendsto p2F_K (𝓝[>] 0) atTop :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)
  refine (hlim.comp hK).congr fun y ↦ ?_
  change isoPressure (p2F_K y) - 3 * p2F_K y = isoPressure (p2F_K y) + 3 / 4 * Real.log y
  have h : p2F_K y = -(1 / 4) * Real.log y := rfl
  linarith

end Ising3D
