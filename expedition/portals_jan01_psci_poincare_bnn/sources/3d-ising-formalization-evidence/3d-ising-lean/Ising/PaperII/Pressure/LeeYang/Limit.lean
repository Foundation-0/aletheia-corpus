import Ising.PaperII.Pressure.LeeYang.Magnetization

/-!
# Stage P2E: the truncation identity at zero field and the limit of the traces

Paper II, section 5.5 (`05-zero-field.tex`, lines 368-386): (eq:truncated-pressure),
(eq:finiteerror); section 6.5 (`06-magnetic-field.tex`, lines 351-360): the second line of
(eq:trace-limit).

* `p2E_mom_stable`: (eq:bulk-moments), `m_{V,n}(y) = m_n(y)` for `2n ≤ L` (library:
  `exAH_moment_poly`), with `m_n(y) = exAE_M n K` the library's limit moments;
* `p2E_psiTrunc_zero_field`: the library's truncated pressure `exAP_psiSeries N K 0` is the
  paper's `ψ^{[N]}(y, 0)` of (eq:truncated-pressure);
* `p2E_finiteerror`: the equality and the lower bound of (eq:finiteerror) for `2N ≤ L`;
* `p2E_finiteerror_of_bound`: the upper bound of (eq:finiteerror) from any bound on the
  moments; `p2E_finiteerror_of_uniform`: the bound `1/√N` from the bound of lem:uniform
  (which is proved in the next stage and enters here as a hypothesis);
* `p2E_zero_field_interval`, `p2E_zero_field_cauchy`: all cubes of side `L ≥ 2N` have
  zero-field pressures in one interval of width `1/√N`, hence the limit exists (same
  hypothesis); `p2E_zero_field_limit`: the limit exists, unconditionally (library);
* `p2E_resC_eq_trace`, `p2E_resC_deriv_hasSum`, `p2E_series_tendstoUniformlyOn`,
  `p2E_limit_moment_summable`, `p2E_trace_limit_eq`, `p2E_trace_limit`,
  `p2E_trace_limit_real`: the second line of (eq:trace-limit), locally uniformly in the disk
  together with the `w`-derivative;
* `p2E_pressure_differentiableAt`, `p2E_limit_mag_deriv_nonneg`: `∂_h m(y, h) ≥ 0` for the
  limiting magnetization on either side of zero field.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Stabilisation and the truncated pressure -/

/-- **(eq:bulk-moments).** For `K ≥ 0` and `2n ≤ L` (the paper: `L > 2n`),
`m_{V,n}(y) = m_n(y)`, where `m_0 = 1` and `m_n(y) = 2 ξ₀^n B_n(y)` is `exAE_M n K`. -/
theorem p2E_mom_stable (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hL : 2 * n ≤ L) :
    p2E_mom L K n = exAE_M n K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2E_mom_zero, exAP_M_zero]
  · have h1 := exAH_moment_poly L K hK n hn hL
    rw [← p2E_mom_eq_integral, exAE_C_eval n hn] at h1
    rw [exAG_M_eq K n hn, exAE_d, div_pow]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    linarith

/-- **(eq:truncated-pressure).** The library's truncation `exAP_psiSeries N K 0` is the paper's
`ψ^{[N]}(y, 0) = log 2 - (3/4) log y - ½ Σ_{n=1}^N m_n(y)/n`. -/
theorem p2E_psiTrunc_zero_field (N : ℕ) (K : ℝ) :
    exAP_psiSeries N K 0 = Real.log 2 - 3 / 4 * Real.log (exAE_y K) -
      1 / 2 * ∑ n ∈ Finset.range N, exAE_M (n + 1) K / (n + 1) := by
  have h1 : ∀ n ∈ Finset.range N, aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
      (exAE_d K / Real.cosh 0 ^ 2) ^ (n + 1) =
      1 / 2 * (exAE_M (n + 1) K / ((n : ℝ) + 1)) := by
    intro n _
    rw [exAG_M_eq K (n + 1) (by omega), Real.cosh_zero, one_pow, div_one]
    ring
  have h2 := p2E_three_K K
  rw [exAP_psiSeries, Finset.sum_congr rfl h1, ← Finset.mul_sum, Real.cosh_zero, mul_one]
  linarith

/-! ### The truncation error at finite volume -/

/-- **(eq:finiteerror), equality and lower bound.** For `K ≥ 0` and `2N ≤ L` (the paper:
`L > 2N`): `ψ^{[N]}(y, 0) - ψ_V(y, 0) = ½ Σ_{n > N} m_{V,n}(y)/n ≥ 0` (the index `n > N` is
written `n + N + 1`). -/
theorem p2E_finiteerror (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hL : 2 * N ≤ L) :
    HasSum (fun n : ℕ ↦ p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ))
        (2 * (exAP_psiSeries N K 0 - p2E_psi L K 0)) ∧
      0 ≤ exAP_psiSeries N K 0 - p2E_psi L K 0 := by
  have h1 := (hasSum_nat_add_iff' N).2 (p2E_finite_zero_pressure L K hK)
  have h2 : ∑ n ∈ Finset.range N, p2E_mom L K (n + 1) / ((n : ℝ) + 1) =
      ∑ n ∈ Finset.range N, exAE_M (n + 1) K / ((n : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have := Finset.mem_range.1 hn
    rw [p2E_mom_stable L K hK (n + 1) (by omega)]
  have h3 : 2 * (Real.log 2 - 3 / 4 * Real.log (exAE_y K) - p2E_psi L K 0) -
      ∑ n ∈ Finset.range N, p2E_mom L K (n + 1) / ((n : ℝ) + 1) =
      2 * (exAP_psiSeries N K 0 - p2E_psi L K 0) := by
    rw [h2, p2E_psiTrunc_zero_field]
    ring
  rw [h3] at h1
  have h4 : HasSum (fun n : ℕ ↦ p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ))
      (2 * (exAP_psiSeries N K 0 - p2E_psi L K 0)) := by
    have hf : (fun n : ℕ ↦ p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ p2E_mom L K (n + N + 1) / (((n + N : ℕ) : ℝ) + 1) := by
      funext n
      push_cast
      rfl
    rw [hf]
    exact h1
  refine ⟨h4, ?_⟩
  have h5 := h4.nonneg fun n ↦
    div_nonneg (p2E_mom_nonneg L K hK (n + N + 1)) (Nat.cast_nonneg (n + N + 1))
  linarith

/-- **(eq:finiteerror), upper bound from a bound on the moments.** For `K ≥ 0`, `2N ≤ L` and
any sequence `c` with `m_{V,n}(y) ≤ c_n` for `n > N` and `Σ_{n > N} c_n/n < ∞`:
`ψ^{[N]}(y, 0) - ψ_V(y, 0) ≤ ½ Σ_{n > N} c_n/n`. -/
theorem p2E_finiteerror_of_bound (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hL : 2 * N ≤ L) (c : ℕ → ℝ) (hc : ∀ n : ℕ, N < n → p2E_mom L K n ≤ c n)
    (hs : Summable fun n : ℕ ↦ c (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) :
    exAP_psiSeries N K 0 - p2E_psi L K 0 ≤
      1 / 2 * ∑' n : ℕ, c (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) := by
  have h1 := hasSum_le (fun n : ℕ ↦ div_le_div_of_nonneg_right (hc (n + N + 1) (by omega))
    (Nat.cast_nonneg (n + N + 1))) (p2E_finiteerror L K hK N hL).1 hs.hasSum
  linarith

/-- **(eq:finiteerror), given lem:uniform.** For `K ≥ 0`, `N ≥ 1` and `2N ≤ L`: if
`m_{V,n}(y) ≤ 1/√(n+1)` for all `n > N` (the bound (eq:moment-bound) of lem:uniform, proved in
the next stage from `p2E_res_le`), then `0 ≤ ψ^{[N]}(y, 0) - ψ_V(y, 0) ≤ 1/√N`. -/
theorem p2E_finiteerror_of_uniform (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hN : 1 ≤ N) (hL : 2 * N ≤ L)
    (hunif : ∀ n : ℕ, N < n → p2E_mom L K n ≤ 1 / Real.sqrt (n + 1)) :
    0 ≤ exAP_psiSeries N K 0 - p2E_psi L K 0 ∧
      exAP_psiSeries N K 0 - p2E_psi L K 0 ≤ 1 / Real.sqrt N := by
  refine ⟨(p2E_finiteerror L K hK N hL).2, ?_⟩
  have hterm : ∀ n : ℕ, 1 / Real.sqrt ((n + N + 1 : ℕ) : ℝ) / ((n + N + 1 : ℕ) : ℝ) =
      ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    generalize ((n + N + 1 : ℕ) : ℝ) = x at hpos ⊢
    rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, div_div, one_div]
  have hs : Summable fun n : ℕ ↦
      1 / Real.sqrt ((n + N + 1 : ℕ) : ℝ) / ((n + N + 1 : ℕ) : ℝ) := by
    simp only [hterm]
    exact (summable_nat_add_iff (N + 1)).2 (Real.summable_nat_rpow.2 (by norm_num))
  have h1 := p2E_finiteerror_of_bound L K hK N hL (fun n ↦ 1 / Real.sqrt (n : ℝ))
    (fun n hn ↦ (hunif n hn).trans ?_) hs
  · simp only [hterm] at h1
    have h2 := exAB_tail_le N hN
    have h3 : 2 / Real.sqrt N = 2 * (1 / Real.sqrt N) := by ring
    linarith
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hn0) (Real.sqrt_le_sqrt (by linarith))

/-- **All periodic cubes of side `L ≥ 2N` have zero-field pressures in the same interval of
width `1/√N`** (`05`, lines 384-385), given the bound of lem:uniform for the two cubes. -/
theorem p2E_zero_field_interval (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (L L' : ℕ) [NeZero L] [NeZero L'] (hL : 2 * N ≤ L) (hL' : 2 * N ≤ L')
    (hunif : ∀ n : ℕ, N < n → p2E_mom L K n ≤ 1 / Real.sqrt (n + 1))
    (hunif' : ∀ n : ℕ, N < n → p2E_mom L' K n ≤ 1 / Real.sqrt (n + 1)) :
    |p2E_psi L K 0 - p2E_psi L' K 0| ≤ 1 / Real.sqrt N := by
  obtain ⟨h1, h2⟩ := p2E_finiteerror_of_uniform L K hK N hN hL hunif
  obtain ⟨h3, h4⟩ := p2E_finiteerror_of_uniform L' K hK N hN hL' hunif'
  rw [abs_le]
  constructor <;> linarith

/-- **Existence of the zero-field limit along periodic cubes** (`05`, lines 385-386), by the
paper's argument, given the bound of lem:uniform for every cube of side `L ≥ 3`: the sequence
`ψ_{L³}(y, 0)` is a Cauchy sequence, hence converges. (`p2E_zero_field_limit` is the
unconditional statement.) -/
theorem p2E_zero_field_cauchy (K : ℝ) (hK : 0 ≤ K)
    (hunif : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : ℕ, 1 ≤ n →
      p2E_mom L K n ≤ 1 / Real.sqrt (n + 1)) :
    CauchySeq (fun L : ℕ ↦ p2E_psi (L + 1) K 0) ∧
      ∃ l : ℝ, Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) K 0) atTop (𝓝 l) := by
  have hc : CauchySeq fun L : ℕ ↦ p2E_psi (L + 1) K 0 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    obtain ⟨N, hN, hN2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop 2)).exists
    refine ⟨2 * N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (p2E_zero_field_interval K hK N (by omega) (m + 1) (n + 1) (by omega) (by omega)
      (fun k hk ↦ hunif (m + 1) (by omega) k (by omega))
      fun k hk ↦ hunif (n + 1) (by omega) k (by omega)).trans_lt hN
  exact ⟨hc, cauchySeq_tendsto_of_complete hc⟩

/-- **The zero-field limit along periodic cubes exists** (`05`, lines 385-386),
unconditionally and for every real `K`: the zero-field pressures of the periodic cubes converge
to the bulk pressure of the library (`exAH_torus_field_pressure` at `h = 0`). -/
theorem p2E_zero_field_limit (K : ℝ) :
    Tendsto (fun L : ℕ ↦ p2E_psi (L + 1) K 0) atTop (𝓝 (pressure (fun _ ↦ K) 0)) := by
  exact exAH_torus_field_pressure K 0

/-! ### The limit of the traces -/

/-- The resolvent at a complex `w` is the trace `𝒯_V(ξ, y) = V⁻¹ Σ_j (1 - ξ α_j)⁻¹` at the
complex point `ξ = ξ₀ w`, for `K ≠ 0`. -/
theorem p2E_resC_eq_trace (L : ℕ) [NeZero L] (K : ℝ) (hK : K ≠ 0) (w : ℂ) :
    p2E_resC L K w = ((exAH_zeros L K).map fun ζ ↦
      (1 - (exAE_d K : ℂ) * w * (p2E_alpha K ζ : ℂ))⁻¹).sum / (L : ℂ) ^ 3 := by
  rw [p2E_resC]
  congr 2
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  rw [← p2E_d_mul_alpha K hK ζ]
  push_cast
  congr 2
  ring

/-- **Uniform convergence of power series with eventually constant coefficients** (the
dominated-tail argument of `06`, lines 351-360). If `‖c_{j,n}‖ r^n ≤ u_n` and
`‖b_n‖ r^n ≤ u_n` with `Σ u_n < ∞`, and for each `n` one has `c_{j,n} = b_n` for all large `j`,
then `Σ_n c_{j,n} w^n → Σ_n b_n w^n` uniformly on `|w| ≤ r`. -/
theorem p2E_series_tendstoUniformlyOn (c : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (u : ℕ → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hu : Summable u) (hc : ∀ j n, ‖c j n‖ * r ^ n ≤ u n)
    (hb : ∀ n, ‖b n‖ * r ^ n ≤ u n) (hev : ∀ n, ∀ᶠ j in atTop, c j n = b n) :
    TendstoUniformlyOn (fun (j : ℕ) (w : ℂ) ↦ ∑' n : ℕ, c j n * w ^ n)
      (fun w : ℂ ↦ ∑' n : ℕ, b n * w ^ n) atTop (Metric.closedBall 0 r) := by
  have hterm : ∀ (a : ℂ) (n : ℕ) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) r →
      ‖a * w ^ n‖ ≤ ‖a‖ * r ^ n := by
    intro a n w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw n) (norm_nonneg a)
  have hdle : ∀ j n, ‖b n - c j n‖ * r ^ n ≤ 2 * u n := by
    intro j n
    have h1 := mul_le_mul_of_nonneg_right (norm_sub_le (b n) (c j n)) (pow_nonneg hr0 n)
    have h2 := hc j n
    have h3 := hb n
    rw [add_mul] at h1
    linarith
  have hds : ∀ j, Summable fun n ↦ ‖b n - c j n‖ * r ^ n := fun j ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) (hdle j)
      (hu.mul_left 2)
  have hlim : Tendsto (fun j ↦ ∑' n : ℕ, ‖b n - c j n‖ * r ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun j n ↦ ‖b n - c j n‖ * r ^ n) (g := fun _ : ℕ ↦ (0 : ℝ)) (hu.mul_left 2)
      (fun n ↦ tendsto_const_nhds.congr' ((hev n).mono fun j hj ↦ by simp [hj]))
      (Eventually.of_forall fun j n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))]
        exact hdle j n)
    rwa [tsum_zero] at h1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj w hw
  have hsb : Summable fun n ↦ b n * w ^ n :=
    Summable.of_norm_bounded hu fun n ↦ (hterm (b n) n w hw).trans (hb n)
  have hsc : Summable fun n ↦ c j n * w ^ n :=
    Summable.of_norm_bounded hu fun n ↦ (hterm (c j n) n w hw).trans (hc j n)
  rw [dist_eq_norm, ← hsb.tsum_sub hsc]
  refine lt_of_le_of_lt ?_ hj
  refine tsum_of_norm_bounded (hds j).hasSum fun n ↦ ?_
  rw [← sub_mul]
  exact hterm (b n - c j n) n w hw

/-- The `w`-derivative of the resolvent as a power series: for `K ≥ 0` and complex `|w| < 1`,
`∂_w (V⁻¹ Σ_j (1 - w λ_j)⁻¹) = Σ_{n ≥ 1} n m_{V,n}(y) w^{n-1}`. -/
theorem p2E_resC_deriv_hasSum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (p2E_mom L K (n + 1) : ℂ) * w ^ n)
      (deriv (p2E_resC L K) w) := by
  have hne := p2E_no_pole L K hK w hw.le
  have h1 : ∀ ζ ∈ exAH_zeros L K, HasDerivAt (fun x : ℂ ↦ (1 - x * (exAH_fold ζ : ℂ))⁻¹)
      ((exAH_fold ζ : ℂ) / (1 - w * (exAH_fold ζ : ℂ)) ^ 2) w := by
    intro ζ hζ
    have h2 : HasDerivAt (fun x : ℂ ↦ 1 - x * (exAH_fold ζ : ℂ)) (-(exAH_fold ζ : ℂ)) w := by
      simpa using ((hasDerivAt_id' w).mul_const (exAH_fold ζ : ℂ)).const_sub 1
    refine (h2.fun_inv (hne ζ hζ)).congr_deriv ?_
    rw [neg_neg]
  have hd : HasDerivAt (p2E_resC L K) (((exAH_zeros L K).map fun ζ ↦
      (exAH_fold ζ : ℂ) / (1 - w * (exAH_fold ζ : ℂ)) ^ 2).sum / (L : ℂ) ^ 3) w :=
    (p2E_ms_hasDerivAt (exAH_zeros L K) (fun ζ (x : ℂ) ↦ (1 - x * (exAH_fold ζ : ℂ))⁻¹)
      (fun ζ ↦ (exAH_fold ζ : ℂ) / (1 - w * (exAH_fold ζ : ℂ)) ^ 2) w h1).div_const _
  rw [hd.deriv]
  have h3 : ∀ ζ ∈ exAH_zeros L K, HasSum
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * w ^ n * (exAH_fold ζ : ℂ) ^ (n + 1))
      ((exAH_fold ζ : ℂ) / (1 - w * (exAH_fold ζ : ℂ)) ^ 2) := by
    intro ζ hζ
    obtain ⟨hl0, hl1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
    have hlt : ‖w * (exAH_fold ζ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      calc ‖w‖ * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw.le hl0
        _ < 1 := by linarith
    have h4 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hlt).mul_left (exAH_fold ζ : ℂ)
    rw [mul_one_div] at h4
    have hf : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * w ^ n * (exAH_fold ζ : ℂ) ^ (n + 1)) =
        fun n : ℕ ↦ (exAH_fold ζ : ℂ) *
          (((n + 1).choose 1 : ℕ) * (w * (exAH_fold ζ : ℂ)) ^ n) := by
      funext n
      rw [Nat.choose_one_right, mul_pow, pow_succ]
      ring
    rw [hf]
    exact h4
  have h5 := (p2E_ms_hasSum (exAH_zeros L K)
    (fun ζ n ↦ ((n + 1 : ℕ) : ℂ) * w ^ n * (exAH_fold ζ : ℂ) ^ (n + 1))
    (fun ζ ↦ (exAH_fold ζ : ℂ) / (1 - w * (exAH_fold ζ : ℂ)) ^ 2) h3).div_const ((L : ℂ) ^ 3)
  have hterm : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (p2E_mom L K (n + 1) : ℂ) * w ^ n) =
      fun n : ℕ ↦ ((exAH_zeros L K).map fun ζ ↦
        ((n + 1 : ℕ) : ℂ) * w ^ n * (exAH_fold ζ : ℂ) ^ (n + 1)).sum / (L : ℂ) ^ 3 := by
    funext n
    rw [Multiset.sum_map_mul_left, p2E_mom_ofReal]
    ring
  rw [hterm]
  exact h5

/-- For `K ≥ 0` and complex `|w| < 1` the limit series `Σ_n m_n(y) w^n` converges
absolutely. -/
theorem p2E_limit_moment_summable (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ ‖(exAE_M n K : ℂ) * w ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg w) hw)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (exAP_M_nonneg K hK n)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) n) (exAP_M_le_one K hK n)

/-- **The limit function of (eq:trace-limit).** For `K ≥ 0` and complex `|w| < 1`:
`Σ_{n ≥ 0} m_n(y) w^n = 1 + Σ_{n ≥ 1} m_n(y) w^n = 1 + 2 ℬ(ξ₀ w, y)`, where
`ℬ(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n`. -/
theorem p2E_trace_limit_eq (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ < 1) :
    ∑' n : ℕ, (exAE_M n K : ℂ) * w ^ n = 1 + ∑' n : ℕ, (exAE_M (n + 1) K : ℂ) * w ^ (n + 1) ∧
      ∑' n : ℕ, (exAE_M n K : ℂ) * w ^ n =
        1 + 2 * ∑' n : ℕ, ((aeval (exAE_y K) (exAE_B (n + 1)) : ℝ) : ℂ) *
          ((exAE_d K : ℂ) * w) ^ (n + 1) := by
  have h1 : ∑' n : ℕ, (exAE_M n K : ℂ) * w ^ n =
      1 + ∑' n : ℕ, (exAE_M (n + 1) K : ℂ) * w ^ (n + 1) := by
    rw [(p2E_limit_moment_summable K hK w hw).of_norm.tsum_eq_zero_add, exAP_M_zero]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [exAG_M_eq K (n + 1) (by omega), mul_pow]
  push_cast
  ring

/-- **(eq:trace-limit), second line** (`06`, lines 351-360). For `K ≥ 0`, along every sequence
of sides `ℓ_j → ∞` and for every `r < 1`, the traces `w ↦ V⁻¹ Σ_j (1 - w λ_j)⁻¹`
(`= 𝒯_V(ξ₀ w, y)` for `0 < y < 1`) converge uniformly on the closed disk `|w| ≤ r` to
`1 + Σ_{n ≥ 1} m_n(y) w^n = Σ_{n ≥ 0} m_n(y) w^n`, and their `w`-derivatives converge
uniformly there to the termwise derivative `Σ_{n ≥ 1} n m_n(y) w^{n-1}`. -/
theorem p2E_trace_limit (K : ℝ) (hK : 0 ≤ K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) (r : ℝ) (hr : r < 1) :
    TendstoUniformlyOn (fun (j : ℕ) (w : ℂ) ↦ p2E_resC (ℓ j) K w)
        (fun w : ℂ ↦ ∑' n : ℕ, (exAE_M n K : ℂ) * w ^ n) atTop (Metric.closedBall 0 r) ∧
      TendstoUniformlyOn (fun (j : ℕ) (w : ℂ) ↦ deriv (p2E_resC (ℓ j) K) w)
        (fun w : ℂ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (exAE_M (n + 1) K : ℂ) * w ^ n) atTop
        (Metric.closedBall 0 r) := by
  rcases lt_or_ge r 0 with hneg | hr0
  · rw [Metric.closedBall_eq_empty.2 hneg]
    exact ⟨tendstoUniformlyOn_empty, tendstoUniformlyOn_empty⟩
  have hball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖w‖ < 1 := fun w hw ↦
    (mem_closedBall_zero_iff.1 hw).trans_lt hr
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hmom : ∀ (j n : ℕ), ‖(p2E_mom (ℓ j) K n : ℂ)‖ ≤ 1 := fun j n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p2E_mom_nonneg (ℓ j) K hK n)]
    exact p2E_mom_le_one (ℓ j) K hK n
  have hM : ∀ n : ℕ, ‖(exAE_M n K : ℂ)‖ ≤ 1 := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (exAP_M_nonneg K hK n)]
    exact exAP_M_le_one K hK n
  have hev : ∀ n : ℕ, ∀ᶠ j in atTop, p2E_mom (ℓ j) K n = exAE_M n K := fun n ↦
    (hℓ.eventually_ge_atTop (2 * n)).mono fun j hj ↦ p2E_mom_stable (ℓ j) K hK n hj
  constructor
  · have h1 := p2E_series_tendstoUniformlyOn (fun j n ↦ (p2E_mom (ℓ j) K n : ℂ))
      (fun n ↦ (exAE_M n K : ℂ)) (fun n ↦ r ^ n) r hr0 (summable_geometric_of_lt_one hr0 hr)
      (fun j n ↦ mul_le_of_le_one_left (pow_nonneg hr0 n) (hmom j n))
      (fun n ↦ mul_le_of_le_one_left (pow_nonneg hr0 n) (hM n))
      fun n ↦ (hev n).mono fun j hj ↦ by rw [hj]
    refine h1.congr (Eventually.of_forall fun j w hw ↦ ?_)
    exact (p2E_resC_hasSum (ℓ j) K hK w (hball w hw).le).tsum_eq
  · have hu : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n := by
      have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnr).summable
      simpa only [Nat.choose_one_right] using h2
    have hbd : ∀ (a : ℂ) (n : ℕ), ‖a‖ ≤ 1 →
        ‖((n + 1 : ℕ) : ℂ) * a‖ * r ^ n ≤ ((n + 1 : ℕ) : ℝ) * r ^ n := by
      intro a n ha
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ha
    have h1 := p2E_series_tendstoUniformlyOn
      (fun j n ↦ ((n + 1 : ℕ) : ℂ) * (p2E_mom (ℓ j) K (n + 1) : ℂ))
      (fun n ↦ ((n + 1 : ℕ) : ℂ) * (exAE_M (n + 1) K : ℂ))
      (fun n ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) r hr0 hu
      (fun j n ↦ hbd _ n (hmom j (n + 1))) (fun n ↦ hbd _ n (hM (n + 1)))
      fun n ↦ (hev (n + 1)).mono fun j hj ↦ by rw [hj]
    refine h1.congr (Eventually.of_forall fun j w hw ↦ ?_)
    exact (p2E_resC_deriv_hasSum (ℓ j) K hK w (hball w hw)).tsum_eq

/-- **(eq:trace-limit), second line, at a real point.** For `K > 0`, `|w| < 1` and every
sequence of sides `ℓ_j → ∞`: `lim 𝒯_V(ξ₀ w, y) = 1 + Σ_{n ≥ 1} m_n(y) w^n = 1 + 2 ℬ(ξ₀ w, y)`,
with `ℬ(ξ, y) = exAG_AisoB y ξ` of the library. -/
theorem p2E_trace_limit_real (K : ℝ) (hK : 0 < K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) (w : ℝ) (hw : |w| < 1) :
    Tendsto (fun j : ℕ ↦ p2E_trace (ℓ j) K (exAE_d K * w)) atTop
        (𝓝 (1 + ∑' n : ℕ, exAE_M (n + 1) K * w ^ (n + 1))) ∧
      1 + ∑' n : ℕ, exAE_M (n + 1) K * w ^ (n + 1) =
        1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K * w) := by
  have hM : ∀ n : ℕ, ‖exAE_M n K * w ^ n‖ ≤ |w| ^ n := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (exAP_M_nonneg K hK.le n)]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg w) n) (exAP_M_le_one K hK.le n)
  have hgeo : Summable fun n : ℕ ↦ |w| ^ n := summable_geometric_of_lt_one (abs_nonneg w) hw
  have hs : Summable fun n : ℕ ↦ exAE_M n K * w ^ n :=
    Summable.of_norm_bounded hgeo hM
  have hsum : ∑' n : ℕ, exAE_M n K * w ^ n = 1 + ∑' n : ℕ, exAE_M (n + 1) K * w ^ (n + 1) := by
    rw [hs.tsum_eq_zero_add, exAP_M_zero, pow_zero, mul_one]
  constructor
  · rw [← hsum]
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun j n ↦ p2E_mom (ℓ j) K n * w ^ n) (g := fun n ↦ exAE_M n K * w ^ n) hgeo
      (fun n ↦ tendsto_const_nhds.congr' ((hℓ.eventually_ge_atTop (2 * n)).mono fun j hj ↦ by
        dsimp only
        rw [p2E_mom_stable (ℓ j) K hK.le n hj]))
      (Eventually.of_forall fun j n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (p2E_mom_nonneg (ℓ j) K hK.le n)]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg w) n)
          (p2E_mom_le_one (ℓ j) K hK.le n))
    refine h1.congr fun j ↦ ?_
    rw [p2E_trace_eq_res (ℓ j) K hK.ne' w]
    exact (p2E_res_hasSum (ℓ j) K hK.le w hw.le).tsum_eq
  · rw [exAG_AisoB, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [exAG_M_eq K (n + 1) (by omega), mul_pow]
    ring

/-! ### The sign of the susceptibility in the limit -/

/-- The bulk pressure is differentiable at every field `h ≠ 0`, for `K ≥ 0` (library:
`exAG_mag_hasDerivAt` for `h > 0`; the pressure is even in `h`). -/
theorem p2E_pressure_differentiableAt (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : h ≠ 0) :
    DifferentiableAt ℝ (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') h := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have h1 := (exAG_mag_hasDerivAt K hK (-h) (by linarith)).differentiableAt
    have h2 : (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') =
        (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') ∘ Neg.neg :=
      funext fun h' ↦ (pressure_neg_field (fun _ ↦ K) h').symm
    rw [h2]
    exact h1.comp h differentiable_neg.differentiableAt
  · exact (exAG_mag_hasDerivAt K hK h hpos).differentiableAt

/-- **"Hence `∂_h m ≥ 0` on either side of zero field"** (`06`, lines 389-390), for the limiting
magnetization `m(y, h) = ∂_h ψ_{3D}(y, h)`: for `K ≥ 0` and `h ≠ 0`, `∂_h m(y, h) ≥ 0`, and `m`
is nondecreasing on `(-∞, 0)` and on `(0, ∞)`. (The finite-volume statement is
`p2E_mag_monotone`.) -/
theorem p2E_limit_mag_deriv_nonneg (K : ℝ) (hK : 0 ≤ K) :
    MonotoneOn (deriv fun h' : ℝ ↦ pressure (fun _ ↦ K) h') (Set.Iio 0) ∧
      MonotoneOn (deriv fun h' : ℝ ↦ pressure (fun _ ↦ K) h') (Set.Ioi 0) ∧
      ∀ h : ℝ, h ≠ 0 → 0 ≤ deriv (deriv fun h' : ℝ ↦ pressure (fun _ ↦ K) h') h := by
  have h1 : MonotoneOn (deriv fun h' : ℝ ↦ pressure (fun _ ↦ K) h') (Set.Iio 0) :=
    ((exAG_pressure_convex K).subset (Set.subset_univ _) (convex_Iio 0)).monotoneOn_deriv
      fun x hx ↦ p2E_pressure_differentiableAt K hK x (Set.mem_Iio.1 hx).ne
  have h2 : MonotoneOn (deriv fun h' : ℝ ↦ pressure (fun _ ↦ K) h') (Set.Ioi 0) :=
    ((exAG_pressure_convex K).subset (Set.subset_univ _) (convex_Ioi 0)).monotoneOn_deriv
      fun x hx ↦ p2E_pressure_differentiableAt K hK x (Set.mem_Ioi.1 hx).ne'
  refine ⟨h1, h2, fun h hh ↦ ?_⟩
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · rw [← derivWithin_of_mem_nhds (Iio_mem_nhds hneg)]
    exact h1.derivWithin_nonneg
  · rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hpos)]
    exact h2.derivWithin_nonneg

end

end Ising3D
