import Ising.Shared.Anisotropic.Domain.DomainSeries
import Ising.Shared.Pressure.Convergence.AnisoPressureSeries

/-!
# Lemma `aniso:analytic`: convergence along cubic boxes and the physical pressure

Combined manuscript, appendix "A common high-temperature domain".

* Along cubic boxes `B_L = [0, L)³` the normalised logarithms `L^{-3} log Z_{B_L}^{HT}(x)`
  converge uniformly on the closed polydisc `|x_a| ≤ 11/100` to `f(x₁², x₂², x₃²)`
  (`combD_box_tendstoUniformlyOn`). Instead of the normal-family argument of the manuscript we
  use dominated convergence (Tannery's theorem) for the coefficients: they converge
  (`tendsto_coeff_logSeries_box_div`) and are dominated by `6 (3025/3136)^{|m|}` on the
  polydisc, uniformly in `L` (zero-freeness on `|q| ≤ (14/125)²`).
* For real couplings with `tanh² K_a ≤ 121/10000` the physical pressure is
  `ln 2 - ½ Σ ln(1 - t_a) + f(t)` (`combD_pressure_eq`), by the argument of
  `pressure_eq_elementary_add_series_aniso` run on the new zero-free polydisc.
-/

open Filter Topology

namespace Ising3D

/-! ### Uniform convergence along cubic boxes -/

/-- Cubic boxes exhaust the lattice: `L ↦ (L, L, L)` tends to infinity. -/
theorem combD_tendsto_cube : Tendsto (fun L : ℕ ↦ fun _ : Fin 3 ↦ L) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨∑ i, b i, fun _L hL i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hL⟩

/-- The normalised coefficients converge along cubic boxes. -/
theorem combD_tendsto_coeff_cube (m : Fin 3 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff m (logSeries (bonds (box fun _ ↦ L))) : ℚ) : ℝ) /
      (L : ℝ) ^ 3) atTop (𝓝 ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)) := by
  have h := (Rat.continuous_coe_real.tendsto _).comp
    ((tendsto_coeff_logSeries_box_div m).comp combD_tendsto_cube)
  refine h.congr fun L ↦ ?_
  simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast]
  push_cast
  ring

/-- `|[q^m] log Z_{B_L}| / L³ · R^{|m|} ≤ 3` for `L ≥ 1`, `R = (14/125)²`. -/
theorem combD_abs_coeff_cube_le (L : ℕ) (hL : 1 ≤ L) (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m (logSeries (bonds (box fun _ ↦ L))) : ℚ) : ℝ) / (L : ℝ) ^ 3| *
      ((14 / 125) ^ 2) ^ m.degree ≤ 3 := by
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hN, div_mul_eq_mul_div, div_le_iff₀ hN]
  calc _ ≤ ((bonds (box fun _ ↦ L)).card : ℝ) := combD_abs_coeff_logSeries_le _ m
    _ ≤ 3 * ((L * L * L : ℕ) : ℝ) := by exact_mod_cast card_bonds_box_le_three_mul _
    _ = 3 * (L : ℝ) ^ 3 := by push_cast; ring

/-- The `x`-series of `log Z_{B_L}` divided by `L³` is the `x²`-series of the normalised
coefficients. -/
theorem combD_box_series_eq (L : ℕ) (x : Fin 3 → ℂ) :
    (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog (box fun _ ↦ L)) : ℚ) : ℂ) *
        ∏ i, x i ^ m i) / ((L : ℂ) ^ 3) =
      ∑' m : Fin 3 →₀ ℕ, ((((MvPowerSeries.coeff m (logSeries (bonds (box fun _ ↦ L))) : ℚ) :
        ℝ) / (L : ℝ) ^ 3 : ℝ) : ℂ) * ∏ i, (x i ^ 2) ^ m i := by
  rw [combD_tsum_htLog_eq, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  push_cast
  ring

/-- **Uniform convergence along cubic boxes** on the closed polydisc `|x_a| ≤ 11/100`. -/
theorem combD_box_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun (L : ℕ) (x : Fin 3 → ℂ) ↦ (∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m (htLog (box fun _ ↦ L)) : ℚ) : ℂ) * ∏ i, x i ^ m i) /
          ((L : ℂ) ^ 3))
      (fun x ↦ ∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (x i ^ 2) ^ m i)
      atTop {x | ∀ a, ‖x a‖ ≤ 11 / 100} := by
  set α : ℕ → (Fin 3 →₀ ℕ) → ℝ := fun L m ↦
    ((MvPowerSeries.coeff m (logSeries (bonds (box fun _ ↦ L))) : ℚ) : ℝ) / (L : ℝ) ^ 3
    with hα
  set β : (Fin 3 →₀ ℕ) → ℝ := fun m ↦ ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) with hβ
  set θ : ℝ := 3025 / 3136 with hθ
  set ε : ℝ := 121 / 10000 with hε
  have hεθ : ε = θ * (14 / 125) ^ 2 := by rw [hε, hθ]; norm_num
  have hθ0 : 0 ≤ θ := by rw [hθ]; norm_num
  have hgeom : Summable fun m : Fin 3 →₀ ℕ ↦ 6 * θ ^ m.degree :=
    (summable_pow_degree θ hθ0 (by rw [hθ]; norm_num)).mul_left 6
  -- the termwise bound for `L ≥ 1`
  have hdom : ∀ L : ℕ, 1 ≤ L → ∀ m : Fin 3 →₀ ℕ, |β m - α L m| * ε ^ m.degree ≤
      6 * θ ^ m.degree := by
    intro L hL m
    have h1 := combD_abs_coeff_htFreeEnergy_le m
    have h2 := combD_abs_coeff_cube_le L hL m
    rw [hεθ, mul_pow]
    calc |β m - α L m| * (θ ^ m.degree * ((14 / 125) ^ 2) ^ m.degree)
        ≤ (|β m| + |α L m|) * (θ ^ m.degree * ((14 / 125) ^ 2) ^ m.degree) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ = (|β m| * ((14 / 125) ^ 2) ^ m.degree + |α L m| * ((14 / 125) ^ 2) ^ m.degree) *
            θ ^ m.degree := by ring
      _ ≤ (3 + 3) * θ ^ m.degree := by gcongr
      _ = 6 * θ ^ m.degree := by norm_num
  -- the uniform error tends to zero
  have hδ : Tendsto (fun L : ℕ ↦ ∑' m : Fin 3 →₀ ℕ, |β m - α L m| * ε ^ m.degree) atTop
      (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (L : ℕ) (m : Fin 3 →₀ ℕ) ↦ |β m - α L m| * ε ^ m.degree)
      (g := fun _ ↦ 0) hgeom (fun m ↦ ?_) ?_
    · simpa using h
    · have h3 : Tendsto (fun L ↦ |β m - α L m|) atTop (𝓝 |β m - β m|) :=
        ((tendsto_const_nhds.sub (combD_tendsto_coeff_cube m)).abs)
      rw [sub_self, abs_zero] at h3
      simpa using h3.mul_const (ε ^ m.degree)
    · filter_upwards [eventually_ge_atTop 1] with L hL m
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hdom L hL m
  -- the pointwise estimate
  have hest : ∀ L : ℕ, 1 ≤ L → ∀ x : Fin 3 → ℂ, (∀ a, ‖x a‖ ≤ 11 / 100) →
      dist (∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (x i ^ 2) ^ m i)
      ((∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m (htLog (box fun _ ↦ L)) : ℚ) : ℂ) *
        ∏ i, x i ^ m i) / ((L : ℂ) ^ 3)) ≤
        ∑' m : Fin 3 →₀ ℕ, |β m - α L m| * ε ^ m.degree := by
    intro L hL x hx
    have hq : ∀ d, ‖x d ^ 2‖ ≤ ε := by
      intro d
      rw [norm_pow, hε]
      have h := hx d
      have h0 := norm_nonneg (x d)
      nlinarith
    have hpow : ∀ m : Fin 3 →₀ ℕ, ∏ i, (‖x i‖ ^ 2) ^ m i ≤ ε ^ m.degree := fun m ↦ by
      simpa only [norm_pow] using combD_prod_norm_pow_le (fun i ↦ x i ^ 2) ε hq m
    have hs1 := combD_summable_norm_htFreeEnergy (fun i ↦ x i ^ 2) hq
    have hs2 : Summable fun m : Fin 3 →₀ ℕ ↦
        ‖((α L m : ℝ) : ℂ) * ∏ i, (x i ^ 2) ^ m i‖ := by
      refine ((summable_pow_degree θ hθ0 (by rw [hθ]; norm_num)).mul_left 3).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have h2 := combD_abs_coeff_cube_le L hL m
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
      simp only [norm_pow]
      calc |α L m| * ∏ i, (‖x i‖ ^ 2) ^ m i ≤ |α L m| * ε ^ m.degree :=
            mul_le_mul_of_nonneg_left (hpow m) (abs_nonneg _)
        _ = (|α L m| * ((14 / 125) ^ 2) ^ m.degree) * θ ^ m.degree := by
            rw [hεθ, mul_pow]
            ring
        _ ≤ 3 * θ ^ m.degree := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hmaj : Summable fun m : Fin 3 →₀ ℕ ↦ |β m - α L m| * ε ^ m.degree :=
      hgeom.of_nonneg_of_le (fun _ ↦ by positivity) (hdom L hL)
    rw [combD_box_series_eq, dist_eq_norm, ← hs1.of_norm.tsum_sub hs2.of_norm]
    refine (norm_tsum_le_tsum_norm ((hs1.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ norm_sub_le _ _)).trans (Summable.tsum_le_tsum (fun m ↦ ?_)
      ((hs1.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ norm_sub_le _ _) hmaj)
    rw [← sub_mul, norm_mul, norm_prod]
    have hc : ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) - ((α L m : ℝ) : ℂ) =
        ((β m - α L m : ℝ) : ℂ) := by
      rw [hβ]
      push_cast
      ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [norm_pow] using hpow m) (abs_nonneg _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hδ).2 e he] with L hL hLe x hx
  exact (hest L hL x hx).trans_lt hLe

/-! ### The physical pressure -/

/-- **The physical pressure on a zero-free polydisc.** If the even-subgraph polynomials of all
regions have no zeros on the closed polydisc of polyradius `ρ` and `tanh² K_d ≤ θ ρ_d` with
`θ < 1`, the pressure is `ln 2 - ½ Σ ln(1 - t_i) + f(t)`, `t_i = tanh² K_i`. (The argument of
`pressure_eq_elementary_add_series_aniso`, with the zero-free polydisc as a parameter.) -/
theorem combD_pressure_eq_of_zeroFree (ρ : Fin 3 → ℝ) (hρpos : ∀ d, 0 < ρ d)
    (hzf : ∀ (Λ : Finset Site) (z : Fin 3 → ℂ), (∀ d, ‖z d‖ ≤ ρ d) →
      MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (K : Fin 3 → ℝ)
    (hK : ∀ d, Real.tanh (K d) ^ 2 ≤ θ * ρ d) :
    pressure K 0 = Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
        ∏ i, (Real.tanh (K i) ^ 2) ^ m i := by
  obtain ⟨t, ht_def⟩ : ∃ t : Fin 3 → ℝ, t = fun d ↦ Real.tanh (K d) ^ 2 := ⟨_, rfl⟩
  have ht0 : ∀ d, 0 ≤ t d := fun d ↦ by rw [ht_def]; exact sq_nonneg _
  have hle : ∀ d, t d ≤ θ * ρ d := fun d ↦ by rw [ht_def]; exact hK d
  have hlog : ∀ L : Fin 3 → ℕ, Real.log (partitionFn (box L) K 0) =
      ((L 0 * L 1 * L 2 : ℕ) : ℝ) * Real.log 2 +
        ∑ d, ((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) * Real.log (Real.cosh (K d)) +
        ∑' m : Fin 3 →₀ ℕ,
          ((MvPowerSeries.coeff m (logSeries (bonds (box L))) : ℚ) : ℝ) * ∏ d, t d ^ m d := by
    intro L
    have hP : MvPolynomial.aeval t (halfPoly (bonds (box L))) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_aeval_halfPoly (bonds (box L)) t ht0)).ne'
    have hC : ∏ d, Real.cosh (K d) ^ (∏ i, (L i - if i = d then 1 else 0)) ≠ 0 := by
      positivity
    rw [partitionFn_eq_halfPoly, ← ht_def, prod_cosh_bonds_box,
      Real.log_mul (mul_ne_zero (by positivity) hC) hP, Real.log_mul (by positivity) hC,
      Real.log_prod (fun d _ ↦ by positivity),
      (hasSum_log_halfPoly _ ρ hρpos (hzf _) θ hθ0 hθ1 t ht0 hle).tsum_eq]
    simp only [Real.log_pow, card_box]
  have hdom : ∀ (L : Fin 3 → ℕ) (m : Fin 3 →₀ ℕ),
      ‖((MvPowerSeries.coeff m (logSeries (bonds (box L))) : ℚ) : ℝ) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * ∏ d, t d ^ m d‖ ≤ 3 * θ ^ m.degree := by
    intro L m
    have hc := abs_coeff_logSeries_mul_prod_le (bonds (box L)) ρ hρpos (hzf _) θ hθ0 t ht0 hle m
    have hb : ((bonds (box L)).card : ℝ) ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
      exact_mod_cast card_bonds_box_le_three_mul L
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, abs_div, Nat.abs_cast]
    rcases (Nat.cast_nonneg (α := ℝ) (L 0 * L 1 * L 2)).eq_or_lt with hN | hN
    · rw [← hN, div_zero]
      positivity
    · rw [div_le_iff₀ hN]
      calc _ ≤ _ := hc
        _ ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) * θ ^ m.degree :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg hθ0 _)
        _ = _ := by ring
  have hsum : Summable fun m : Fin 3 →₀ ℕ ↦ 3 * θ ^ m.degree :=
    (summable_pow_degree θ hθ0 hθ1).mul_left 3
  have hlim : ∀ m : Fin 3 →₀ ℕ, Tendsto (fun L : Fin 3 → ℕ ↦
      ((MvPowerSeries.coeff m (logSeries (bonds (box L))) : ℚ) : ℝ) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * ∏ d, t d ^ m d) atTop
      (𝓝 (((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) * ∏ d, t d ^ m d)) := fun m ↦
    (((Rat.continuous_coe_real.tendsto _).comp (tendsto_coeff_logSeries_box_div m)).congr
      fun L ↦ by simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast]).mul_const _
  have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hsum hlim
    (Eventually.of_forall hdom)
  have hd : ∀ d : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
      ((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    intro d
    have h : ∀ i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
        ((L i - if i = d then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) atTop (𝓝 1) :=
      fun i ↦ (tendsto_natSub_div_self_real _).comp
        (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL i⟩)
    have h3 := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ ↦ h i
    rw [Finset.prod_const_one] at h3
    refine h3.congr fun L ↦ ?_
    rw [← card_box L, card_box_eq_prod, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  have h1 : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ d,
      ((∏ i, (L i - if i = d then 1 else 0) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) *
        Real.log (Real.cosh (K d))) atTop (𝓝 (∑ d, 1 * Real.log (Real.cosh (K d)))) :=
    tendsto_finsetSum _ fun d _ ↦ (hd d).mul_const _
  have hT := ((tendsto_const_nhds (x := Real.log 2)).add h1).add h2
  have hRHS : Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
        ∏ i, (Real.tanh (K i) ^ 2) ^ m i =
      Real.log 2 + ∑ d, 1 * Real.log (Real.cosh (K d)) +
        ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
          ∏ d, t d ^ m d := by
    have hl : ∀ i, Real.log (1 - Real.tanh (K i) ^ 2) = -2 * Real.log (Real.cosh (K i)) :=
      fun i ↦ by linarith [neg_log_one_sub_tanh_sq (K i)]
    simp only [hl, one_mul, ← Finset.mul_sum, ht_def]
    ring
  rw [hRHS]
  unfold pressure
  refine (hT.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
  have hN : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    simp only at h0 h1 h2
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h0 h1) h2
  rw [hlog, add_div, add_div, mul_div_cancel_left₀ _ hN.ne', Finset.sum_div, ← tsum_div_const]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  · congr 1
    ext m
    ring

/-- **The physical pressure on the common domain.** For `tanh² K_a ≤ 121/10000` the pressure
is `ln 2 - ½ Σ ln(1 - t_a) + f(t)`. -/
theorem combD_pressure_eq (K : Fin 3 → ℝ) (hK : ∀ a, Real.tanh (K a) ^ 2 ≤ 121 / 10000) :
    pressure K 0 = Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
        ∏ i, (Real.tanh (K i) ^ 2) ^ m i :=
  combD_pressure_eq_of_zeroFree (fun _ ↦ (14 / 125) ^ 2) (fun _ ↦ by norm_num)
    (fun Λ z hz ↦ combD_halfPoly_ne_zero Λ z hz) (3025 / 3136) (by norm_num) (by norm_num) K
    fun d ↦ (hK d).trans (by norm_num)

end Ising3D
