import Ising.Shared.LowTemperature.Analysis.ZeroFree
import Ising.Shared.LowTemperature.Analysis.LogCoeff
import Ising.Shared.LowTemperature.Analysis.Series
import Ising.Shared.LowTemperature.Expansion.FormalObstruction

/-!
# The low-temperature obstruction, analytic endpoint: the thermodynamic limit
(`LT-ANALYTIC-LIMIT`, `LT-PHYSICAL-NORMALIZATION`)

* The coefficient bound `|[q^a u^b] L^{-3} log Ξ_L| ≤ 3 ρ^{-a-b}` (zero-free polydisc of radius
  `ρ = e^{-24}` plus `LowTAnLogCoeff`) passes to the coefficientwise limit `f`
  (`lowTA_abs_coeff_freeEnergy_le`), so `F = Σ_e [q^e] f · q^e` converges absolutely on the open
  polydisc `|q|, |u| < ρ` and is holomorphic there (`lowTA_DSOn_F`).
* At real `0 < q, u < ρ`, `L^{-3} log Ξ_L(q, u) = Σ_e L^{-3} [q^e] log Ξ_L · q^e` converges to
  `F(q, u)` by dominated convergence with the summable majorant `3 θ^{a + b}`, `θ < 1`
  (`lowTA_tendsto_log_Xi`); with the finite normalisation this is the physical limit
  `L^{-3} log Z_L → K_x + 2 K_⊥ + F(e^{-4K_x}, e^{-4K_⊥})` for `K_x, K_⊥ > 6`
  (`lowTA_pressure_limit`).
-/

open Filter Topology

namespace Ising3D

/-- The radius `ρ = e^{-24}` is positive. -/
theorem lowTA_rho_pos : 0 < lowTA_rho := Real.exp_pos _

/-- The zero-free hypothesis of `LowTAnLogCoeff` at the radius `ρ`. -/
theorem lowTA_zeroFree (L : ℕ) : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ lowTA_rho → ‖z.2‖ ≤ lowTA_rho →
    MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0 :=
  fun z h1 h2 ↦ lowTA_Xi_ne_zero L z h1 h2

/-- The normalised coefficient bound `|[q^e] log Ξ_L| / L³ · ρ^{|e|} ≤ 3`, for every `L`. -/
theorem lowTA_abs_coeff_logXi_div_le (L : ℕ) (e : Fin 2 →₀ ℕ) :
    |(((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ)) : ℝ)| *
      lowTA_rho ^ (e 0 + e 1) ≤ 3 := by
  have h := lowTA_abs_coeff_logXi_le L lowTA_rho_pos (lowTA_zeroFree L) e
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp
  · have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, abs_div, abs_of_pos hL3,
      div_mul_eq_mul_div, div_le_iff₀ hL3]
    linarith

/-- **Coefficient bound for the reduced pressure.** `|[q^a u^b] f| · ρ^{a + b} ≤ 3`. -/
theorem lowTA_abs_coeff_freeEnergy_le (e : Fin 2 →₀ ℕ) :
    |((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ)| * lowTA_rho ^ (e 0 + e 1) ≤ 3 := by
  have hlim := lowT_formal_main.1 e
  have hc : Tendsto (fun L : ℕ ↦
      |(((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ)) : ℝ)| *
        lowTA_rho ^ (e 0 + e 1)) atTop
      (𝓝 (|((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ)| * lowTA_rho ^ (e 0 + e 1))) :=
    (continuous_abs.tendsto _ |>.comp hlim).mul_const _
  exact le_of_tendsto' hc fun L ↦ lowTA_abs_coeff_logXi_div_le L e

/-- The coefficients of `f` mapped to `ℂ`. -/
theorem lowTA_coeff_map_freeEnergy (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) =
      ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) := by
  rw [MvPowerSeries.coeff_map]
  simp

/-- A point of the polydisc of radius `ρ` lies in a smaller closed polydisc of radius `θ ρ`. -/
theorem lowTA_exists_theta {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc lowTA_rho) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ‖x.1‖ ≤ θ * lowTA_rho ∧ ‖x.2‖ ≤ θ * lowTA_rho := by
  refine ⟨max ‖x.1‖ ‖x.2‖ / lowTA_rho,
    div_nonneg (le_max_of_le_left (norm_nonneg _)) lowTA_rho_pos.le, ?_, ?_, ?_⟩
  · rw [div_lt_one lowTA_rho_pos]
    exact max_lt hx.1 hx.2
  · rw [div_mul_cancel₀ _ lowTA_rho_pos.ne']
    exact le_max_left _ _
  · rw [div_mul_cancel₀ _ lowTA_rho_pos.ne']
    exact le_max_right _ _

/-- The majorant `3 θ^{|e|}` for the terms of a series with `|c_e| ρ^{|e|} ≤ 3`. -/
theorem lowTA_norm_term_le_theta {c : ℂ} {e : Fin 2 →₀ ℕ}
    (hc : ‖c‖ * lowTA_rho ^ (e 0 + e 1) ≤ 3) {θ : ℝ} (hθ0 : 0 ≤ θ) {x : ℂ × ℂ}
    (h1 : ‖x.1‖ ≤ θ * lowTA_rho) (h2 : ‖x.2‖ ≤ θ * lowTA_rho) :
    ‖c * x.1 ^ e 0 * x.2 ^ e 1‖ ≤ 3 * θ ^ e.degree := by
  have hρ := lowTA_rho_pos
  rw [lowTA_norm_term, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have hp : ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 ≤ θ ^ (e 0 + e 1) * lowTA_rho ^ (e 0 + e 1) := by
    rw [← mul_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
      (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
  calc ‖c‖ * ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 = ‖c‖ * (‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1) := by ring
    _ ≤ ‖c‖ * (θ ^ (e 0 + e 1) * lowTA_rho ^ (e 0 + e 1)) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (‖c‖ * lowTA_rho ^ (e 0 + e 1)) * θ ^ (e 0 + e 1) := by ring
    _ ≤ 3 * θ ^ (e 0 + e 1) := mul_le_mul_of_nonneg_right hc (by positivity)

/-- **`F` is the sum of the formal reduced pressure** on the open polydisc of radius `ρ`. -/
theorem lowTA_DSOn_F :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) lowTA_F lowTA_rho := by
  intro x hx
  obtain ⟨θ, hθ0, hθ1, h1, h2⟩ := lowTA_exists_theta hx
  simp only [lowTA_coeff_map_freeEnergy]
  have hs : Summable fun e : Fin 2 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1‖ := by
    refine ((lowTA_summable_pow_degree θ hθ0 hθ1).mul_left 3).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun e ↦ lowTA_norm_term_le_theta ?_ hθ0 h1 h2
    rw [Complex.norm_ratCast]
    exact lowTA_abs_coeff_freeEnergy_le e
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- **`F` is holomorphic** on the open polydisc of radius `ρ`. -/
theorem lowTA_analyticOnNhd_F : AnalyticOnNhd ℂ lowTA_F (lowTA_polydisc lowTA_rho) :=
  lowTA_DSOn_analyticOnNhd lowTA_DSOn_F

/-- `F` at a real point is the real sum of the real series. -/
theorem lowTA_F_ofReal (q u : ℝ) :
    lowTA_F ((q : ℂ), (u : ℂ)) = ((∑' e : Fin 2 →₀ ℕ,
      ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ) * q ^ e 0 * u ^ e 1 : ℝ) : ℂ) := by
  rw [lowTA_F, Complex.ofReal_tsum]
  push_cast
  rfl

/-- `F` is real at real points. -/
theorem lowTA_F_im (q u : ℝ) : (lowTA_F ((q : ℂ), (u : ℂ))).im = 0 := by
  rw [lowTA_F_ofReal, Complex.ofReal_im]

/-- `Ξ_L` at a real point, as `aeval`. -/
theorem lowTA_eval_map_Xi (L : ℕ) (q u : ℝ) :
    MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) =
      MvPolynomial.aeval ![q, u] (lowT_Xi L) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  congr 1

/-- **Limit of the normalised logarithm.** For real `0 < q, u < ρ`,
`L^{-3} log Ξ_L(q, u) → F(q, u)`. -/
theorem lowTA_tendsto_log_Xi (q u : ℝ) (hq0 : 0 < q) (hu0 : 0 < u) (hq : q < lowTA_rho)
    (hu : u < lowTA_rho) :
    Tendsto (fun L : ℕ ↦ Real.log (MvPolynomial.eval ![q, u]
        (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L))) / (L : ℝ) ^ 3) atTop
      (𝓝 (lowTA_F ((q : ℂ), (u : ℂ))).re) := by
  have hx : ((q : ℂ), (u : ℂ)) ∈ lowTA_polydisc lowTA_rho := by
    refine ⟨?_, ?_⟩
    · simpa [Complex.norm_real, abs_of_pos hq0] using hq
    · simpa [Complex.norm_real, abs_of_pos hu0] using hu
  obtain ⟨θ, hθ0, hθ1, h1, h2⟩ := lowTA_exists_theta hx
  set f : ℕ → (Fin 2 →₀ ℕ) → ℝ := fun L e ↦
    (((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ)) : ℝ) * q ^ e 0 * u ^ e 1
    with hf
  set g : (Fin 2 →₀ ℕ) → ℝ := fun e ↦
    ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ) * q ^ e 0 * u ^ e 1 with hg
  have hlim : ∀ e, Tendsto (fun L ↦ f L e) atTop (𝓝 (g e)) := fun e ↦
    ((lowT_formal_main.1 e).mul_const _).mul_const _
  have hbound : ∀ L e, ‖f L e‖ ≤ 3 * θ ^ e.degree := by
    intro L e
    set c : ℝ := (((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ)) : ℝ) with hc
    have h := lowTA_norm_term_le_theta (c := (c : ℂ)) (e := e) ?_ hθ0 h1 h2
    · have he : (c : ℂ) * ((q : ℂ), (u : ℂ)).1 ^ e 0 * ((q : ℂ), (u : ℂ)).2 ^ e 1 =
          ((c * q ^ e 0 * u ^ e 1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he, Complex.norm_real] at h
      exact h
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact lowTA_abs_coeff_logXi_div_le L e
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    ((lowTA_summable_pow_degree θ hθ0 hθ1).mul_left 3) hlim (Eventually.of_forall hbound)
  have hre : (lowTA_F ((q : ℂ), (u : ℂ))).re = ∑' e, g e := by
    rw [lowTA_F_ofReal, Complex.ofReal_re]
  rw [hre]
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hsum := lowTA_hasSum_log_Xi L lowTA_rho_pos (lowTA_zeroFree L) q u hq0.le hu0.le hq hu
  rw [hsum.tsum_eq.symm, ← tsum_div_const]
  refine tsum_congr fun e ↦ ?_
  simp only [hf, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  ring

/-- **The physical thermodynamic limit.** For `K_x, K_⊥ > 6` (i.e. `0 < q, u < e^{-24}`),
`L^{-3} log Z_L(K_x, K_⊥) → K_x + 2 K_⊥ + F(e^{-4K_x}, e^{-4K_⊥})`. -/
theorem lowTA_pressure_limit (Kx Kp : ℝ) (hx : 6 < Kx) (hp : 6 < Kp) :
    Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L Kx Kp) / (L : ℝ) ^ 3) atTop
      (𝓝 (Kx + 2 * Kp +
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re)) := by
  set q := Real.exp (-4 * Kx) with hq
  set u := Real.exp (-4 * Kp) with hu
  have hq1 : q < lowTA_rho := Real.exp_lt_exp.2 (by linarith)
  have hu1 : u < lowTA_rho := Real.exp_lt_exp.2 (by linarith)
  have hlog := lowTA_tendsto_log_Xi q u (Real.exp_pos _) (Real.exp_pos _) hq1 hu1
  have h1L : Tendsto (fun L : ℕ ↦ (1 : ℝ) + 1 / (L : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have hbulk : Tendsto (fun L : ℕ ↦ (Kx + 2 * Kp) * (((L : ℝ) ^ 3 + (L : ℝ) ^ 2) / (L : ℝ) ^ 3))
      atTop (𝓝 ((Kx + 2 * Kp) * (1 + 0))) := by
    refine (h1L.const_mul (Kx + 2 * Kp)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  rw [show Kx + 2 * Kp + (lowTA_F ((q : ℂ), (u : ℂ))).re =
    (Kx + 2 * Kp) * (1 + 0) + (lowTA_F ((q : ℂ), (u : ℂ))).re by ring]
  refine (hbulk.add hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hpos : 0 < MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) := by
    rw [lowTA_eval_map_Xi]
    refine zero_lt_one.trans_le (lowTA_one_le_aeval_Xi L _ fun d ↦ ?_)
    fin_cases d
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  rw [lowT_normalization L hL Kx Kp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

end Ising3D
