import Ising.Shared.Lattice.Series.HalfPolyLogSeries
import Ising.Shared.Pressure.Convergence.AnisoZeroFree
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Isotropic.Coupling.KSeriesValues

/-!
# The physical pressure is the sum of the high-temperature series on the anisotropic polydisc
-/

open Filter Topology

namespace Ising3D

/-- For couplings with `tanh² K_{σ 0} ≤ 4/9`, `tanh² K_{σ 1} ≤ 1/1600`, `tanh² K_{σ 2} ≤ 1/5625`
the pressure is `ln 2 - ½ Σ ln(1 - t_i) + f(t)`, `t_i = tanh² K_i`. -/
theorem pressure_eq_elementary_add_series_aniso (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ)
    (h₀ : Real.tanh (K (σ 0)) ^ 2 ≤ 4 / 9) (h₁ : Real.tanh (K (σ 1)) ^ 2 ≤ 1 / 1600)
    (h₂ : Real.tanh (K (σ 2)) ^ 2 ≤ 1 / 5625) :
    pressure K 0 = Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
        ∏ i, (Real.tanh (K i) ^ 2) ^ m i := by
  obtain ⟨t, ht_def⟩ : ∃ t : Fin 3 → ℝ, t = fun d ↦ Real.tanh (K d) ^ 2 := ⟨_, rfl⟩
  have ht0 : ∀ d, 0 ≤ t d := fun d ↦ by rw [ht_def]; exact sq_nonneg _
  obtain ⟨ρ, hρ0, hρ1, hρ2, hρpos⟩ : ∃ ρ : Fin 3 → ℝ, ρ (σ 0) = 4489 / 10000 ∧
      ρ (σ 1) = 3969 / 6250000 ∧ ρ (σ 2) = 729 / 4000000 ∧ ∀ d, 0 < ρ d := by
    refine ⟨fun d ↦ ![4489 / 10000, 3969 / 6250000, 729 / 4000000] (σ.symm d), by simp,
      by simp, by simp, fun d ↦ ?_⟩
    beta_reduce
    generalize σ.symm d = i
    fin_cases i <;> norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 40000 / 40401 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; norm_num
  have hθ1 : θ < 1 := by rw [hθ]; norm_num
  have hle : ∀ d, t d ≤ θ * ρ d := by
    intro d
    obtain ⟨i, rfl⟩ := σ.surjective d
    rw [ht_def]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact h₀.trans (by rw [hρ0, hθ]; norm_num)
    · exact h₁.trans (by rw [hρ1, hθ]; norm_num)
    · exact h₂.trans (by rw [hρ2, hθ]; norm_num)
  have hzf : ∀ (Λ : Finset Site) (z : Fin 3 → ℂ), (∀ d, ‖z d‖ ≤ ρ d) →
      MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0 := fun Λ z hz ↦
    aeval_halfPoly_ne_zero σ z (hρ0 ▸ hz (σ 0)) (hρ1 ▸ hz (σ 1)) (hρ2 ▸ hz (σ 2)) Λ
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

end Ising3D
