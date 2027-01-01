import Ising.Shared.LowTemperature.Extensions.Definitions

/-!
# The low-temperature obstruction, supplements: holomorphic logarithms of `Ξ_L` and locally
uniform convergence

* `ℓ_L = lowTX_ell L`, the sum of the formal logarithm `log Ξ_L`, converges absolutely on the
  open polydisc of radius `ρ = e^{-24}` (Cauchy bound `|[q^a u^b] log Ξ_L| ρ^{a+b} ≤ 3 L³` of
  `LowTAnLogCoeff`), is holomorphic there and vanishes at the origin.
* `exp ℓ_L = Ξ_L` on the polydisc: both sides are holomorphic, and they agree at the real points
  `0 ≤ q, u < ρ`, where `ℓ_L` is the real logarithm of `Ξ_L ≥ 1` (`lowTA_hasSum_log_Xi`); the
  identity theorem in each variable separately extends the equality.
* `L^{-3} ℓ_L → F` uniformly on the closed polydisc of radius `r < ρ` (Tannery): the error is at
  most `Σ_e |[q^e] f - L^{-3} [q^e] log Ξ_L| r^{|e|}`, whose terms tend to `0`
  (`lowT_coeff_tendsto`) under the summable majorant `6 (r/ρ)^{|e|}`.
-/

open Filter Topology

namespace Ising3D

/-- Coefficients of a rational double series mapped to `ℂ`. -/
theorem lowTX_coeff_map (φ : MvPowerSeries (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) φ) =
      ((MvPowerSeries.coeff e φ : ℚ) : ℂ) := by
  rw [MvPowerSeries.coeff_map]
  simp

/-- The majorant `K θ^{|e|}` for a term with `|c| ρ^{|e|} ≤ K`. -/
theorem lowTX_norm_term_le_theta {c : ℂ} {e : Fin 2 →₀ ℕ} {K : ℝ}
    (hc : ‖c‖ * lowTA_rho ^ (e 0 + e 1) ≤ K) {θ : ℝ} (hθ0 : 0 ≤ θ) {x : ℂ × ℂ}
    (h1 : ‖x.1‖ ≤ θ * lowTA_rho) (h2 : ‖x.2‖ ≤ θ * lowTA_rho) :
    ‖c * x.1 ^ e 0 * x.2 ^ e 1‖ ≤ K * θ ^ e.degree := by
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
    _ ≤ K * θ ^ (e 0 + e 1) := mul_le_mul_of_nonneg_right hc (by positivity)

/-- **`ℓ_L` is the sum of the formal logarithm** on the open polydisc of radius `ρ`. -/
theorem lowTX_DSOn_ell (L : ℕ) :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) (lowT_logXi L)) (lowTX_ell L) lowTA_rho := by
  intro x hx
  obtain ⟨θ, hθ0, hθ1, h1, h2⟩ := lowTA_exists_theta hx
  simp only [lowTX_coeff_map]
  have hs : Summable fun e : Fin 2 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1‖ := by
    refine ((lowTA_summable_pow_degree θ hθ0 hθ1).mul_left (3 * (L : ℝ) ^ 3)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun e ↦ lowTX_norm_term_le_theta ?_ hθ0 h1 h2
    rw [Complex.norm_ratCast]
    exact lowTA_abs_coeff_logXi_le L lowTA_rho_pos (lowTA_zeroFree L) e
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- `ℓ_L` is the sum of the series `Σ_e [q^e] log Ξ_L · q^e`. -/
theorem lowTX_hasSum_ell (L : ℕ) (x : ℂ × ℂ) (hx : x ∈ lowTA_polydisc lowTA_rho) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦
      ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
      (lowTX_ell L x) := by
  have h := (lowTX_DSOn_ell L x hx).2
  simpa only [lowTX_coeff_map] using h

/-- **`ℓ_L` is holomorphic** on the open polydisc of radius `ρ`. -/
theorem lowTX_analytic_ell (L : ℕ) : AnalyticOnNhd ℂ (lowTX_ell L) (lowTA_polydisc lowTA_rho) :=
  lowTA_DSOn_analyticOnNhd (lowTX_DSOn_ell L)

/-- The formal logarithm of `Ξ_L` has no constant term. -/
theorem lowTX_constantCoeff_logXi (L : ℕ) : MvPowerSeries.constantCoeff (lowT_logXi L) = 0 := by
  rw [lowTA_logXi_eq]
  exact PowerSeries.constantCoeff_subst_eq_zero
    (by rw [map_sub, lowTA_constantCoeff_XiSeries, map_one, sub_self]) _
    PowerSeries.constantCoeff_log

/-- **Normalisation at the origin.** `ℓ_L(0, 0) = 0`. -/
theorem lowTX_ell_zero (L : ℕ) : lowTX_ell L (0, 0) = 0 := by
  rw [lowTX_ell, tsum_eq_single 0 fun e he ↦ ?_]
  · simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, lowTX_constantCoeff_logXi, Rat.cast_zero]
  · have h : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply he
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases h with h | h <;> simp [zero_pow h]

/-- `Ξ_L` is holomorphic (a polynomial). -/
theorem lowTX_analytic_Xi (L : ℕ) (r : ℝ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L))
      (lowTA_polydisc r) := by
  have h := lowTA_DSOn_analyticOnNhd
    (lowTA_DSOn_coe (MvPolynomial.map (Int.castRingHom ℂ) (lowT_Xi L)) r)
  have hfun : (fun x : ℂ × ℂ ↦
      MvPolynomial.eval ![x.1, x.2] (MvPolynomial.map (Int.castRingHom ℂ) (lowT_Xi L))) =
      fun x : ℂ × ℂ ↦ MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L) := by
    funext x
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    congr 1
  rwa [hfun] at h

/-- At real points `0 ≤ q, u < ρ`, `exp ℓ_L(q, u) = Ξ_L(q, u)`. -/
theorem lowTX_exp_ell_real (L : ℕ) (q u : ℝ) (hq0 : 0 ≤ q) (hu0 : 0 ≤ u) (hq : q < lowTA_rho)
    (hu : u < lowTA_rho) :
    Complex.exp (lowTX_ell L ((q : ℂ), (u : ℂ))) =
      MvPolynomial.aeval ![(q : ℂ), (u : ℂ)] (lowT_Xi L) := by
  have hsum := lowTA_hasSum_log_Xi L lowTA_rho_pos (lowTA_zeroFree L) q u hq0 hu0 hq hu
  have hξ : 0 < MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) := by
    rw [lowTA_eval_map_Xi]
    refine zero_lt_one.trans_le (lowTA_one_le_aeval_Xi L _ fun d ↦ ?_)
    fin_cases d
    · exact hq0
    · exact hu0
  have hell : lowTX_ell L ((q : ℂ), (u : ℂ)) = ((Real.log (MvPolynomial.eval ![q, u]
      (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L))) : ℝ) : ℂ) := by
    rw [← hsum.tsum_eq, lowTX_ell, Complex.ofReal_tsum]
    push_cast
    rfl
  have hX : MvPolynomial.aeval ![(q : ℂ), (u : ℂ)] (lowT_Xi L) =
      ((MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) : ℝ) :
        ℂ) := by
    rw [lowTA_eval_map_Xi]
    have hfun : ![(q : ℂ), (u : ℂ)] = (algebraMap ℝ ℂ) ∘ ![q, u] := by
      funext d
      fin_cases d <;> simp
    rw [hfun, MvPolynomial.aeval_algebraMap_apply, Complex.coe_algebraMap]
  rw [hell, hX, ← Complex.ofReal_exp, Real.exp_log hξ]

/-- Positive reals accumulate at `0` in `ℂ`. -/
theorem lowTX_frequently_real {R : ℝ} (hR : 0 < R) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∃ t : ℝ, 0 ≤ t ∧ t < R ∧ z = (t : ℂ) := by
  have ht : Tendsto (fun n : ℕ ↦ Complex.ofReal (R / ((n : ℝ) + 2))) atTop
      (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h : Tendsto (fun n : ℕ ↦ R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      rw [Complex.ofReal_zero] at h'
      exact h'
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      exact div_ne_zero hR.ne' (by positivity)
  refine ht.frequently (Frequently.of_forall fun n ↦ ?_)
  refine ⟨R / ((n : ℝ) + 2), by positivity, ?_, rfl⟩
  exact div_lt_self hR (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **Identity theorem from the positive reals, one variable.** -/
theorem lowTX_eq_zero_of_real {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (h0 : ∀ t : ℝ, 0 ≤ t → t < R → g t = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, g z = 0 := by
  intro z hz
  have h := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR)
    ((lowTX_frequently_real hR).mono fun w ⟨t, ht0, htR, hw⟩ ↦ hw ▸ h0 t ht0 htR)
  exact h hz

/-- **Identity theorem from the positive real quadrant, two variables.** -/
theorem lowTX_eq_zero_of_real₂ {h : ℂ × ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (lowTA_polydisc R))
    (h0 : ∀ s t : ℝ, 0 ≤ s → s < R → 0 ≤ t → t < R → h ((s : ℂ), (t : ℂ)) = 0) :
    ∀ x ∈ lowTA_polydisc R, h x = 0 := by
  have hq : ∀ t : ℝ, 0 ≤ t → t < R → ∀ q : ℂ, ‖q‖ < R → h (q, (t : ℂ)) = 0 := by
    intro t ht0 htR q hq
    refine lowTX_eq_zero_of_real hR (g := fun q ↦ h (q, (t : ℂ))) (fun w hw ↦ ?_)
      (fun s hs0 hsR ↦ h0 s t hs0 hsR ht0 htR) q (mem_ball_zero_iff.2 hq)
    have hmem : (w, (t : ℂ)) ∈ lowTA_polydisc R :=
      ⟨mem_ball_zero_iff.1 hw, by simpa [Complex.norm_real, abs_of_nonneg ht0] using htR⟩
    exact AnalyticAt.comp (f := fun q : ℂ ↦ (q, (t : ℂ))) (hh _ hmem)
      (analyticAt_id.prod analyticAt_const)
  intro x hx
  refine lowTX_eq_zero_of_real hR (g := fun u ↦ h (x.1, u)) (fun w hw ↦ ?_)
    (fun t ht0 htR ↦ hq t ht0 htR x.1 hx.1) x.2 (mem_ball_zero_iff.2 hx.2)
  exact AnalyticAt.comp (f := fun u : ℂ ↦ (x.1, u)) (hh _ ⟨hx.1, mem_ball_zero_iff.1 hw⟩)
    (analyticAt_const.prod analyticAt_id)

/-- **`ℓ_L` is a logarithm of `Ξ_L`** on the open polydisc of radius `ρ`. -/
theorem lowTX_exp_ell (L : ℕ) : ∀ x ∈ lowTA_polydisc lowTA_rho,
    Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L) := by
  intro x hx
  have h := lowTX_eq_zero_of_real₂ lowTA_rho_pos
    (h := fun y ↦ Complex.exp (lowTX_ell L y) - MvPolynomial.aeval ![y.1, y.2] (lowT_Xi L))
    ((lowTX_analytic_ell L).cexp.sub (lowTX_analytic_Xi L _))
    (fun s t hs0 hs ht0 ht ↦ sub_eq_zero.2 (lowTX_exp_ell_real L s t hs0 ht0 hs ht)) x hx
  exact sub_eq_zero.1 h

/-- **Locally uniform convergence.** For `0 < r < ρ`, `L^{-3} ℓ_L → F` uniformly on the closed
polydisc of radius `r`. -/
theorem lowTX_tendstoUniformlyOn (r : ℝ) (hr0 : 0 < r) (hr : r < lowTA_rho) :
    TendstoUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ lowTX_ell L x / (L : ℂ) ^ 3) lowTA_F atTop
      (lowTX_closedPolydisc r) := by
  set θ : ℝ := r / lowTA_rho with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hr0.le lowTA_rho_pos.le
  have hθ1 : θ < 1 := (div_lt_one lowTA_rho_pos).2 hr
  set a : ℕ → (Fin 2 →₀ ℕ) → ℝ := fun L e ↦
    ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ) with ha
  set b : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ)
    with hb
  set D : ℕ → (Fin 2 →₀ ℕ) → ℝ := fun L e ↦ |b e - a L e| * r ^ (e 0 + e 1) with hD
  have hrpow : ∀ e : Fin 2 →₀ ℕ, r ^ (e 0 + e 1) = lowTA_rho ^ (e 0 + e 1) * θ ^ e.degree := by
    intro e
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, ← mul_pow, hθ,
      mul_div_cancel₀ _ lowTA_rho_pos.ne']
  have hDb : ∀ L e, ‖D L e‖ ≤ 6 * θ ^ e.degree := by
    intro L e
    have hρe : 0 ≤ lowTA_rho ^ (e 0 + e 1) := pow_nonneg lowTA_rho_pos.le _
    have hθe : 0 ≤ θ ^ e.degree := pow_nonneg hθ0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hD]
    simp only
    rw [hrpow]
    have h1 := lowTA_abs_coeff_freeEnergy_le e
    have h2 := lowTA_abs_coeff_logXi_div_le L e
    calc |b e - a L e| * (lowTA_rho ^ (e 0 + e 1) * θ ^ e.degree)
        ≤ (|b e| + |a L e|) * (lowTA_rho ^ (e 0 + e 1) * θ ^ e.degree) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ = (|b e| * lowTA_rho ^ (e 0 + e 1) + |a L e| * lowTA_rho ^ (e 0 + e 1)) *
            θ ^ e.degree := by ring
      _ ≤ (3 + 3) * θ ^ e.degree := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hθe
      _ = 6 * θ ^ e.degree := by norm_num
  have hmaj : Summable fun e : Fin 2 →₀ ℕ ↦ 6 * θ ^ e.degree :=
    (lowTA_summable_pow_degree θ hθ0 hθ1).mul_left 6
  have hDs : ∀ L, Summable (D L) := fun L ↦
    hmaj.of_norm_bounded fun e ↦ hDb L e
  have hlim : Tendsto (fun L ↦ ∑' e, D L e) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ ↦ (0 : ℝ)) hmaj
      (fun e ↦ ?_) (Eventually.of_forall hDb)
    · simpa using h
    · have h' : Tendsto (fun L ↦ |b e - a L e| * r ^ (e 0 + e 1)) atTop
          (𝓝 (|b e - b e| * r ^ (e 0 + e 1))) :=
        ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (lowT_coeff_tendsto e))).mul_const
          _
      simpa using h'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with L hL x hx
  have hxρ : x ∈ lowTA_polydisc lowTA_rho := ⟨hx.1.trans_lt hr, hx.2.trans_lt hr⟩
  have hF : HasSum (fun e : Fin 2 →₀ ℕ ↦ ((b e : ℝ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) (lowTA_F x) := by
    have h := (lowTA_DSOn_F x hxρ).2
    simpa only [lowTA_coeff_map_freeEnergy, hb, Complex.ofReal_ratCast] using h
  have hE : HasSum (fun e : Fin 2 →₀ ℕ ↦ ((a L e : ℝ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
      (lowTX_ell L x / (L : ℂ) ^ 3) := by
    refine ((lowTX_hasSum_ell L x hxρ).div_const ((L : ℂ) ^ 3)).congr_fun fun e ↦ ?_
    simp only [ha]
    push_cast
    ring
  have hdiff := hF.sub hE
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hdiff.norm_le_of_bounded (hDs L).hasSum fun e ↦ ?_) hL
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, lowTA_norm_term, Complex.norm_real,
    Real.norm_eq_abs]
  show |b e - a L e| * ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 ≤ |b e - a L e| * r ^ (e 0 + e 1)
  rw [pow_add, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.1 _)
    (abs_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hx.2 _) (by positivity) (by positivity)

end Ising3D
