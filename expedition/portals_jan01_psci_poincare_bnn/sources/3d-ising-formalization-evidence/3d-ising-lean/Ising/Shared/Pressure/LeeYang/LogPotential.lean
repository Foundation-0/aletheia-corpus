import Ising.Shared.Foundations.Prelude

/-!
# The logarithmic potential of a probability measure on the circle
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- Inside the disc the logarithmic potential is the sum of its moment series. -/
theorem hasSum_integral_log_norm_one_sub_mul (μ : Measure Circle) [IsProbabilityMeasure μ]
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ -(x ^ (n + 1) / ((n : ℝ) + 1)) * ∫ z : Circle, ((z : ℂ) ^ (n + 1)).re ∂μ)
      (∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂μ) := by
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun n _ ↦ x ^ (n + 1)) (fun n ↦ ?_)
    (fun n ↦ ?_) ?_ ?_ ?_
  · fun_prop
  · refine Eventually.of_forall fun z ↦ ?_
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |((z : ℂ) ^ (n + 1)).re| ≤ 1 := by
      simpa using Complex.abs_re_le_norm ((z : ℂ) ^ (n + 1))
    have h2 : x ^ (n + 1) / ((n : ℝ) + 1) ≤ x ^ (n + 1) :=
      div_le_self (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    calc _ ≤ x ^ (n + 1) / ((n : ℝ) + 1) * 1 := by gcongr
      _ ≤ _ := by simpa using h2
  · exact Eventually.of_forall fun _ ↦ by
      simpa [pow_succ] using (summable_geometric_of_lt_one hx0 hx1).mul_right x
  · exact integrable_const _
  · refine Eventually.of_forall fun z ↦ ?_
    have hw : ‖(x : ℂ) * (z : ℂ)‖ < 1 := by simpa [abs_of_nonneg hx0] using hx1
    have := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hw)).neg
    rw [Complex.neg_re, neg_neg, Complex.log_re] at this
    convert this using 2 with n
    rw [mul_pow, ← Complex.ofReal_pow, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re, Complex.re_ofReal_mul]
    ring

/-- On the unit circle, `‖1 - z‖ ≤ 2 ‖1 - x z‖` for `0 ≤ x`. -/
theorem norm_one_sub_le_two_mul_norm_one_sub_mul {z : ℂ} (hz : ‖z‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) :
    ‖1 - z‖ ≤ 2 * ‖1 - (x : ℂ) * z‖ := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have ha := abs_le.1 (hz ▸ Complex.abs_re_le_norm z)
  have hx2 : x ^ 2 * (z.re * z.re + z.im * z.im) = x ^ 2 := by rw [hn, mul_one]
  have hsq : ‖1 - z‖ ^ 2 ≤ (2 * ‖1 - (x : ℂ) * z‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases le_or_gt 0 z.re with h | h
    · have h3 : 0 ≤ 1 + 2 * z.re := by linarith
      nlinarith [sq_nonneg (x - z.re), mul_nonneg (sub_nonneg.2 ha.2) h3]
    · nlinarith [mul_nonneg hx0 (neg_nonneg.2 h.le)]
  nlinarith [norm_nonneg (1 - z), norm_nonneg (1 - (x : ℂ) * z)]

/-- On the unit circle, `log ‖1 - x z‖ ≤ log 2` for `0 ≤ x ≤ 1`. -/
theorem log_norm_one_sub_mul_le {z : ℂ} (hz : ‖z‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log ‖1 - (x : ℂ) * z‖ ≤ Real.log 2 := by
  have h2 : ‖1 - (x : ℂ) * z‖ ≤ 2 := by
    calc ‖1 - (x : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) * z‖ := norm_sub_le _ _
      _ ≤ 2 := by simp [hz, abs_of_nonneg hx0]; linarith
  rcases (norm_nonneg (1 - (x : ℂ) * z)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg one_le_two
  · exact Real.log_le_log h h2

/-- Boundary values: if the potential at radius `x` converges as `x → 1⁻`, the limit is the
potential on the circle (in particular `log ‖1 - z‖` is integrable and `μ {1} = 0`). -/
theorem integral_log_norm_one_sub_eq_of_tendsto (μ : Measure Circle) [IsProbabilityMeasure μ]
    (l : ℝ)
    (h : Tendsto (fun x : ℝ ↦ ∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂μ) (𝓝[<] 1) (𝓝 l)) :
    ∫ z : Circle, Real.log ‖1 - (z : ℂ)‖ ∂μ = l := by
  set F : ℝ → Circle → ℝ := fun x z ↦ Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ with hFdef
  have hF1 : ∀ z : Circle, Real.log ‖1 - (z : ℂ)‖ = F 1 z := fun z ↦ by simp [hFdef]
  have hmeas : ∀ x, Measurable (F x) := fun x ↦ by fun_prop
  have hle : ∀ x, 0 ≤ x → x ≤ 1 → ∀ z, F x z ≤ Real.log 2 := fun x h0 h1 z ↦
    log_norm_one_sub_mul_le (Circle.norm_coe z) h0 h1
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 ≤ x ∧ x < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2⟩
  have hint : ∀ x, 0 ≤ x → x < 1 → Integrable (F x) μ := by
    intro x h0 h1
    have hpos : ∀ z : Circle, 0 < ‖1 - (x : ℂ) * (z : ℂ)‖ := by
      intro z
      have : ‖(x : ℂ) * (z : ℂ)‖ < 1 := by simpa [abs_of_nonneg h0] using h1
      have := norm_sub_norm_le (1 : ℂ) ((x : ℂ) * (z : ℂ))
      rw [norm_one] at this
      linarith
    exact Continuous.integrable_of_hasCompactSupport
      (Continuous.log (by fun_prop) fun z ↦ (hpos z).ne') (HasCompactSupport.of_compactSpace _)
  have hlim : ∀ z : Circle, z ≠ 1 → Tendsto (fun x ↦ F x z) (𝓝[<] 1) (𝓝 (F 1 z)) := by
    intro z hz
    have hne : ‖1 - ((1 : ℝ) : ℂ) * (z : ℂ)‖ ≠ 0 := by
      rw [Complex.ofReal_one, one_mul, norm_ne_zero_iff, sub_ne_zero, ne_comm, Ne,
        Circle.coe_eq_one]
      exact hz
    exact ((ContinuousAt.log (f := fun x : ℝ ↦ ‖1 - (x : ℂ) * (z : ℂ)‖) (by fun_prop)
      hne).tendsto).mono_left nhdsWithin_le_nhds
  -- Fatou's lemma for the nonnegative functions `log 2 - F x`
  set G : ℝ → Circle → ENNReal := fun x z ↦ ENNReal.ofReal (Real.log 2 - F x z) with hGdef
  have hGint : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      ∫⁻ z, G x z ∂μ = ENNReal.ofReal (Real.log 2 - ∫ z, F x z ∂μ) := by
    filter_upwards [hev] with x hx
    have hsub : ∫ z, (Real.log 2 - F x z) ∂μ = Real.log 2 - ∫ z, F x z ∂μ := by
      rw [integral_sub (integrable_const _) (hint x hx.1 hx.2)]
      simp
    rw [← hsub]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun z ↦ Real.log 2 - F x z)
      ((integrable_const _).sub (hint x hx.1 hx.2))
      (ae_of_all _ fun z ↦ sub_nonneg.2 (hle x hx.1 hx.2.le z))).symm
  have hfatou : ∫⁻ z, liminf (fun x ↦ G x z) (𝓝[<] 1) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.log 2 - l))
      ((lintegral_liminf_le fun x ↦ ?_).trans_eq ?_)
    · exact ENNReal.measurable_ofReal.comp (measurable_const.sub (hmeas x))
    · exact Tendsto.liminf_eq <| Tendsto.congr' (hGint.mono fun x hx ↦ hx.symm)
        (ENNReal.tendsto_ofReal (h.const_sub _))
  have hGlim : ∀ z : Circle, z ≠ 1 →
      liminf (fun x ↦ G x z) (𝓝[<] 1) = ENNReal.ofReal (Real.log 2 - F 1 z) :=
    fun z hz ↦ (ENNReal.tendsto_ofReal ((hlim z hz).const_sub _)).liminf_eq
  have hG1 : liminf (fun x ↦ G x 1) (𝓝[<] 1) = ⊤ := by
    refine Tendsto.liminf_eq ?_
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ Set.mem_Ioi.2 (sub_pos.2 hx)⟩
      have : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    refine (ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_atTop_add_const_left _ (Real.log 2) h2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp only [Function.comp_apply, hGdef, hFdef, Circle.coe_one, mul_one]
    rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), ← sub_eq_add_neg]
  -- `μ {1} = 0`
  have hμ1 : μ {1} = 0 := by
    by_contra hne
    have : ∫⁻ z, ({1} : Set Circle).indicator (fun _ ↦ ⊤) z ∂μ ≤
        ∫⁻ z, liminf (fun x ↦ G x z) (𝓝[<] 1) ∂μ := by
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z = 1
      · subst hz
        simp [hG1]
      · simp [hz]
    rw [lintegral_indicator_const (measurableSet_singleton 1), ENNReal.top_mul hne,
      top_le_iff] at this
    exact hfatou this
  have hne1 : ∀ᵐ z ∂μ, z ≠ 1 := compl_mem_ae_iff.2 hμ1
  -- integrability of the boundary potential
  have hfint : Integrable (F 1) μ := by
    have hfin : ∫⁻ z, ENNReal.ofReal (Real.log 2 - F 1 z) ∂μ < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hfatou.lt_top
      by_cases hz : z = 1
      · subst hz
        rw [hG1]
        exact le_top
      · rw [hGlim z hz]
    have h2 : Integrable (fun z ↦ Real.log 2 - F 1 z) μ :=
      ⟨(measurable_const.sub (hmeas 1)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun z ↦ sub_nonneg.2 (hle 1 zero_le_one le_rfl z))).2 hfin⟩
    exact ((integrable_const (Real.log 2)).sub h2).congr
      (ae_of_all _ fun z ↦ sub_sub_cancel _ _)
  -- dominated convergence
  have hdct : Tendsto (fun x ↦ ∫ z, F x z ∂μ) (𝓝[<] 1) (𝓝 (∫ z, F 1 z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ 2 * Real.log 2 + |F 1 z|)
      (Eventually.of_forall fun x ↦ (hmeas x).aestronglyMeasurable) ?_
      ((integrable_const _).add hfint.abs) (hne1.mono hlim)
    filter_upwards [hev] with x hx
    filter_upwards [hne1] with z hz
    have hpos : 0 < ‖1 - (z : ℂ)‖ := by
      rw [norm_pos_iff, sub_ne_zero, ne_comm, Ne, Circle.coe_eq_one]
      exact hz
    have hlow : F 1 z ≤ Real.log 2 + F x z := by
      have hc := norm_one_sub_le_two_mul_norm_one_sub_mul (Circle.norm_coe z) hx.1
      have hpos' : 0 < ‖1 - (x : ℂ) * (z : ℂ)‖ := by linarith
      rw [← hF1, ← Real.log_mul two_ne_zero hpos'.ne']
      exact Real.log_le_log hpos hc
    have hup := hle x hx.1 hx.2.le z
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (F 1 z), le_abs_self (F 1 z)]
  have hF1' : (fun z : Circle ↦ Real.log ‖1 - (z : ℂ)‖) = F 1 := funext hF1
  rw [hF1']
  exact tendsto_nhds_unique hdct h

end Ising3D
