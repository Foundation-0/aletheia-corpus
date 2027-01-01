import Ising.Shared.Analyticity.Pressure.CondDefs
import Ising.Shared.Pressure.Convergence.PhysicalReduction
import Ising.Shared.Consequences.Correlations.EnergySecondDeriv

/-!
# Statements C7 and C55 of `Challenge_full.lean`, conditional on Ott's theorem

Throughout, `hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT)` is the real-analyticity
of the reduced physical pressure below the critical point (S. Ott, CMP 2020), which is not
formalised.

* `hSingPhys_of_hSingL_of_ott` (C7): if `ψ` were analytic at `K_c`, the reduced pressure would be
  analytic at `t_c`, and glued to the high-temperature series near `0` it would continue the germ
  `p` analytically to `[0, t_c]`.
* `hSingL_of_energyDivergence_of_ott` (C55): an analytic continuation `g` of the germ to
  `[0, t_c]` is the reduced pressure on `(0, t_c)` (identity theorem), so `ψ` coincides on
  `(0, K_c)` with a function analytic at `K_c`; its second derivative stays bounded as
  `K ↑ K_c`, against the divergence proved in C54.
-/

open Filter Topology

namespace Ising3D

/-- `tanh` is positive on the positive half-line. -/
theorem real_tanh_pos {K : ℝ} (hK : 0 < K) : 0 < Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hK) (Real.cosh_pos K)

/-- `tanh` is strictly increasing. -/
theorem real_tanh_lt_tanh {a b : ℝ} (h : a < b) : Real.tanh a < Real.tanh b := by
  rw [← Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩
    ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩, Real.artanh_tanh, Real.artanh_tanh]
  exact h

/-- `tanh² K < 1`. -/
theorem real_tanh_sq_lt_one (K : ℝ) : Real.tanh K ^ 2 < 1 := by
  have h1 := Real.neg_one_lt_tanh K
  have h2 := Real.tanh_lt_one K
  nlinarith

/-- `tanh` is real-analytic. -/
theorem analyticAt_real_tanh (K : ℝ) : AnalyticAt ℝ Real.tanh K := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos K).ne'

/-- For `K ≥ 0` and `t = tanh² K`, `artanh √t = K`. -/
theorem artanh_sqrt_tanh_sq {K : ℝ} (hK : 0 ≤ K) :
    Real.artanh (Real.sqrt (Real.tanh K ^ 2)) = K := by
  have h0 : 0 ≤ Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos K).le
  rw [Real.sqrt_sq h0, Real.artanh_tanh]

/-- The reduced pressure at `t = tanh² K`, `K ≥ 0`, in terms of the pressure at `K`. -/
theorem reducedPressure_tanh_sq {K : ℝ} (hK : 0 ≤ K) :
    reducedPressure (Real.tanh K ^ 2) =
      isoPressure K - Real.log 2 + 3 / 2 * Real.log (1 - Real.tanh K ^ 2) := by
  rw [reducedPressure, artanh_sqrt_tanh_sq hK]

/-- `artanh` is real-analytic on `(-1, 1)`. -/
theorem analyticAt_real_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ Real.artanh x := by
  have hq : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (1 + y) / (1 - y)) x :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
      (by linarith [hx.2] : (1 : ℝ) - x ≠ 0)
  have h2 : AnalyticAt ℝ (fun y : ℝ ↦ Real.sqrt y) ((1 + x) / (1 - x)) :=
    (Real.contDiffAt_sqrt hq.ne').analyticAt
  have h3 : AnalyticAt ℝ (fun y : ℝ ↦ Real.sqrt ((1 + y) / (1 - y))) x :=
    AnalyticAt.comp (g := fun y : ℝ ↦ Real.sqrt y) (f := fun y : ℝ ↦ (1 + y) / (1 - y)) h2 h1
  exact h3.log (Real.sqrt_pos.2 hq)

/-- If the pressure `ψ` is analytic at `K > 0`, the reduced pressure is analytic at
`t = tanh² K`. -/
theorem analyticAt_reducedPressure_tanh_sq {K : ℝ} (hK : 0 < K)
    (h : AnalyticAt ℝ isoPressure K) : AnalyticAt ℝ reducedPressure (Real.tanh K ^ 2) := by
  have ht0 : 0 < Real.tanh K := real_tanh_pos hK
  have ht1 : Real.tanh K < 1 := Real.tanh_lt_one K
  have hsq0 : 0 < Real.tanh K ^ 2 := pow_pos ht0 2
  have hsqrt : Real.sqrt (Real.tanh K ^ 2) = Real.tanh K := Real.sqrt_sq ht0.le
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt t) (Real.tanh K ^ 2) :=
    (Real.contDiffAt_sqrt hsq0.ne').analyticAt
  have h2 : AnalyticAt ℝ Real.artanh (Real.sqrt (Real.tanh K ^ 2)) := by
    rw [hsqrt]
    exact analyticAt_real_artanh ⟨by linarith, ht1⟩
  have h3 : AnalyticAt ℝ (fun t : ℝ ↦ Real.artanh (Real.sqrt t)) (Real.tanh K ^ 2) :=
    AnalyticAt.comp (g := Real.artanh) (f := fun t : ℝ ↦ Real.sqrt t) h2 h1
  have h4 : AnalyticAt ℝ isoPressure (Real.artanh (Real.sqrt (Real.tanh K ^ 2))) := by
    rw [artanh_sqrt_tanh_sq hK.le]
    exact h
  have h5 : AnalyticAt ℝ (fun t : ℝ ↦ isoPressure (Real.artanh (Real.sqrt t)))
      (Real.tanh K ^ 2) :=
    AnalyticAt.comp (g := isoPressure) (f := fun t : ℝ ↦ Real.artanh (Real.sqrt t)) h4 h3
  have h6' : AnalyticAt ℝ (fun t : ℝ ↦ 1 - t) (Real.tanh K ^ 2) :=
    analyticAt_const.sub analyticAt_id
  have h6 : AnalyticAt ℝ (fun t : ℝ ↦ Real.log (1 - t)) (Real.tanh K ^ 2) :=
    h6'.log (sub_pos.2 (real_tanh_sq_lt_one K))
  exact (h5.sub analyticAt_const).add (analyticAt_const.mul h6)

/-- Given Ott's theorem, analyticity of the reduced pressure at `t_c` itself refutes `H-sing_L`:
the reduced pressure, replaced by the sum of the high-temperature series near `0`, is an
analytic continuation of the germ `p` to a neighbourhood of `[0, t_c]`. -/
theorem not_hSingL_of_analyticAt_reducedPressure
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (hc : AnalyticAt ℝ reducedPressure criticalT) : ¬ HSingL := by
  intro hsing
  set S : ℝ → ℝ :=
    fun t ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n
  set g : ℝ → ℝ := fun t ↦ if t < 1 / 200 then S t else reducedPressure t
  have hgS : ∀ t : ℝ, t < 1 / 200 → g t = S t := fun t ht ↦ by
    simp only [g, ht, ↓reduceIte]
  have hgR : ∀ t : ℝ, 0 < t → g t = reducedPressure t := by
    intro t ht
    by_cases h : t < 1 / 200
    · rw [hgS t h]
      exact (reducedPressure_eq_series t ht.le (by linarith)).symm
    · simp only [g, h, ↓reduceIte]
  have hgS_nhds : ∀ t₀ : ℝ, t₀ < 1 / 200 → S =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Iio_mem_nhds h] with t ht using (hgS t ht).symm
  have hgR_nhds : ∀ t₀ : ℝ, 0 < t₀ → reducedPressure =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Ioi_mem_nhds h] with t ht using (hgR t ht).symm
  refine hsing ⟨g, fun t ht ↦ ?_, ?_⟩
  · by_cases h : t < 1 / 200
    · exact (analyticAt_isotropic_real (by rw [abs_of_nonneg ht.1]; exact h)).congr
        (hgS_nhds t h)
    · have ht0 : 0 < t := by linarith [not_lt.mp h]
      rcases ht.2.lt_or_eq with hlt | heq
      · exact (hOtt t ⟨ht0, hlt⟩).congr (hgR_nhds t ht0)
      · rw [heq]
        exact hc.congr (hgR_nhds criticalT (heq ▸ ht0))
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200)] with t ht using hgS t ht

/-- **C7, conditional on Ott's theorem.** If the reduced physical pressure is real-analytic on
`(0, t_c)`, then `H-sing_L` implies `H-sing_phys`. The statement C7 of `Challenge_full.lean` is
this theorem with the hypothesis `hOtt` discharged. -/
theorem hSingPhys_of_hSingL_of_ott
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT)) : HSingL → HSingPhys := by
  intro hsing hphys
  have ht := criticalT_pos_of_hSingL hsing
  have hK : 0 < criticalCoupling := by
    refine lt_of_le_of_ne criticalCoupling_nonneg fun h0 ↦ ?_
    rw [criticalT, ← h0, Real.tanh_zero] at ht
    norm_num at ht
  exact not_hSingL_of_analyticAt_reducedPressure hOtt
    (analyticAt_reducedPressure_tanh_sq hK hphys) hsing

/-- **C55, conditional on Ott's theorem.** If the reduced physical pressure is real-analytic on
`(0, t_c)`, then energy divergence at `β_c` implies `H-sing_L`. The statement C55 of
`Challenge_full.lean` is this theorem with the hypothesis `hOtt` discharged. -/
theorem hSingL_of_energyDivergence_of_ott
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (h : EnergyDivergence) : HSingL := by
  have hK : 0 < criticalCoupling := criticalCoupling_pos_of_energyDivergence h
  have htc : 0 < criticalT := pow_pos (real_tanh_pos hK) 2
  rintro ⟨g, hg, hgerm⟩
  -- `g` is the reduced pressure on `(0, t_c)`
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 hgerm
  set z₀ : ℝ := min (δ / 2) (min (criticalT / 2) (1 / 200)) with hz₀
  have hz₀pos : 0 < z₀ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hz₀δ : z₀ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hz₀c : z₀ < criticalT :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hz₀s : z₀ < 1 / 100 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hnear : g =ᶠ[𝓝 z₀] reducedPressure := by
    filter_upwards [Ioo_mem_nhds hz₀pos (lt_min hz₀δ hz₀s)] with t ht
    have h1 : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    rw [hδg h1, reducedPressure_eq_series t ht.1.le (ht.2.trans_le (min_le_right _ _))]
  have hEq : Set.EqOn g reducedPressure (Set.Ioo 0 criticalT) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun t ht ↦ hg t ⟨ht.1.le, ht.2.le⟩) hOtt isPreconnected_Ioo ⟨hz₀pos, hz₀c⟩ hnear
  -- hence `ψ` coincides on `(0, K_c)` with a function `H` analytic at `K_c`
  set H : ℝ → ℝ := fun K ↦
    g (Real.tanh K ^ 2) + Real.log 2 - 3 / 2 * Real.log (1 - Real.tanh K ^ 2) with hH
  have hHeq : ∀ K ∈ Set.Ioo 0 criticalCoupling, isoPressure K = H K := by
    intro K hK'
    have hmem : Real.tanh K ^ 2 ∈ Set.Ioo 0 criticalT :=
      ⟨pow_pos (real_tanh_pos hK'.1) 2,
        pow_lt_pow_left₀ (real_tanh_lt_tanh hK'.2) (real_tanh_pos hK'.1).le two_ne_zero⟩
    have h1 := reducedPressure_tanh_sq hK'.1.le
    rw [← hEq hmem] at h1
    simp only [hH]
    linarith
  have htanh2 : AnalyticAt ℝ (fun K : ℝ ↦ Real.tanh K ^ 2) criticalCoupling :=
    (analyticAt_real_tanh criticalCoupling).pow 2
  have hHan : AnalyticAt ℝ H criticalCoupling := by
    have h1 : AnalyticAt ℝ g (Real.tanh criticalCoupling ^ 2) :=
      hg criticalT ⟨htc.le, le_rfl⟩
    have h2 : AnalyticAt ℝ (fun K : ℝ ↦ g (Real.tanh K ^ 2)) criticalCoupling :=
      AnalyticAt.comp (g := g) (f := fun K : ℝ ↦ Real.tanh K ^ 2) h1 htanh2
    have h3' : AnalyticAt ℝ (fun K : ℝ ↦ 1 - Real.tanh K ^ 2) criticalCoupling :=
      analyticAt_const.sub htanh2
    have h3 : AnalyticAt ℝ (fun K : ℝ ↦ Real.log (1 - Real.tanh K ^ 2)) criticalCoupling :=
      h3'.log (sub_pos.2 (real_tanh_sq_lt_one criticalCoupling))
    exact (h2.add analyticAt_const).sub (analyticAt_const.mul h3)
  -- so `ψ''` has a finite limit as `K ↑ K_c`, against C54
  have hderiv : deriv (deriv isoPressure) =ᶠ[𝓝[<] criticalCoupling] deriv (deriv H) := by
    filter_upwards [Ioo_mem_nhdsLT hK] with K hK'
    have h1 : isoPressure =ᶠ[𝓝 K] H := by
      filter_upwards [Ioo_mem_nhds hK'.1 hK'.2] with K' hK'' using hHeq K' hK''
    exact h1.deriv.deriv.eq_of_nhds
  have hlim : Tendsto (deriv (deriv H)) (𝓝[<] criticalCoupling)
      (𝓝 (deriv (deriv H) criticalCoupling)) :=
    hHan.deriv.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_atTop_of_tendsto_nhds (hlim.congr' hderiv.symm)
    (second_derivative_diverges_of_energyDivergence h)

end Ising3D
