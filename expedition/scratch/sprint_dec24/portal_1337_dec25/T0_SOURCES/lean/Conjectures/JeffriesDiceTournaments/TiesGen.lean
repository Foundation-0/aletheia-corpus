import Conjectures.JeffriesDiceTournaments.TiesAperiodic
import Conjectures.JeffriesDiceTournaments.TiesKb
import Mathlib.Tactic

/-!
# Jeffries dice ties: local analysis for a general kernel

`pointwise_eventually_gen` and `local_dichotomy_gen`: for a centered law `(R, q, μ)` of unit mass
and positive variance and a kernel `Kern = 2/u + k(u)` with `k` analytic, if the integrands `g n`
satisfy `g n θ = Im (i Kern(iθ) F(iθ)^n)` for `n ∈ Nset` and `θ ∈ (0, π)`, with an exponentially
small tail `∫_δ^π g n` on `Nset`, then either `Im (i Γ(i x)) = 0` for all small real `x`, or
`Imb n ≠ 0` for all large `n ∈ Nset`.
-/

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

theorem pointwise_eventually_gen (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (Kern : ℂ → ℂ)
    {w s k Γ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hsa : AnalyticAt ℂ s 0) (hw0 : w 0 = 0)
    (hwd : deriv w 0 = (c : ℂ))
    (hF : ∀ u, Fcx R q μ u = 1 + w u ^ 2) (hsw : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hk : ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 → Kern u = 2 / u + k u)
    (hpole : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
      ∀ n : ℕ, (I * Kern ((θ:ℂ) * I) * Fcx R q μ ((θ:ℂ) * I) ^ n).im =
        ((2 / Wp w θ + (fun z : ℂ => I * Γ (I * z)) (Wp w θ)) * deriv w ((θ:ℂ) * I) *
          (1 - Wp w θ ^ 2) ^ n).im := by
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwcont : ContinuousAt w 0 := hwa.continuousAt
  have hv : Tendsto (fun θ : ℝ => w ((θ:ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have := hwcont.tendsto.comp hu
    rwa [hw0] at this
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hslit := Wp_slit hc hw0 hwder
  have e1 := hu.eventually hsw
  have e2 := hu.eventually hsw.eventually_nhds
  have e3 := hu.eventually hwa.eventually_analyticAt
  have e4 := hv.eventually hsa.eventually_analyticAt
  have e5 := hv.eventually hpole
  have e6 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 2 * Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [hslit, e1, e2, e3, e4, e5, e6, self_mem_nhdsWithin] with θ h1 h2 h3 h4 h5 h6 h7 h8
  have hθ : (0:ℝ) < θ := h8
  have hwd' : HasDerivAt w (deriv w ((θ:ℂ) * I)) ((θ:ℂ) * I) := h4.differentiableAt.hasDerivAt
  refine ⟨h1, hasDerivAt_Wp hwd', fun n => ?_⟩
  set v := w ((θ:ℂ) * I) with hvdef
  have hsd : HasDerivAt s (deriv s v) v := h5.differentiableAt.hasDerivAt
  have hD := inverse_deriv_mul hwd' hsd h3
  have hvne : v ≠ 0 := by
    have : Wp w θ ≠ 0 := slitPlane_ne_zero h1
    intro h0; apply this; simp [Wp, ← hvdef, h0]
  have hexp : Complex.exp ((θ:ℂ) * I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hθI : (θ:ℂ) = 2 * Real.pi * m := by
      exact mul_right_cancel₀ Complex.I_ne_zero (by rw [hm]; ring)
    have hθr : θ = 2 * Real.pi * m := by exact_mod_cast hθI
    have hm0 : (0:ℝ) < m := by
      by_contra hneg; push Not at hneg; nlinarith [Real.pi_pos]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by exact_mod_cast hm0)
    nlinarith [Real.pi_pos]
  have hθne : (θ:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hθ.ne') Complex.I_ne_zero
  have hK : Kern ((θ:ℂ) * I) = 2 / ((θ:ℂ) * I) + k ((θ:ℂ) * I) := hk _ hθne hexp
  have hpv := h6 hvne
  rw [h2] at hpv
  have hKD : Kern ((θ:ℂ) * I) * deriv s v = 2 / v + Γ v := by rw [hK, ← hpv]
  have halg := integrand_algebra (K := Kern ((θ:ℂ) * I)) (F := Fcx R q μ ((θ:ℂ) * I))
    (D := deriv s v) (w' := deriv w ((θ:ℂ) * I)) (Γ := Γ) n hvne hKD hD (by rw [hF])
  have hW : Wp w θ = -I * v := rfl
  rw [hW, ← halg]

/-- Facts about the coordinate inverse and the pole remainder, for a general kernel. -/
def LocalFactsG (Kern : ℂ → ℂ) (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (s Γ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ AnalyticAt ℂ Γ 0 ∧
    (∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v)) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kern (s v) * deriv s v = 2 / v + Γ v) ∧
    ∃ (w : ℂ → ℂ) (c : ℝ), 0 < c ∧ AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧ deriv w 0 = (c : ℂ) ∧
      (∀ u, Fcx R q μ u = 1 + w u ^ 2) ∧ (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w (starRingEnd ℂ u) = starRingEnd ℂ (w u))

/-- Local analysis for a general kernel with principal part `2/u`. -/
theorem local_dichotomy_gen (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (Kern : ℂ → ℂ)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2)
    (hkp : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
      Kern u = 2 / u + k u)
    (Imb : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hgc : ∀ n, Continuous (g n)) (Nset : ℕ → Prop)
    (hgK : ∀ n, Nset n → ∀ (θ : ℝ), 0 < θ → θ < Real.pi →
      g n θ = (I * Kern ((θ:ℂ) * I) * Fcx R q μ ((θ:ℂ) * I) ^ n).im)
    (hImb : ∀ n, Imb n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, g n θ)
    (htail : ∀ δ : ℝ, 0 < δ → δ ≤ Real.pi → ∃ ρ K : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ K ∧
      ∀ n, Nset n → |∫ θ in δ..Real.pi, g n θ| ≤ K * ρ ^ n) :
    ∃ s Γ : ℂ → ℂ, LocalFactsG Kern R q μ s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, Nset n → Imb n ≠ 0) := by
  classical
  obtain ⟨w, s, hwa, hsa, hw0, hs0, hwd, hF, hws, hsw, hFs, hwc, hsc⟩ :=
    coordinate_for_law R q μ hsum hmean hvar
  set c := Real.sqrt ((∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hsd : HasDerivAt s (deriv s 0) (w 0) := by
    rw [hw0]; exact hsa.differentiableAt.hasDerivAt
  have hprod := inverse_deriv_mul hwder hsd hsw
  have hds0 : deriv s 0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  obtain ⟨k, hka, hkeq⟩ := hkp
  obtain ⟨Γ, hΓa, hpole⟩ := pole_part hsa hs0 hds0 hka
  have hex := exp_s_ne_one hsa hs0 hds0
  have hex' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
    exact eventually_nhdsWithin_iff.mp hex
  have hev := pointwise_eventually_gen R q μ Kern hc hwa hsa hw0 hwd hF hsw hkeq hpole
  have hfacts : LocalFactsG Kern R q μ s Γ := by
    refine ⟨hsa, hs0, hds0, hΓa, hsc, hFs, ?_, w, c, hc, hwa, hw0, hwd, hF, hws, hsw, hwc⟩
    filter_upwards [hpole, hex'] with v h1 h2 hv
    have := h2 hv
    rw [hkeq (s v) this.1 this.2, h1 hv]
  refine ⟨s, Γ, hfacts, ?_⟩
  by_cases hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0
  · exact Or.inl hvan
  refine Or.inr ?_
  set Γt : ℂ → ℂ := fun z => I * Γ (I * z) with hΓtdef
  have hΓt : AnalyticAt ℂ Γt 0 :=
    analyticAt_const.mul (hΓa.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp))
  obtain ⟨m, a, B, r0, ha, hr0, hB0, hbd⟩ := im_leading hΓt hvan
  obtain ⟨ρ0, hρ0, hanal⟩ := hΓt.exists_ball_analyticOnNhd
  have hdiff : DifferentiableOn ℂ Γt (ball 0 ρ0) := hanal.differentiableOn
  have hW0 := Wp_tendsto_zero hw0 hwa.continuousAt
  have harg := Wp_arg_tendsto hc hw0 hwder
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hW'c : ∀ᶠ θ : ℝ in 𝓝[>] 0, ContinuousAt (fun θ : ℝ => deriv w ((θ:ℂ) * I)) θ := by
    filter_upwards [hu.eventually hwa.deriv.eventually_analyticAt] with θ hθ
    exact ContinuousAt.comp (f := fun θ : ℝ => (θ:ℂ) * I) hθ.continuousAt
      (by fun_prop : Continuous (fun θ : ℝ => (θ:ℂ) * I)).continuousAt
  set rr : ℝ := min ρ0 (min r0 (1 / 2)) with hrr
  have hrrpos : 0 < rr := lt_min hρ0 (lt_min hr0 (by norm_num))
  have e1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖Wp w θ‖ < rr := by
    filter_upwards [hW0.eventually (ball_mem_nhds (0:ℂ) hrrpos)] with θ hθ
    simpa using hθ
  have e2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, |(Wp w θ).arg| ≤ Real.pi / 6 := by
    filter_upwards [harg.eventually (ball_mem_nhds (0:ℝ) (by positivity : 0 < Real.pi / 6))] with θ hθ
    rw [Real.dist_eq, sub_zero] at hθ; exact hθ.le
  have e3 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Real.pi_pos)
  have hall := hev.and (hW'c.and (e1.and (e2.and e3)))
  obtain ⟨θ1, hθ1pos, hθ1sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hθ1 : (0:ℝ) < θ1 := hθ1pos
  have hθ1m : θ1 ∈ Ioc (0:ℝ) θ1 := ⟨hθ1, le_rfl⟩
  have hWd : ∀ θ ∈ Ioc 0 θ1, HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ :=
    fun θ hθ => (hθ1sub hθ).1.2.1
  have hW'cont : ContinuousOn (fun θ : ℝ => deriv w ((θ:ℂ) * I)) (Ioc 0 θ1) :=
    fun θ hθ => (hθ1sub hθ).2.1.continuousWithinAt
  have hnorm : ∀ θ ∈ Ioc 0 θ1, ‖Wp w θ‖ < rr := fun θ hθ => (hθ1sub hθ).2.2.1
  have hball : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ ball (0:ℂ) ρ0 := fun θ hθ => by
    rw [mem_ball_zero_iff]; exact lt_of_lt_of_le (hnorm θ hθ) (min_le_left _ _)
  have hslit : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ slitPlane := fun θ hθ => (hθ1sub hθ).1.1
  set r : ℝ := ‖Wp w θ1‖ with hrdef
  have hrpos : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 hθ1m))
  have hrrr : r < rr := hnorm θ1 hθ1m
  have hrρ : r < ρ0 := lt_of_lt_of_le hrrr (min_le_left _ _)
  have hrr0 : r < r0 := lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_left _ _))
  have hrhalf : r ≤ 1 / 2 :=
    (lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_right _ _))).le
  have hα : |(Wp w θ1).arg| ≤ Real.pi / 6 := (hθ1sub hθ1m).2.2.2.1
  have hθ1π : θ1 < Real.pi := (hθ1sub hθ1m).2.2.2.2
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono (fun τ hτ => by
      rw [mem_sphere_zero_iff_norm] at hτ
      rw [mem_ball_zero_iff, hτ]; exact hrρ))
  have hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg := fun τ hτ => hCg τ (by rwa [mem_sphere_zero_iff_norm])
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hG r (by simp [abs_of_pos hrpos]))
  have hloc : ∀ n : ℕ, ∃ Q : ℝ, |Q| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n ∧
      (Nset n → (∫ θ in (0:ℝ)..θ1, g n θ) =
        (∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q) := by
    intro n
    by_cases hN : Nset n
    swap
    · refine ⟨0, ?_, fun h => absurd h hN⟩
      rw [abs_zero]
      have : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
      positivity
    have hgW : ∀ θ ∈ Ioc 0 θ1, g n θ = ((2 / Wp w θ + Γt (Wp w θ)) *
        deriv w ((θ:ℂ) * I) * (1 - Wp w θ ^ 2) ^ n).im := by
      intro θ hθ
      have hθpos : 0 < θ := hθ.1
      rw [hgK n hN θ hθpos (lt_of_le_of_lt hθ.2 hθ1π)]
      exact (hθ1sub hθ).1.2.2 n
    obtain ⟨Q, hQa, hQb⟩ := local_decomposition hdiff n hθ1 hWd hW'cont hball hslit hW0 harg
      hrhalf hα hG (hgc n) hgW
    exact ⟨Q, hQa, fun _ => hQb⟩
  choose Q hQ1 hQ2 using hloc
  obtain ⟨ρt, Kt, hρt0, hρt1, hKt, htl⟩ := htail θ1 hθ1 hθ1π.le
  set T : ℕ → ℝ := fun n => if Nset n then ∫ θ in θ1..Real.pi, g n θ else 0 with hT
  have hdec : ∀ n : ℕ, Nset n → Imb n = (1 / Real.pi) *
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (Q n + T n)) := by
    intro n hN
    rw [hImb n]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hgc n).intervalIntegrable (μ := MeasureTheory.volume) 0 θ1)
      ((hgc n).intervalIntegrable (μ := MeasureTheory.volume) θ1 Real.pi)
    rw [← hsplit, hQ2 n hN]
    simp only [hT, hN, ↓reduceIte]; ring
  set ρ : ℝ := max (1 - 3 / 8 * r ^ 2) ρt with hρdef
  have hρ0 : 0 ≤ ρ := le_trans hρt0 (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (by nlinarith [sq_nonneg r]) hρt1
  have hq0 : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hE : ∀ n : ℕ, |Q n + T n| ≤ (|(Wp w θ1).arg| * (2 + Cg * r) + Kt) * ρ ^ n := by
    intro n
    have h1 := hQ1 n
    have h3 : (1 - 3 / 8 * r ^ 2) ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
    have h4 : ρt ^ n ≤ ρ ^ n := pow_le_pow_left₀ hρt0 (le_max_right _ _) n
    have hk1 : 0 ≤ |(Wp w θ1).arg| * (2 + Cg * r) := by positivity
    have hT' : |T n| ≤ Kt * ρ ^ n := by
      by_cases hN : Nset n
      · simp only [hT, hN, ↓reduceIte]
        exact (htl n hN).trans (mul_le_mul_of_nonneg_left h4 hKt)
      · simp only [hT, hN, ↓reduceIte, abs_zero]
        positivity
    calc |Q n + T n| ≤ |Q n| + |T n| := abs_add_le _ _
      _ ≤ |(Wp w θ1).arg| * (2 + Cg * r) * ρ ^ n + Kt * ρ ^ n := by
        apply add_le_add
        · calc |Q n| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := h1
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk1
        · exact hT'
      _ = _ := by ring
  have hcont : ContinuousOn (fun η : ℝ => (Γt (η : ℂ)).im) (Icc 0 r) := by
    have : ContinuousOn (fun η : ℝ => Γt (η : ℂ)) (Icc 0 r) :=
      hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun η hη => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
        exact lt_of_le_of_lt hη.2 hrρ)
    exact Complex.continuous_im.comp_continuousOn this
  have hfin := eventually_ne_zero_of_leading (h := fun η : ℝ => (Γt (η : ℂ)).im) (m := m) (a := a)
    (B := B) (r := r) ha hrpos (by linarith) hcont
    (fun η hη => hbd η ⟨hη.1, le_trans hη.2 hrr0.le⟩) (fun n => Q n + T n) hρ0 hρ1 hE
  filter_upwards [hfin] with n hn hN
  rw [hdec n hN]
  exact mul_ne_zero (by positivity) hn

end JeffriesDiceTournaments.Ties
