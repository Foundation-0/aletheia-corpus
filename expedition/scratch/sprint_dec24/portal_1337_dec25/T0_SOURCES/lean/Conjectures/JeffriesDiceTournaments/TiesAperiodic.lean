import Conjectures.JeffriesDiceTournaments.TiesPointwise
import Conjectures.JeffriesDiceTournaments.TiesLocal
import Conjectures.JeffriesDiceTournaments.TiesLeading
import Conjectures.JeffriesDiceTournaments.TiesEndgame
import Conjectures.JeffriesDiceTournaments.TiesTailBound
import Conjectures.JeffriesDiceTournaments.Ties
import Conjectures.JeffriesDiceTournaments.TiesVanishB
import Mathlib.Tactic

/-!
# Jeffries dice ties: the aperiodic centered dichotomy

`aperiodic_dichotomy`: for a finitely supported law `p` with unit mass, mean `0`, positive
variance and aperiodic support, there is an analytic `Γ` at `0` (the regular part of the kernel in
the coordinate `F = 1 + w²`) such that either `Im (i Γ(i x)) = 0` for all small real `x`
(all even Taylor coefficients of `Γt` vanish) or `imbalance S p n ≠ 0` for all large `n`.
-/

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

/-- Facts about the coordinate inverse `s` and the pole remainder `Γ`. -/
def LocalFacts (S : Finset ℤ) (p : ℤ → ℝ) (s Γ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ AnalyticAt ℂ Γ 0 ∧
    (∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v)) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), Fcx S p 0 (s v) = 1 + v ^ 2) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v)

/-- Data of the local analysis: coordinates and the analytic pole remainder `Γ`. -/
theorem local_data (S : Finset ℤ) (p : ℤ → ℝ) (hsum : ∑ z ∈ S, p z = 1)
    (hmean : ∑ z ∈ S, z * p z = 0) (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) :
    ∃ (w s Γ : ℂ → ℂ) (c : ℝ), 0 < c ∧ AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ Γ 0 ∧ w 0 = 0 ∧
      deriv w 0 = (c : ℂ) ∧
      (∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
        ∀ n : ℕ, (Real.cos (θ / 2) / Real.sin (θ / 2)) * (phi S p θ ^ n).im =
          ((2 / Wp w θ + (fun z : ℂ => I * Γ (I * z)) (Wp w θ)) * deriv w ((θ:ℂ) * I) *
            (1 - Wp w θ ^ 2) ^ n).im) ∧ LocalFacts S p s Γ := by
  have hmean' : ∑ y ∈ S, p y * ((y : ℝ) - 0) = 0 := by
    have : ∑ y ∈ S, p y * ((y : ℝ) - 0) = ∑ z ∈ S, (z:ℝ) * p z := by
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this]; exact_mod_cast hmean
  have hvar' : 0 < ∑ y ∈ S, p y * ((y : ℝ) - 0) ^ 2 := by simpa using hvar
  obtain ⟨w, s, hwa, hsa, hw0, hs0, hwd, hF, hws, hsw, hFs, hwc, hsc⟩ :=
    coordinate_for_law S p 0 hsum hmean' hvar'
  set c := Real.sqrt ((∑ y ∈ S, p y * ((y : ℝ) - 0) ^ 2) / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hsd : HasDerivAt s (deriv s 0) (w 0) := by
    rw [hw0]; exact hsa.differentiableAt.hasDerivAt
  have hprod := inverse_deriv_mul hwder hsd hsw
  have hds0 : deriv s 0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  obtain ⟨k, hka, hkeq⟩ := Kc_pole
  obtain ⟨Γ, hΓa, hpole⟩ := pole_part hsa hs0 hds0 hka
  have hex := exp_s_ne_one hsa hs0 hds0
  have hex' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
    exact eventually_nhdsWithin_iff.mp hex
  refine ⟨w, s, Γ, c, hc, hwa, hΓa, hw0, hwd,
    pointwise_eventually S p hc hwa hsa hw0 hwd hF hsw hkeq hpole,
    hsa, hs0, hds0, hΓa, hsc, hFs, ?_⟩
  filter_upwards [hpole, hex'] with v h1 h2 hv
  have := h2 hv
  rw [hkeq (s v) this.1 this.2, h1 hv] 

/-- Continuity of the integrand `θ ↦ E[Z(S_n, θ)]`. -/
theorem continuous_EZ (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    Continuous (fun θ : ℝ => E S p n (fun m => Z m θ)) := by
  unfold E
  exact continuous_finsetSum _ (fun f _ => continuous_const.mul (continuous_Z _))

/-- Dichotomy for aperiodic centered laws. -/
theorem aperiodic_dichotomy (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) (hap : Aperiodic S p) :
    ∃ s Γ : ℂ → ℂ, LocalFacts S p s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0) := by
  obtain ⟨w, s, Γ, c, hc, hwa, hΓa, hw0, hwd, hev, hfacts⟩ := local_data S p hsum hmean hvar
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
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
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
  have hθ1π : θ1 ≤ Real.pi := (hθ1sub hθ1m).2.2.2.2.le
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono (fun τ hτ => by
      rw [mem_sphere_zero_iff_norm] at hτ
      rw [mem_ball_zero_iff, hτ]; exact hrρ))
  have hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg := fun τ hτ => hCg τ (by rwa [mem_sphere_zero_iff_norm])
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hG r (by simp [abs_of_pos hrpos]))
  have hloc : ∀ n : ℕ, ∃ Q : ℝ, |Q| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n ∧
      (∫ θ in (0:ℝ)..θ1, E S p n (fun m => Z m θ)) =
        (∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q := by
    intro n
    refine local_decomposition hdiff n hθ1 hWd hW'cont hball hslit hW0 harg hrhalf hα hG
      (continuous_EZ S p n) (fun θ hθ => ?_)
    have hθpos : 0 < θ := hθ.1
    have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hθ.2, (hθ1sub hθ1m).2.2.2.2])).ne'
    rw [E_Z_eq S p n θ hsin, E_sin_eq_im]
    exact (hθ1sub hθ).1.2.2 n
  choose Q hQ1 hQ2 using hloc
  have hsep : ∀ θ ∈ Icc θ1 Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I) :=
    fun θ hθ => sep_of_aperiodic hsum hap (lt_of_lt_of_le hθ1 hθ.1)
      (by linarith [hθ.2, Real.pi_pos])
  obtain ⟨ρt, hρt0, hρt1, htail⟩ := tail_bound hn hsum hθ1 hθ1π hsep
  set T : ℕ → ℝ := fun n => ∫ θ in θ1..Real.pi, (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          E S p n (fun m => Real.sin (m * θ)) with hT
  have hdec : ∀ n : ℕ, imbalance S p n = (1 / Real.pi) *
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (Q n + T n)) := by
    intro n
    rw [imbalance_eq_integral]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_EZ S p n).intervalIntegrable (μ := MeasureTheory.volume) 0 θ1)
      ((continuous_EZ S p n).intervalIntegrable (μ := MeasureTheory.volume) θ1 Real.pi)
    rw [← hsplit, hQ2 n]
    have : ∫ θ in θ1..Real.pi, E S p n (fun m => Z m θ) = T n := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hθ1π] at hθ
      have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos])).ne'
      exact E_Z_eq S p n θ hsin
    rw [this]; ring
  set ρ : ℝ := max (1 - 3 / 8 * r ^ 2) ρt with hρdef
  have hρ0 : 0 ≤ ρ := le_trans hρt0 (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (by nlinarith [sq_nonneg r]) hρt1
  have hq0 : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hE : ∀ n : ℕ, |Q n + T n| ≤ (|(Wp w θ1).arg| * (2 + Cg * r) + (Real.pi - θ1) / Real.sin (θ1 / 2)) *
      ρ ^ n := by
    intro n
    have h1 := hQ1 n
    have h2 := htail n
    have h3 : (1 - 3 / 8 * r ^ 2) ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
    have h4 : ρt ^ n ≤ ρ ^ n := pow_le_pow_left₀ hρt0 (le_max_right _ _) n
    have hk1 : 0 ≤ |(Wp w θ1).arg| * (2 + Cg * r) := by positivity
    have hk2 : 0 ≤ (Real.pi - θ1) / Real.sin (θ1 / 2) := by
      apply div_nonneg (by linarith)
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
    calc |Q n + T n| ≤ |Q n| + |T n| := abs_add_le _ _
      _ ≤ |(Wp w θ1).arg| * (2 + Cg * r) * ρ ^ n + (Real.pi - θ1) / Real.sin (θ1 / 2) * ρ ^ n := by
        apply add_le_add
        · calc |Q n| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := h1
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk1
        · calc |T n| ≤ (Real.pi - θ1) / Real.sin (θ1 / 2) * ρt ^ n := h2
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 hk2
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
  filter_upwards [hfin] with n hn
  rw [hdec n]
  exact mul_ne_zero (by positivity) hn

end JeffriesDiceTournaments.Ties
