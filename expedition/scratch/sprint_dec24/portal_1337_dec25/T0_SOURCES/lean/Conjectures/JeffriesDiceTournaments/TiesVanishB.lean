import Conjectures.JeffriesDiceTournaments.TiesPole
import Conjectures.JeffriesDiceTournaments.TiesVanishA
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- `N v = exp (s v / 2) - exp (-(s v) / 2)`. -/
noncomputable def Nf (s : ℂ → ℂ) (v : ℂ) : ℂ := Complex.exp (s v / 2) - Complex.exp (-(s v) / 2)

theorem hasDerivAt_Nf {s : ℂ → ℂ} {v : ℂ} (hs : HasDerivAt s (deriv s v) v) :
    HasDerivAt (Nf s) ((Complex.exp (s v / 2) + Complex.exp (-(s v) / 2)) * deriv s v / 2) v := by
  unfold Nf
  have h1 := (hs.div_const 2).cexp
  have h2 := ((hs.neg).div_const 2).cexp
  have := h1.sub h2
  simp only [Pi.neg_apply] at this
  convert this using 1
  ring

theorem analyticAt_Nf {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) : AnalyticAt ℂ (Nf s) 0 := by
  unfold Nf
  have h1 : AnalyticAt ℂ (fun v => s v / 2) 0 := hs.div analyticAt_const (by norm_num)
  have h2 : AnalyticAt ℂ (fun v => -(s v) / 2) 0 := hs.neg.div analyticAt_const (by norm_num)
  exact (analyticAt_cexp.comp h1).sub (analyticAt_cexp.comp h2)

/-- ODE for `N`: `v N'(v) = N(v) (1 + v Γ(v)/2)`. -/
theorem Nf_ode {s Γ : ℂ → ℂ} {v : ℂ} (_hs : HasDerivAt s (deriv s v) v) (hv : v ≠ 0)
    (hex : Complex.exp (s v) ≠ 1)
    (hG : Kc (s v) * deriv s v = 2 / v + Γ v) :
    v * ((Complex.exp (s v / 2) + Complex.exp (-(s v) / 2)) * deriv s v / 2) =
      Nf s v * (1 + v * Γ v / 2) := by
  set E := Complex.exp (s v / 2) with hE
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-(s v) / 2) = E⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hsq : Complex.exp (s v) = E ^ 2 := by
    rw [hE, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at hex
  have hden : E ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hex
  unfold Kc at hG
  rw [hsq] at hG
  unfold Nf
  rw [hinv]
  rw [← hE]
  have hN : E - E⁻¹ ≠ 0 := by
    intro h
    apply hden
    have : E ^ 2 - 1 = E * (E - E⁻¹) := by field_simp
    rw [this, h, mul_zero]
  field_simp at hG ⊢
  exact hG

/-- Small nonzero values of `s` have `exp (s v) ≠ 1`. -/
theorem exp_s_ne_one {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0) :
    ∀ᶠ v in 𝓝[≠] (0:ℂ), s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
  obtain ⟨q, hqa, hq0, hsq⟩ := exists_divisor hsa hs0
  have hq0' : q 0 ≠ 0 := by rw [hq0]; exact hds0
  have h1 : ∀ᶠ v in 𝓝 (0:ℂ), q v ≠ 0 := hqa.continuousAt.eventually_ne hq0'
  have h2 : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with v hq hn hv
  have : s v ≠ 0 := by rw [hsq v]; exact mul_ne_zero hv hq
  exact ⟨this, exp_ne_one_small this hn⟩

theorem R_even {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 ≠ 0 ∧ (∀ v, Nf s v = v * R v) ∧
      ∀ᶠ v in 𝓝 (0:ℂ), R (-v) = R v := by
  have hN0 : Nf s 0 = 0 := by simp [Nf, hs0]
  obtain ⟨R, hRa, hR0, hNR⟩ := exists_divisor (analyticAt_Nf hsa) hN0
  have hdN0 : deriv (Nf s) 0 = deriv s 0 := by
    have := hasDerivAt_Nf (s := s) (v := 0) hsa.differentiableAt.hasDerivAt
    rw [this.deriv]; simp [hs0]; ring
  have hR0' : R 0 ≠ 0 := by rw [hR0, hdN0]; exact hds0
  refine ⟨R, hRa, hR0', hNR, ?_⟩
  -- the ODE for R on a punctured neighbourhood
  have hex := exp_s_ne_one hsa hs0 hds0
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), deriv R v = R v * Γ v / 2 := by
    filter_upwards [nhdsWithin_le_nhds hsa.eventually_analyticAt,
      nhdsWithin_le_nhds hRa.eventually_analyticAt, nhdsWithin_le_nhds hG, hex,
      self_mem_nhdsWithin] with v hsv hRv hGv hexv hv
    have hs' : HasDerivAt s (deriv s v) v := hsv.differentiableAt.hasDerivAt
    have hR' : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h1 := hasDerivAt_Nf hs'
    have h2 : HasDerivAt (Nf s) (1 * R v + v * deriv R v) v := by
      have := (hasDerivAt_id v).mul hR'
      have e : Nf s = fun x => id x * R x := funext hNR
      rw [e]; exact this
    have hder := h1.unique h2
    have hode := Nf_ode hs' hv hexv.2 (hGv hv)
    rw [hder, hNR v] at hode
    have hv' : v ≠ 0 := hv
    have : v * (v * deriv R v - v * (R v * Γ v / 2)) = 0 := by linear_combination hode
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv'
    · have : v * (deriv R v - R v * Γ v / 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hv'
      · linear_combination h'
  have hodeN : ∀ᶠ v in 𝓝 (0:ℂ), deriv R v = R v * Γ v / 2 := by
    have hd : AnalyticAt ℂ (fun v => deriv R v - R v * Γ v / 2) 0 :=
      hRa.deriv.sub ((hRa.mul hΓ).div analyticAt_const (by norm_num))
    rcases hd.eventually_eq_zero_or_eventually_ne_zero with h | h
    · filter_upwards [h] with v hv; linear_combination hv
    · exfalso
      obtain ⟨v, h1, h2⟩ := (h.and hode).exists
      exact h1 (by linear_combination h2)
  have hRne : ∀ᶠ v in 𝓝 (0:ℂ), R v ≠ 0 := hRa.continuousAt.eventually_ne hR0'
  have hall := hRa.eventually_analyticAt.and (hRne.and (hodeN.and hodd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hneg : ∀ v ∈ ball (0:ℂ) ε, -v ∈ ball (0:ℂ) ε := fun v hv => by
    simpa using hv
  have hder : ∀ v ∈ ball (0:ℂ) ε, HasDerivAt (fun x => R (-x) / R x) 0 v := by
    intro v hv
    obtain ⟨hRv, hRnv, hodev, hoddv⟩ := hball v hv
    obtain ⟨hRv', hRnv', hodev', -⟩ := hball (-v) (hneg v hv)
    have h1 : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt R (deriv R (-v)) (-v) := hRv'.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun x => R (-x)) (deriv R (-v) * (-1)) v :=
      (h2.scomp v (hasDerivAt_neg v)).congr_deriv (by rw [smul_eq_mul]; ring)
    have h4 := h3.div h1 hRnv
    refine h4.congr_deriv ?_
    rw [hodev, hodev', hoddv]
    field_simp
    ring
  have h00 : (0:ℂ) ∈ ball (0:ℂ) ε := mem_ball_self hε
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with v hv
  have := (Metric.isOpen_ball (x := (0:ℂ)) (ε := ε)).is_const_of_deriv_eq_zero
    (f := fun x => R (-x) / R x) (convex_ball (0:ℂ) ε).isPreconnected
    (fun v hv => (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hder v hv).deriv) hv h00
  simp only [neg_zero, div_self hR0'] at this
  have hRv : R v ≠ 0 := (hball v hv).2.1
  field_simp at this
  exact this

theorem s_odd {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
  obtain ⟨R, hRa, hR0, hNR, hReven⟩ := R_even hsa hs0 hds0 hΓ hodd hG
  have hsmall : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 / 2 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  filter_upwards [hReven, hsmall, hneg.eventually hsmall] with v hR h1 h2
  have hN : Nf s (-v) = -Nf s v := by
    rw [hNR, hNR, hR]; ring
  set X := Complex.exp (s v / 2) with hX
  set Y := Complex.exp (s (-v) / 2) with hY
  have hXne : X ≠ 0 := Complex.exp_ne_zero _
  have hYne : Y ≠ 0 := Complex.exp_ne_zero _
  have hXi : Complex.exp (-(s v) / 2) = X⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hYi : Complex.exp (-(s (-v)) / 2) = Y⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  unfold Nf at hN
  rw [hXi, hYi] at hN
  have hfac : (X + Y) * (X * Y - 1) = 0 := by
    field_simp at hN
    linear_combination hN
  have hXYne : X + Y ≠ 0 := by
    intro h
    have hYX : Y = -X := by linear_combination h
    have h1' : Complex.exp (s (-v) - s v) = 1 := by
      have : Complex.exp (s (-v) - s v) = (Y / X) ^ 2 := by
        rw [div_pow, hX, hY, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_sub]; congr 1; push_cast; ring
      rw [this, hYX]; field_simp
    have hsm : ‖s (-v) - s v‖ < 1 := by
      calc ‖s (-v) - s v‖ ≤ ‖s (-v)‖ + ‖s v‖ := norm_sub_le _ _
        _ < 1 := by linarith
    have hz : s (-v) - s v = 0 := by
      by_contra hne
      exact exp_ne_one_small hne hsm h1'
    have : Y = X := by
      rw [hX, hY]; congr 1
      have : s (-v) = s v := by linear_combination hz
      rw [this]
    rw [this] at hYX
    have : X = 0 := by linear_combination hYX / 2
    exact hXne this
  have hXY : X * Y = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hXYne
    · linear_combination h
  have hexp : Complex.exp ((s v + s (-v)) / 2) = 1 := by
    rw [← hXY, hX, hY, ← Complex.exp_add]; congr 1; ring
  have hsm : ‖(s v + s (-v)) / 2‖ < 1 := by
    rw [norm_div]
    have : ‖s v + s (-v)‖ ≤ ‖s v‖ + ‖s (-v)‖ := norm_add_le _ _
    have h2' : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2']; linarith
  have hz : (s v + s (-v)) / 2 = 0 := by
    by_contra hne
    exact exp_ne_one_small hne hsm hexp
  linear_combination 2 * hz

end JeffriesDiceTournaments.Ties
