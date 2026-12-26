import Conjectures.JeffriesDiceTournaments.TiesBridge
import Conjectures.JeffriesDiceTournaments.TiesVanishB
import Mathlib.Tactic

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- Abstract form of `R_even`: any `N` with `N(0)=0`, `N'(0)≠0` and `v N' = N (1 + vΓ/2)`. -/
theorem R_even_abs {N Γ : ℂ → ℂ} (hNa : AnalyticAt ℂ N 0) (hN0 : N 0 = 0)
    (hdN0 : deriv N 0 ≠ 0) (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hode0 : ∀ᶠ v in 𝓝[≠] (0:ℂ), v * deriv N v = N v * (1 + v * Γ v / 2)) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 ≠ 0 ∧ (∀ v, N v = v * R v) ∧
      ∀ᶠ v in 𝓝 (0:ℂ), R (-v) = R v := by
  obtain ⟨R, hRa, hR0, hNR⟩ := exists_divisor hNa hN0
  have hR0' : R 0 ≠ 0 := by rw [hR0]; exact hdN0
  refine ⟨R, hRa, hR0', hNR, ?_⟩
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), deriv R v = R v * Γ v / 2 := by
    filter_upwards [nhdsWithin_le_nhds hRa.eventually_analyticAt, hode0,
      self_mem_nhdsWithin] with v hRv hodev hv
    have hR' : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt N (1 * R v + v * deriv R v) v := by
      have := (hasDerivAt_id v).mul hR'
      have e : N = fun x => id x * R x := funext hNR
      rw [e]; exact this
    rw [h2.deriv, hNR v] at hodev
    have hv' : v ≠ 0 := hv
    have : v * (v * deriv R v - v * (R v * Γ v / 2)) = 0 := by linear_combination hodev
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



/-- The half-shift transform `tanh (s/4)`. -/
noncomputable def Mh (s : ℂ → ℂ) (v : ℂ) : ℂ :=
  (Complex.exp (s v / 2) - 1) / (Complex.exp (s v / 2) + 1)

theorem analyticAt_Mh {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) :
    AnalyticAt ℂ (Mh s) 0 := by
  unfold Mh
  have h1 : AnalyticAt ℂ (fun v => Complex.exp (s v / 2)) 0 :=
    analyticAt_cexp.comp (hsa.div analyticAt_const (by norm_num))
  refine (h1.sub analyticAt_const).div (h1.add analyticAt_const) ?_
  simp [hs0]

theorem hasDerivAt_Mh {s : ℂ → ℂ} {v : ℂ} (hs : HasDerivAt s (deriv s v) v)
    (hne : Complex.exp (s v / 2) + 1 ≠ 0) :
    HasDerivAt (Mh s) (Complex.exp (s v / 2) * deriv s v / (Complex.exp (s v / 2) + 1) ^ 2) v := by
  unfold Mh
  have hP := (hs.div_const 2).cexp
  have := (hP.sub_const 1).div (hP.add_const 1) hne
  refine this.congr_deriv ?_
  field_simp
  ring

theorem Mh_ode {s Γ : ℂ → ℂ} {v : ℂ} (_hs : HasDerivAt s (deriv s v) v) (hv : v ≠ 0)
    (hex : Complex.exp (s v) ≠ 1)
    (hG : Kb (1 / 2) (s v) * deriv s v = 2 / v + Γ v) :
    v * (Complex.exp (s v / 2) * deriv s v / (Complex.exp (s v / 2) + 1) ^ 2) =
      Mh s v * (1 + v * Γ v / 2) := by
  set P := Complex.exp (s v / 2) with hP
  have hPne : P ≠ 0 := Complex.exp_ne_zero _
  have hsq : Complex.exp (s v) = P ^ 2 := by
    rw [hP, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at hex
  have hden : P ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hex
  have hP1 : P + 1 ≠ 0 := by
    intro h; apply hden
    have : P = -1 := by linear_combination h
    rw [this]; ring
  have hP2 : P - 1 ≠ 0 := by
    intro h; apply hden
    have : P = 1 := by linear_combination h
    rw [this]; ring
  have hinv : Complex.exp (-((1 / 2 : ℝ) : ℂ) * s v) = P⁻¹ := by
    rw [hP, ← Complex.exp_neg]; congr 1; push_cast; ring
  unfold Kb Kc at hG
  rw [hinv, hsq] at hG
  simp only [ne_eq, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, ite_true] at hG
  have hΓ : Γ v = (((P ^ 2 + 1) / (P ^ 2 - 1) + 1) * P⁻¹) * deriv s v - 2 / v := by
    linear_combination -hG
  unfold Mh
  rw [← hP, hΓ]
  field_simp
  ring

theorem s_odd_half {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kb (1 / 2) (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
  have hMa := analyticAt_Mh hsa hs0
  have hM0 : Mh s 0 = 0 := by simp [Mh, hs0]
  have hdM0 : deriv (Mh s) 0 ≠ 0 := by
    have := hasDerivAt_Mh (s := s) (v := 0) hsa.differentiableAt.hasDerivAt (by simp [hs0])
    rw [this.deriv]
    simp [hs0]
    exact hds0
  have hex := exp_s_ne_one hsa hs0 hds0
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), v * deriv (Mh s) v = Mh s v * (1 + v * Γ v / 2) := by
    filter_upwards [nhdsWithin_le_nhds hsa.eventually_analyticAt, nhdsWithin_le_nhds hG, hex,
      self_mem_nhdsWithin] with v hsv hGv hexv hv
    have hs' : HasDerivAt s (deriv s v) v := hsv.differentiableAt.hasDerivAt
    have hv' : v ≠ 0 := hv
    have hP1 : Complex.exp (s v / 2) + 1 ≠ 0 := by
      intro h
      apply hexv.2
      have : Complex.exp (s v / 2) = -1 := by linear_combination h
      have hsq : Complex.exp (s v) = Complex.exp (s v / 2) ^ 2 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hsq, this]; norm_num
    rw [(hasDerivAt_Mh hs' hP1).deriv]
    exact Mh_ode hs' hv' hexv.2 (hGv hv')
  obtain ⟨R, hRa, hR0, hMR, hReven⟩ := R_even_abs hMa hM0 hdM0 hΓ hodd hode
  have hsmall : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 / 2 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  filter_upwards [hReven, hsmall, hneg.eventually hsmall] with v hR h1 h2
  have hN : Mh s (-v) = -Mh s v := by
    rw [hMR, hMR, hR]; ring
  set X := Complex.exp (s v / 2) with hX
  set Y := Complex.exp (s (-v) / 2) with hY
  have hsqx : ∀ (t : ℂ), ‖t‖ < 1 / 2 → Complex.exp (t / 2) + 1 ≠ 0 := by
    intro t ht h
    have hE : Complex.exp (t / 2) = -1 := by linear_combination h
    have hsq : Complex.exp t = Complex.exp (t / 2) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Complex.exp t = 1 := by rw [hsq, hE]; norm_num
    have hz : t = 0 := by
      by_contra hne
      exact exp_ne_one_small hne (by linarith) h1
    rw [hz] at hE
    simp at hE
    norm_num at hE
  have hXne : X + 1 ≠ 0 := hsqx _ h1
  have hYne : Y + 1 ≠ 0 := hsqx _ h2
  unfold Mh at hN
  rw [← hX, ← hY] at hN
  have hXY : X * Y = 1 := by
    field_simp at hN
    linear_combination hN / 2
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
