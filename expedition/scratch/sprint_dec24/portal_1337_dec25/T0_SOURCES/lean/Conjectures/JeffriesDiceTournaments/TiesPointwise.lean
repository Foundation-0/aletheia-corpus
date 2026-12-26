import Conjectures.JeffriesDiceTournaments.TiesAxis
import Conjectures.JeffriesDiceTournaments.TiesAlgebra
import Conjectures.JeffriesDiceTournaments.TiesKernel
import Conjectures.JeffriesDiceTournaments.TiesWPath
import Conjectures.JeffriesDiceTournaments.TiesIntegral
import Mathlib.Tactic

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem pointwise_eventually (S : Finset ℤ) (p : ℤ → ℝ) {w s k Γ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hsa : AnalyticAt ℂ s 0) (hw0 : w 0 = 0)
    (hwd : deriv w 0 = (c : ℂ))
    (hF : ∀ u, Fcx S p 0 u = 1 + w u ^ 2) (hsw : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hk : ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 → Kc u = 2 / u + k u)
    (hpole : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
      ∀ n : ℕ, (Real.cos (θ / 2) / Real.sin (θ / 2)) * (phi S p θ ^ n).im =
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
  have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith)).ne'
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
  have hK : Kc ((θ:ℂ) * I) = 2 / ((θ:ℂ) * I) + k ((θ:ℂ) * I) := hk _ hθne hexp
  have hpv := h6 hvne
  rw [h2] at hpv
  have hKD : Kc ((θ:ℂ) * I) * deriv s v = 2 / v + Γ v := by rw [hK, ← hpv]
  have halg := integrand_algebra (K := Kc ((θ:ℂ) * I)) (F := Fcx S p 0 ((θ:ℂ) * I)) (D := deriv s v)
    (w' := deriv w ((θ:ℂ) * I)) (Γ := Γ) n hvne hKD hD (by rw [hF])
  have hcot := I_mul_Kc θ hsin
  rw [← phi_eq_Fcx] at halg
  rw [hcot] at halg
  have hW : Wp w θ = -I * v := rfl
  rw [hW]
  rw [← halg]
  rw [Complex.im_ofReal_mul]

end JeffriesDiceTournaments.Ties
