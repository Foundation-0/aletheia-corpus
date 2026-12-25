import Conjectures.JeffriesDiceTournaments.TiesPole
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

theorem exp_ne_one_small {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 1) : Complex.exp u ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hu0 hm
  have : ‖u‖ = |(m:ℝ)| * (2 * Real.pi) := by
    rw [hm, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_mul]
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have h1 : (1:ℝ) ≤ |(m:ℝ)| := by
    have : (1:ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

theorem Kc_conj (u : ℂ) : Kc (conj u) = conj (Kc u) := by
  unfold Kc
  rw [map_div₀, map_add, map_sub, ← Complex.exp_conj, map_one]

/-- Derivative of a conjugation-symmetric function. -/
theorem deriv_conj_symm {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (conj v) = conj (s v)) :
    ∀ᶠ v in 𝓝 (0:ℂ), deriv s (conj v) = conj (deriv s v) := by
  have hconj : Tendsto (fun v : ℂ => conj v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hsa.eventually_analyticAt, hconj.eventually hc.eventually_nhds] with v hv hcv
  have hd : HasDerivAt s (deriv s v) v := hv.differentiableAt.hasDerivAt
  have h1 := hd.conj_conj
  have h2 : (conj ∘ s ∘ conj) =ᶠ[𝓝 (conj v)] s := by
    filter_upwards [hcv] with x hx
    simp only [Function.comp, hx, Complex.conj_conj]
  exact (h1.congr_of_eventuallyEq h2.symm).deriv

theorem Gamma_conj {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (conj v) = conj (s v))
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (conj v) = conj (Γ v) := by
  have hconj : Tendsto (fun v : ℂ => conj v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hG, hconj.eventually hG, hc, deriv_conj_symm hsa hc] with v h1 h2 h3 h4 hv
  have hv' : conj v ≠ 0 := by simpa using hv
  have e1 := h1 hv
  have e2 := h2 hv'
  rw [h3, h4, Kc_conj] at e2
  have : Γ v = Kc (s v) * deriv s v - 2 / v := by linear_combination -e1
  have h5 : Γ (conj v) = conj (Kc (s v)) * conj (deriv s v) - 2 / conj v := by
    linear_combination -e2
  rw [h5, this]; simp [map_sub, map_mul, map_div₀, map_ofNat]

theorem Gamma_odd {Γ : ℂ → ℂ} (hΓ : AnalyticAt ℂ Γ 0)
    (hΓc : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (conj v) = conj (Γ v))
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) :
    ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = - Γ v := by
  have hGe : AnalyticAt ℂ (fun v => Γ v + Γ (-v)) 0 :=
    hΓ.add (hΓ.comp_of_eq (analyticAt_id.neg) (by simp))
  have hu : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => I * (x : ℂ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero : ∀ᶠ x : ℝ in 𝓝[≠] 0, Γ (I * (x : ℂ)) + Γ (-(I * (x : ℂ))) = 0 := by
    filter_upwards [hu.eventually hΓc, eventually_nhdsWithin_of_eventually_nhds hvan,
      self_mem_nhdsWithin] with x h1 h2 h3
    have hx : (x:ℂ) ≠ 0 := by exact_mod_cast h3
    have hne : I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hx
    have e := h1 hne
    have hcj : conj (I * (x : ℂ)) = -(I * (x : ℂ)) := by simp [Complex.conj_ofReal]
    rw [hcj] at e
    rw [e]
    have hre : (Γ (I * (x:ℂ))).re = 0 := by simpa using h2
    apply Complex.ext <;> simp [hre]
  rcases hGe.eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h] with v hv
    simpa using (eq_neg_of_add_eq_zero_right hv)
  · exfalso
    have hu' : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx)
    have := (hu'.eventually h).and hzero
    obtain ⟨x, hx1, hx2⟩ := this.exists
    exact hx1 hx2

end JeffriesDiceTournaments.Ties
