import Conjectures.JeffriesDiceTournaments.TiesVanishHalf
import Conjectures.JeffriesDiceTournaments.TiesAlternative
import Mathlib.Tactic

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- If `F` is even near `0` along the values of `s` then it is even everywhere. -/
theorem Fcx_even_of_s_odd_gen (S : Finset ℤ) (p : ℤ → ℝ) (μ : ℝ) {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx S p μ (s v) = 1 + v ^ 2)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v) :
    ∀ u : ℂ, Fcx S p μ u = Fcx S p μ (-u) := by
  have hD : AnalyticAt ℂ (fun u => Fcx S p μ u - Fcx S p μ (-u)) 0 :=
    ((differentiable_Fcx S p μ).analyticAt 0).sub
      (((differentiable_Fcx S p μ).analyticAt (-(0:ℂ))).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hzero : ∀ᶠ v in 𝓝[≠] (0:ℂ), Fcx S p μ (s v) - Fcx S p μ (-s v) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hFs, nhdsWithin_le_nhds hodd,
      nhdsWithin_le_nhds (hneg.eventually hFs)] with v h1 h2 h3
    rw [← h2, h1, h3]; ring
  have hloc : ∀ᶠ u in 𝓝 (0:ℂ), Fcx S p μ u - Fcx S p μ (-u) = 0 := by
    rcases hD.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hs' : Tendsto s (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := hsa.continuousAt.tendsto
          rw [hs0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [exp_s_ne_one hsa hs0 hds0] with v hv using hv.1
      obtain ⟨v, h1, h2⟩ := ((hs'.eventually h).and hzero).exists
      exact h1 h2
  intro u
  have hglob : ∀ z ∈ (univ : Set ℂ), Fcx S p μ z - Fcx S p μ (-z) = 0 := by
    have hAn : AnalyticOnNhd ℂ (fun u => Fcx S p μ u - Fcx S p μ (-u)) univ := by
      intro z _
      exact ((differentiable_Fcx S p μ).analyticAt z).sub
        (((differentiable_Fcx S p μ).analyticAt (-z)).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
    have := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (0:ℂ)) hloc
    exact fun z hz => this hz
  have := hglob u (mem_univ u)
  linear_combination this


/-- Evenness of the centered generating function from vanishing of `Re Γ` on the imaginary axis,
for a threshold phase `β = r/d ∈ [0,1)`; impossible unless `β ∈ {0, 1/2}`. -/
theorem even_of_vanishing {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
    {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) :
    ∀ u : ℂ, Fcx R q μ u = Fcx R q μ (-u) := by
  have hf' := hf
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf'
  have hΓc := Gamma_conj_gen (fun u => Kb_conj β u) hsa hsc hK
  have hodd := Gamma_odd hΓa hΓc hvan
  have hso : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
    rcases h0.eq_or_lt with hb | hb
    · subst hb
      have hK' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v := by
        filter_upwards [hK] with v hv hv0
        have := hv hv0
        rwa [Kb_zero] at this
      exact s_odd hsa hs0 hds0 hΓa hodd hK'
    · by_cases hh : β = 1 / 2
      · subst hh; exact s_odd_half hsa hs0 hds0 hΓa hodd hK
      · exact (generic_false hn hsum hmean hvar hb h1 hh hf hvan).elim
  exact Fcx_even_of_s_odd_gen R q μ hsa hs0 hds0 hFs hso

end JeffriesDiceTournaments.Ties
