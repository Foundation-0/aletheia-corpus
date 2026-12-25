import Conjectures.JeffriesDiceTournaments.TiesAperiodic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

theorem Fcx_ofReal (S : Finset ℤ) (p : ℤ → ℝ) (u : ℝ) :
    Fcx S p 0 (u : ℂ) = (mgf S p u : ℂ) := by
  unfold Fcx mgf
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2; ring

/-- If `F` is even near `0` along the values of `s` then it is even everywhere. -/
theorem Fcx_even_of_s_odd (S : Finset ℤ) (p : ℤ → ℝ) {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx S p 0 (s v) = 1 + v ^ 2)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v) :
    ∀ u : ℂ, Fcx S p 0 u = Fcx S p 0 (-u) := by
  have hD : AnalyticAt ℂ (fun u => Fcx S p 0 u - Fcx S p 0 (-u)) 0 :=
    ((differentiable_Fcx S p 0).analyticAt 0).sub
      (((differentiable_Fcx S p 0).analyticAt (-(0:ℂ))).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hzero : ∀ᶠ v in 𝓝[≠] (0:ℂ), Fcx S p 0 (s v) - Fcx S p 0 (-s v) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hFs, nhdsWithin_le_nhds hodd,
      nhdsWithin_le_nhds (hneg.eventually hFs)] with v h1 h2 h3
    rw [← h2, h1, h3]; ring
  have hloc : ∀ᶠ u in 𝓝 (0:ℂ), Fcx S p 0 u - Fcx S p 0 (-u) = 0 := by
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
  have hglob : ∀ z ∈ (univ : Set ℂ), Fcx S p 0 z - Fcx S p 0 (-z) = 0 := by
    have hAn : AnalyticOnNhd ℂ (fun u => Fcx S p 0 u - Fcx S p 0 (-u)) univ := by
      intro z _
      exact ((differentiable_Fcx S p 0).analyticAt z).sub
        (((differentiable_Fcx S p 0).analyticAt (-z)).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
    have := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (0:ℂ)) hloc
    exact fun z hz => this hz
  have := hglob u (mem_univ u)
  linear_combination this

/-- Aperiodic centered laws are symmetric or have eventually nonzero imbalance. -/
theorem aperiodic_alternative (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) (hap : Aperiodic S p) :
    (∀ z, p z = p (-z)) ∨ ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  obtain ⟨s, Γ, hfacts, h | h⟩ := aperiodic_dichotomy S p hn hsum hmean hvar hap
  · left
    obtain ⟨hsa, hs0, hds0, hΓ, hsc, hFs, hG⟩ := hfacts
    have hΓc := Gamma_conj hsa hsc hG
    have hodd := Gamma_odd hΓ hΓc h
    have hso := s_odd hsa hs0 hds0 hΓ hodd hG
    have hFe := Fcx_even_of_s_odd S p hsa hs0 hds0 hFs hso
    apply symm_of_mgf_even hs
    intro u
    have := hFe (u : ℂ)
    rw [Fcx_ofReal] at this
    have h2 : Fcx S p 0 (-(u:ℂ)) = (mgf S p (-u) : ℂ) := by
      rw [← Fcx_ofReal]; push_cast; rfl
    rw [h2] at this
    exact_mod_cast this
  · exact Or.inr h

end JeffriesDiceTournaments.Ties
