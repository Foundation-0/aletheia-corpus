import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.TaylorAndDominanceEstimates

open Complex Metric Filter Topology

theorem cauchy_estimate_taylorCoeff (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖ZilberPinkModularCurves.aC l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hρl : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ hρl] at h
  have e1 : ‖ZilberPinkModularCurves.aC l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [ZilberPinkModularCurves.aC, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem taylor_rem (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, ZilberPinkModularCurves.aC j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have htb : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn htb
  have hs' : HasSum (fun j : ℕ => ZilberPinkModularCurves.aC j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => ZilberPinkModularCurves.aC j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [ZilberPinkModularCurves.aC, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize hsdef : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := hsdef ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖ZilberPinkModularCurves.aC (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := cauchy_estimate_taylorCoeff f ζ ρ M hρ hf hM (j + n)
    have hρp : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ hρp.ne']
    rw [norm_mul, norm_pow, hsdef, e2]
    calc ‖ZilberPinkModularCurves.aC (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖ZilberPinkModularCurves.aC (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hM0 (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem taylor_remainder_le_of_taylorDomination (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (hTD : ZilberPinkModularCurves.A.TaylorDomination μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), ZilberPinkModularCurves.aC j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖ZilberPinkModularCurves.aC l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, hlμ, -, hbound⟩ := hTD
  refine ⟨l, hlμ, ?_⟩
  have hdcc : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := taylor_rem f ζ ρ (κ * ‖ZilberPinkModularCurves.aC l f ζ‖ * ρ ^ l) hρ hdcc hbound (μ + 1) t ht
  refine h.trans ?_
  generalize hsdef : ‖t - ζ‖ = s at ht ⊢
  have hA0 := norm_nonneg (ZilberPinkModularCurves.aC l f ζ)
  generalize ‖ZilberPinkModularCurves.aC l f ζ‖ = A at hA0 ⊢
  have hs0 : 0 ≤ s := hsdef ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hpow : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hκ0 hA0) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem hc_open : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem hc_preconnected : IsPreconnected ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem zeros_countable_hc (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅) (p : ℂ)
    (hp : p ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hfp : f p ≠ 0) : {u | u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := hf.analyticOnNhd hc_open
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc_preconnected hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hzZ
  by_contra hne
  exact hz hne hzZ.2

end ZilberPinkModularCurves.A.TaylorAndDominanceEstimates

namespace ZilberPinkModularCurves.A

theorem cauchyEstimate_holds : ZilberPinkModularCurves.A.A0a := fun f ζ ρ M hρ hf hM l =>
  TaylorAndDominanceEstimates.cauchy_estimate_taylorCoeff f ζ ρ M hρ hf hM l

theorem A0b_holds : ZilberPinkModularCurves.A.A0b := fun f ζ ρ M hρ hf hM n t ht =>
  TaylorAndDominanceEstimates.taylor_rem f ζ ρ M hρ hf hM n t ht

theorem A0c_holds : ZilberPinkModularCurves.A.A0c := fun μ κ ρ f ζ hρ hTD t ht =>
  TaylorAndDominanceEstimates.taylor_remainder_le_of_taylorDomination μ κ ρ f ζ hρ hTD t ht

theorem A0d_holds : ZilberPinkModularCurves.A.A0d := fun f hf ⟨p, hp, hfp⟩ =>
  TaylorAndDominanceEstimates.zeros_countable_hc f hf p hp hfp

end ZilberPinkModularCurves.A
