import Ising.Shared.DifferentialEquations.Frobenius.AsympNormal
import Ising.Shared.DifferentialEquations.Frobenius.AsympLead
import Ising.Shared.DifferentialEquations.Frobenius.AsympCompare

/-!
# Asymptotic comparison for rational local expansions (stage H1)

Consequences of `HasRationalLocalExpansion F a` for the behaviour of `F` as `t ↑ a`:

* `frobRatExp_lead` — a member of the expansion class is eventually `0` or asymptotic to
  `c s^μ log^k s` with `μ` rational and `c ≠ 0`;
* `frob_rat_exponent_of_tendsto` (**H1a**) — if `F(t) / (a - t)^θ` has a nonzero limit, then
  `θ` is rational;
* `frob_tendsto_log_div_log` (**H1b**) — `log F(t) / log(1/(a - t))` converges to `-μ` with
  `μ` rational;
* `hasRationalLocalExpansion_sub_analyticAt` (**H1c**) — the class is stable under subtracting
  a function analytic at `a`.

This file is glue: it assembles the statements of the files `FrobAsympNormal`,
`FrobAsympLead`, `FrobAsympCompare` and `FrobExpClass`.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **LEAD.** A function in the expansion class is either eventually `0` near `0⁺`, or
asymptotic to `c s^μ log^k s` with `μ` rational, `k` a natural number and `c ≠ 0`. -/
theorem frobRatExp_lead {f : ℝ → ℝ} (hf : FrobRatExp f) :
    (f =ᶠ[𝓝[>] (0 : ℝ)] 0) ∨ ∃ (μ : ℚ) (k : ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun s ↦ f s / (s ^ (μ : ℝ) * Real.log s ^ k)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨L, G, hG, hfe⟩ := frobRatExp_normal_form hf
  rcases L.eq_empty_or_nonempty with hL | hL
  · left
    filter_upwards [hfe] with s hs
    rw [hs, hL, frobExpSum_empty]
    rfl
  · right
    obtain ⟨p, hp, hlim⟩ := frobExpSum_lead L G hL fun p hp ↦ (hG p hp).1.continuousAt
    refine ⟨p.1, p.2, G p 0, (hG p hp).2, hlim.congr' ?_⟩
    filter_upwards [hfe] with s hs
    rw [hs]

/-- **H1a.** If `F` has a rational local expansion to the left of `a` and
`F(t) / (a - t)^θ → A ≠ 0` as `t ↑ a`, then `θ` is rational. -/
theorem frob_rat_exponent_of_tendsto (F : ℝ → ℝ) (a θ A : ℝ)
    (hF : HasRationalLocalExpansion F a) (hA : A ≠ 0)
    (hlim : Tendsto (fun t ↦ F t / (a - t) ^ θ) (𝓝[<] a) (𝓝 A)) :
    ∃ r : ℚ, (r : ℝ) = θ := by
  rw [hasRationalLocalExpansion_iff_frobRatExp] at hF
  have h2 : Tendsto (fun s ↦ F (a - s) / s ^ θ) (𝓝[>] 0) (𝓝 A) := by
    refine (hlim.comp (frob_tendsto_sub_nhdsGT a)).congr fun s ↦ ?_
    simp [Function.comp]
  rcases frobRatExp_lead hF with h0 | ⟨μ, k, c, hc, h1⟩
  · exfalso
    have h3 : Tendsto (fun s ↦ F (a - s) / s ^ θ) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [h0] with s hs
      simp only [Pi.zero_apply] at hs
      rw [hs, zero_div]
    exact hA (tendsto_nhds_unique h2 h3)
  · exact ⟨μ, frob_exponent_eq_of_tendsto hc hA h1 h2⟩

/-- **H1b.** If `F` has a rational local expansion to the left of `a`, then
`log F(t) / log(1/(a - t))` converges, as `t ↑ a`, to `-μ` for a rational `μ` (the leading
exponent of `F`; `μ = 0` if `F` vanishes identically near `a`).  Recall that
`Real.log x = Real.log |x|` and `Real.log 0 = 0`. -/
theorem frob_tendsto_log_div_log (F : ℝ → ℝ) (a : ℝ) (hF : HasRationalLocalExpansion F a) :
    ∃ μ : ℚ, Tendsto (fun t ↦ Real.log (F t) / Real.log (1 / (a - t))) (𝓝[<] a)
      (𝓝 (-(μ : ℝ))) := by
  rw [hasRationalLocalExpansion_iff_frobRatExp] at hF
  rcases frobRatExp_lead hF with h0 | ⟨μ, k, c, hc, h1⟩
  · refine ⟨0, ?_⟩
    simp only [Rat.cast_zero, neg_zero]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [(frob_tendsto_sub_nhdsLT a).eventually h0] with t ht
    simp only [sub_sub_cancel, Pi.zero_apply] at ht
    rw [ht, Real.log_zero, zero_div]
  · refine ⟨μ, ?_⟩
    refine ((frob_tendsto_log_div_log_of_lead hc h1).comp (frob_tendsto_sub_nhdsLT a)).congr
      fun t ↦ ?_
    simp [Function.comp]

/-- **H1c.** Subtracting a function analytic at `a` preserves the existence of a rational
local expansion to the left of `a`. -/
theorem hasRationalLocalExpansion_sub_analyticAt {F g : ℝ → ℝ} {a : ℝ}
    (hF : HasRationalLocalExpansion F a) (hg : AnalyticAt ℝ g a) :
    HasRationalLocalExpansion (fun t ↦ F t - g t) a := by
  rw [hasRationalLocalExpansion_iff_frobRatExp] at hF ⊢
  have hsub : AnalyticAt ℝ (fun s : ℝ ↦ a - s) 0 := analyticAt_const.sub analyticAt_id
  have hg' : AnalyticAt ℝ (fun s : ℝ ↦ -g (a - s)) 0 :=
    (AnalyticAt.comp_of_eq hg hsub (sub_zero a)).neg
  refine frobRatExp_congr (Filter.Eventually.of_forall fun s ↦ ?_)
    (frobRatExp_add hF (frobRatExp_rpow_mul_analyticAt 0 hg'))
  simp [sub_eq_add_neg]

end Ising3D
