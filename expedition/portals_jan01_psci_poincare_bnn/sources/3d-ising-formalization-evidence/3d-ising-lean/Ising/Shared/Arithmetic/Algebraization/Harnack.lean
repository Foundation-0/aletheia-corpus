import Ising.Shared.Arithmetic.Algebraization.HarnackAux

/-!
# Proposition 9.3, Stage H: a Harnack inequality for circle averages of `log ‖g‖` (Lemma MH)

`artAlg_mean_harnack`: let `g` be analytic at every point of `closedBall c ρ` with `‖g‖ ≤ 1`
there, and let the circles `(c₁, r₁)`, `(c₂, r₂)` lie in the inner half, `‖cᵢ - c‖ + rᵢ ≤ ρ/2`.
Then
`-avg_{c₁,r₁} log ‖g‖ ≤ K · (-avg_{c₂,r₂} log ‖g‖)`, `K = max 64 ((128/7) log (2ρ/r₁))`.

Proof (Route P). This file rescales `g` to `h z = g (c + ρ z)` on the unit disc (circle averages
transform by `(cᵢ, rᵢ) ↦ ((cᵢ - c)/ρ, rᵢ/ρ)`, and `2/(r₁/ρ) = 2ρ/r₁`) and applies the normalised
form `artAlgH_core` of `ArtAlgHarnackAux.lean`, whose proof runs as follows.
* If `g` vanishes on the closed disc, both averages are `0` (the convention `log 0 = 0`), and the
  inequality reads `0 ≤ 0`. Otherwise the zeros of `g` are codiscrete in the closed disc.
* Poisson–Jensen (`MeromorphicOn.log_norm_meromorphicTrailingCoeffAt`, divisor `D` on the open
  ball) at `w` with `g(w) ≠ 0`, with `AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero`:
  `Φ(w) := -log ‖g(w)‖ - Σ_a D(a) G(w, a)` is the Poisson integral of `-log ‖g‖`,
  `G(w, a) = log ‖canonicalFactor 1 a w‖`.
* Poisson part: on `‖w‖ ≤ 1/2` the kernel lies in `[1/3, 3]`, so `U/3 ≤ Φ(w) ≤ 3U` with
  `U = -avg_{0,1} log ‖g‖ ≥ 0`. These bounds hold off the zeros of `g`, a discrete subset of each
  circle, and pass to the averages (`circleAverage_congr_codiscreteWithin` applied to
  `|Φ - U/3|` and `|3U - Φ|`).
* Green part: `γ_k(a) = avg_k G(·, a) = log ‖1 - conj(a) c_k‖ - log (max r_k ‖c_k - a‖)` (mean
  value of the zero-free `log ‖1 - conj(a) w‖` plus
  `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`); with `λ(a) = (1 - ‖a‖²)/8`:
  `γ₂ ≥ λ`; `γ₁ ≤ 64 λ` if `‖a‖ ≥ 3/4`; `γ₁ ≤ log (2/r₁)` if `‖a‖ < 3/4`; so `γ₁ ≤ K γ₂`.
* Summing, `avg₁ (-log ‖g‖) ≤ 3U + Σ D γ₁ ≤ K (U/3 + Σ D γ₂) ≤ K avg₂ (-log ‖g‖)`.
Numerics (scratch `mh_ref_full.py`, `mh_ref_structured.py`): the worst ratio found is `0.2440 K`
(structured extremal family, limit `0.2451 K`); `20000` adversarial `g` give at most `0.2325 K`.
The sub-lemmas above were re-checked in scratch `mh_lemmas_check.py`.
-/

noncomputable section

open Filter Topology Metric Real

namespace Ising3D

/-- **Mean-value Harnack inequality (Lemma MH).** If `g` is analytic at every point of
`closedBall c ρ` and `‖g‖ ≤ 1` there, and the circles `(c₁, r₁)`, `(c₂, r₂)` satisfy
`‖cᵢ - c‖ + rᵢ ≤ ρ / 2`, then the circle averages of `-log ‖g‖` compare with the constant
`K = max 64 ((128/7) log (2ρ/r₁))`. -/
theorem artAlg_mean_harnack {g : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c ρ))
    (hg₁ : ∀ z ∈ Metric.closedBall c ρ, ‖g z‖ ≤ 1)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : ‖c₁ - c‖ + r₁ ≤ ρ / 2) (h₂ : ‖c₂ - c‖ + r₂ ≤ ρ / 2) :
    -Real.circleAverage (fun z ↦ Real.log ‖g z‖) c₁ r₁ ≤
      max 64 (128 / 7 * Real.log (2 * ρ / r₁)) *
        -Real.circleAverage (fun z ↦ Real.log ‖g z‖) c₂ r₂ := by
  have hρ : 0 < ρ := by
    have := norm_nonneg (c₁ - c)
    linarith
  set h : ℂ → ℂ := fun z ↦ g (c + (ρ : ℂ) * z) with hh
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, c + (ρ : ℂ) * z ∈ closedBall c ρ := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hh_an : AnalyticOnNhd ℂ h (closedBall 0 1) := fun z hz ↦ by
    have hA : AnalyticAt ℂ (fun z : ℂ ↦ c + (ρ : ℂ) * z) z := by fun_prop
    exact AnalyticAt.comp (f := fun z : ℂ ↦ c + (ρ : ℂ) * z) (hg _ (hmem z hz)) hA
  have hh₁ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ 1 := fun z hz ↦ hg₁ _ (hmem z hz)
  have hscale : ∀ (c' : ℂ) (r : ℝ), circleAverage (fun z ↦ Real.log ‖g z‖) c' r =
      circleAverage (fun z ↦ Real.log ‖h z‖) ((c' - c) / (ρ : ℂ)) (r / ρ) := by
    intro c' r
    unfold circleAverage
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [circleMap, hh]
    congr 3
    have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    push_cast
    field_simp
    ring
  have hx : ∀ (c' : ℂ) (r : ℝ), ‖c' - c‖ + r ≤ ρ / 2 →
      ‖(c' - c) / (ρ : ℂ)‖ + r / ρ ≤ 1 / 2 := by
    intro c' r hc'
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ← add_div,
      div_le_iff₀ hρ]
    linarith
  rw [hscale c₁ r₁, hscale c₂ r₂]
  have := artAlgH_core hh_an hh₁ (div_pos hr₁ hρ) (div_pos hr₂ hρ) (hx c₁ r₁ h₁) (hx c₂ r₂ h₂)
  have h2 : 2 / (r₁ / ρ) = 2 * ρ / r₁ := by
    field_simp
  rwa [h2] at this

end Ising3D
