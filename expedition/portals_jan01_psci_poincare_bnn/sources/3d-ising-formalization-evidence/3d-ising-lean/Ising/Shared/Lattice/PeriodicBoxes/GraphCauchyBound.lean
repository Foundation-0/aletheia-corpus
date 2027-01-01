import Ising.Shared.Lattice.PeriodicBoxes.Graph
import Ising.Shared.Anisotropic.Domain.FormalLogarithm

/-!
# Cauchy's bound for the normalised logarithm of a graph of bounded degree (audit entry ANAp5)

`manuscript/ising_obstructions_combined.tex`, l.392-396 (proof of Lemma `lem:analytic`): for a
finite graph `X` of maximal degree at most `Δ ≥ 1` and `R = (8Δ²)⁻¹`, telescoping gives
`|log D_X| ≤ |V(X)| log(3/2)` on `|z| ≤ R` (`combR_graph_log_bound`, in the library), whence
Cauchy's inequality gives

`|[z^k] log D_X / |V(X)|| ≤ log(3/2) R^{-k}`.

* `combQA_graphLog E`: the formal logarithm `log D_X ∈ ℚ⟦z⟧` of the even-subgraph polynomial
  (constant coefficient `1`).
* `combQA_graph_log_coeff_bound` (ANAp5): `|[z^k] log D_X| ≤ |V| log(3/2) (8Δ²)^k` for every
  `k`, i.e. the manuscript's bound multiplied by `|V(X)|`.
* `combQA_graph_log_coeff_summable`: for `0 ≤ ρ < R` the majorant `Σ_k (ρ/R)^k` converges.

The library has the coefficient bound only for boxes of the cubic lattice and with other
constants (`abs_coeff_rename_logSeries_le`, `IsoCoeffBound.lean`).

Proof of the bound. The continuous logarithm `ℓ` of `combR_graph_log_bound` is holomorphic on
the open disc (`combQA_cau_differentiableAt_of_exp`: a continuous logarithm of a differentiable
function is differentiable, by the local inverse of `exp`), so Cauchy's estimate on the circle
`|z| = R` bounds its Taylor coefficients by `|V| log(3/2) R^{-k}`; these coefficients are the
coefficients of the formal logarithm (`combRZ_fm_iteratedDeriv_log`), and the formal logarithm
over `ℂ` is the image of the one over `ℚ` (`combQA_cau_map_graphLog`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The formal logarithm `log D_X ∈ ℚ⟦z⟧` of the even-subgraph polynomial of the graph
`(V, E)`. -/
noncomputable def combQA_graphLog (E : Finset (Sym2 V)) : PowerSeries ℚ :=
  (PowerSeries.log ℚ).subst (((evenDetEnum ℚ E : Polynomial ℚ) : PowerSeries ℚ) - 1)

/-- A continuous logarithm of a differentiable function is differentiable: if `ℓ` is continuous
at `z₀`, `F` is differentiable at `z₀` and `exp (ℓ z) = F z` for `z` near `z₀`, then `ℓ` is
differentiable at `z₀` (near `z₀` it is the local inverse of `exp` at `ℓ z₀` composed with
`F`). -/
theorem combQA_cau_differentiableAt_of_exp {ℓ F : ℂ → ℂ} {z₀ : ℂ} (hℓ : ContinuousAt ℓ z₀)
    (hF : DifferentiableAt ℂ F z₀) (h : ∀ᶠ z in nhds z₀, Complex.exp (ℓ z) = F z) :
    DifferentiableAt ℂ ℓ z₀ := by
  have hs : HasStrictDerivAt Complex.exp (Complex.exp (ℓ z₀)) (ℓ z₀) :=
    Complex.hasStrictDerivAt_exp _
  have hne : Complex.exp (ℓ z₀) ≠ 0 := Complex.exp_ne_zero _
  have h1 : ∀ᶠ z in nhds z₀, hs.localInverse _ _ _ hne (Complex.exp (ℓ z)) = ℓ z :=
    hℓ.eventually (hs.eventually_left_inverse hne)
  have h2 : ℓ =ᶠ[nhds z₀] fun z ↦ hs.localInverse _ _ _ hne (F z) := by
    filter_upwards [h1, h] with z hz1 hz2
    rw [← hz2, hz1]
  have hF0 : Complex.exp (ℓ z₀) = F z₀ := h.self_of_nhds
  have h3 : DifferentiableAt ℂ (hs.localInverse _ _ _ hne) (F z₀) := by
    rw [← hF0]
    exact (hs.to_localInverse hne).hasDerivAt.differentiableAt
  have h4 : DifferentiableAt ℂ (fun z ↦ hs.localInverse _ _ _ hne (F z)) z₀ :=
    DifferentiableAt.comp z₀ h3 hF
  exact h2.differentiableAt_iff.mpr h4

/-- The image in `ℂ⟦z⟧` of the formal logarithm `log D_X ∈ ℚ⟦z⟧` is the formal logarithm of the
even-subgraph polynomial with complex coefficients. -/
theorem combQA_cau_map_graphLog (E : Finset (Sym2 V)) :
    PowerSeries.map (algebraMap ℚ ℂ) (combQA_graphLog E) =
      (PowerSeries.log ℂ).subst
        (((evenDetEnum ℂ E : Polynomial ℂ) : PowerSeries ℂ) - 1) := by
  have h0 : PowerSeries.constantCoeff
      (((evenDetEnum ℚ E : Polynomial ℚ) : PowerSeries ℚ) - 1) = 0 := by
    have h1 : ((evenDetEnum ℚ E).coeff 0 : ℂ) = 1 := by
      have h2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0)
        (evenDetEnum_map (algebraMap ℚ ℂ) E)
      simp only [Polynomial.coeff_map] at h2
      rw [Polynomial.coeff_zero_eq_eval_zero (evenDetEnum ℂ E), combR_gsrc_eval_zero] at h2
      exact h2
    rw [map_sub, map_one, Polynomial.constantCoeff_coe, sub_eq_zero]
    exact_mod_cast h1
  have hc : PowerSeries.map (algebraMap ℚ ℂ)
      (((evenDetEnum ℚ E : Polynomial ℚ) : PowerSeries ℚ) - 1) =
        ((evenDetEnum ℂ E : Polynomial ℂ) : PowerSeries ℂ) - 1 := by
    rw [← evenDetEnum_map (algebraMap ℚ ℂ) E]
    ext m
    simp [Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  rw [combQA_graphLog, ← hc, ← PowerSeries.map_log (algebraMap ℚ ℂ)]
  exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' h0) _

/-- **ANAp5** (l.392-395). For a finite loopless graph of maximal degree at most `Δ ≥ 1`, with
`R = (8Δ²)⁻¹`: `|[z^k] log D_X| ≤ |V(X)| log(3/2) R^{-k}` for every `k` (Cauchy's inequality for
the logarithm normalised at zero, which is bounded by `|V(X)| log(3/2)` on `|z| ≤ R`). -/
theorem combQA_graph_log_coeff_bound (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (k : ℕ) :
    |((PowerSeries.coeff k (combQA_graphLog E) : ℚ) : ℝ)| ≤
      Fintype.card V * (Real.log (3 / 2) * (8 * (Δ : ℝ) ^ 2) ^ k) := by
  obtain ⟨ℓ, hℓ0, hcont, hball⟩ := combR_graph_log_bound E hE hΔ hdeg
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  set R : ℝ := 1 / (8 * (Δ : ℝ) ^ 2) with hR
  have hRpos : 0 < R := by positivity
  have hdiff : DifferentiableOn ℂ ℓ (Metric.ball 0 R) := by
    intro z hz
    refine (combQA_cau_differentiableAt_of_exp
      (hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem hz))
      (evenDetEnum ℂ E).differentiableAt ?_).differentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hball w (Metric.ball_subset_closedBall hw)).1
  have hdc : DiffContOnCl ℂ ℓ (Metric.ball 0 R) :=
    ⟨hdiff, by rwa [closure_ball _ hRpos.ne']⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hRpos hdc
    fun z hz ↦ (hball z (Metric.sphere_subset_closedBall hz)).2
  have hD0 : (evenDetEnum ℂ E).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, combR_gsrc_eval_zero]
  have hid := combRZ_fm_iteratedDeriv_log (evenDetEnum ℂ E) hD0 ℓ R hRpos hdiff hℓ0
    (fun t ht ↦ (hball t (Metric.ball_subset_closedBall ht)).1) k
  have hcoe : ((PowerSeries.coeff k (combQA_graphLog E) : ℚ) : ℂ) =
      iteratedDeriv k ℓ 0 / (k.factorial : ℂ) := by
    rw [hid, ← combQA_cau_map_graphLog, PowerSeries.coeff_map]
    rfl
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [← Complex.norm_ratCast, hcoe, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  refine hcauchy.trans (le_of_eq ?_)
  rw [hR, one_div, inv_pow, div_inv_eq_mul]
  ring

/-- **ANAp5** (l.395): for `0 ≤ ρ < R` the geometric majorant `Σ_k (ρ/R)^k` of the normalised
logarithms converges. -/
theorem combQA_graph_log_coeff_summable {R ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    Summable fun k : ℕ ↦ (ρ / R) ^ k := by
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  exact summable_geometric_of_lt_one (div_nonneg hρ hR.le) ((div_lt_one hR).mpr hρR)

end Ising3D
