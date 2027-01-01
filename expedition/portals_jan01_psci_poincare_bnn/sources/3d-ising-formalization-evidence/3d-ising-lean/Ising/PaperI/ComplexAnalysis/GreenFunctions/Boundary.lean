import Ising.PaperI.ComplexAnalysis.GreenFunctions.Definitions

/-!
# `closure S_R` is a surface with smooth boundary for regular `R` (audit GNp1, boundary charts)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2445: "Choosing `R`
outside the moduli of the critical values ensures that `closure S_R` is a compact surface with
smooth boundary." Compactness is `combQX_isCompact_closure_sublevel`. The boundary structure is
stated through holomorphic boundary charts into the closed upper half-plane: at every point
`q₀` of the frontier there is a holomorphic coordinate `ψ` on an open neighbourhood `N`
(injective, with nonvanishing derivative and open image, `ψ(q₀) = 0`) in which

`S_R ∩ N = {Im ψ > 0}`, `∂S_R ∩ N = {Im ψ = 0}`, `closure S_R ∩ N = {Im ψ ≥ 0}`.

So `closure S_R` is a bordered Riemann surface (real-analytic boundary), which is the meaning of
"compact surface with smooth boundary". (No `ChartedSpace` over a half-space model is built;
the charts above are the data of such a structure.)

Proved here: `combQX_sublevel_boundary_chart` (helper: `combQX_gb_mfderiv_comp_ne_zero`, the
chain rule for nonvanishing derivatives).

## Proof

Let `ζ = π q₀`; `|ζ| = R > 0` (`combRS_frontier_sublevel`), so `ζ ≠ 0` and, `R` being regular,
`dπ_{q₀} ≠ 0`. Take for `N` an open neighbourhood of `q₀` on which
* `s (π q) = q` for the local section `s` of `combRS_surfMax_local_coord` (so `π` is injective
  on `N`),
* `dπ_q ≠ 0` (critical points are isolated, `combRS_surfMax_eventually_mfderiv_ne`),
* `π q ∈ ball ζ R`,

and put `ψ = F ∘ π` with `F z = -I * Complex.log (z / ζ)`. On `ball ζ R` we have
`z / ζ ∈ ball 1 1 ⊆ Complex.slitPlane`, so `F` is holomorphic with derivative
`-I / z ≠ 0` (`HasDerivAt.clog`), injective (`Complex.exp_log`) and
`(F z).im = Real.log R - Real.log ‖z‖` (`Complex.log_re`). Hence `ψ` is holomorphic and injective
on `N` with `dψ ≠ 0` (chain rule); `ψ '' N = F '' (π '' N)` is open because `π` is an open map
(`combRS_isOpenMap_proj`) and `F` is a nonconstant holomorphic function on the convex set
`ball ζ R` (`AnalyticOnNhd.is_constant_or_isOpen`). The three equivalences follow from
`combRS_closure_sublevel`, `combRS_frontier_sublevel` and the strict monotonicity of `Real.log`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Chain rule for nonvanishing derivatives: if `f : S → ℂ` is holomorphic at `q` with
`df_q ≠ 0` and `h : ℂ → ℂ` has a nonzero complex derivative at `f q`, then `d(h ∘ f)_q ≠ 0`. -/
theorem combQX_gb_mfderiv_comp_ne_zero {f : S → ℂ} {h : ℂ → ℂ} {q : S} {c : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f q) (hh : HasDerivAt h c (f q)) (hc : c ≠ 0)
    (hfq : mfderiv 𝓘(ℂ) 𝓘(ℂ) f q ≠ 0) : mfderiv 𝓘(ℂ) 𝓘(ℂ) (h ∘ f) q ≠ 0 := by
  rw [mfderiv_comp q hh.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv,
    hh.hasFDerivAt.fderiv]
  intro h0
  apply hfq
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa [hc] using congrArg (fun L ↦ L v) h0

set_option linter.unusedSectionVars false in
/-- **Boundary charts of `closure S_R` at a regular radius** (GNp1, l.2445). For a regular
radius `R > 0` and a frontier point `q₀` of `S_R` there are an open neighbourhood `N` of `q₀`
and a holomorphic coordinate `ψ` on `N` (injective, nonvanishing derivative, open image,
`ψ q₀ = 0`) such that on `N`: `S_R` is `{Im ψ > 0}`, the frontier of `S_R` is `{Im ψ = 0}` and
`closure S_R` is `{Im ψ ≥ 0}`. Hence `closure S_R` is a compact surface with (real-analytic)
smooth boundary. -/
theorem combQX_sublevel_boundary_chart (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    (hreg : combQX_RegularRadius π R) (q₀ : S) (hq₀ : q₀ ∈ frontier (combRS_sublevel π R)) :
    ∃ (N : Set S) (ψ : S → ℂ), IsOpen N ∧ q₀ ∈ N ∧ ψ q₀ = 0 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ N ∧ Set.InjOn ψ N ∧ IsOpen (ψ '' N) ∧
      (∀ q ∈ N, mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ q ≠ 0) ∧
      ∀ q ∈ N, (q ∈ combRS_sublevel π R ↔ 0 < (ψ q).im) ∧
        (q ∈ frontier (combRS_sublevel π R) ↔ (ψ q).im = 0) ∧
        (q ∈ closure (combRS_sublevel π R) ↔ 0 ≤ (ψ q).im) := by
  have hfr := combRS_frontier_sublevel hπ hR
  have hζR : ‖π q₀‖ = R := by
    rw [hfr] at hq₀
    simpa using hq₀
  set ζ := π q₀ with hζ_def
  have hζ0 : ζ ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hζR
    linarith
  have hd₀ : mfderiv 𝓘(ℂ) 𝓘(ℂ) π q₀ ≠ 0 := hreg ζ hζR q₀ rfl
  obtain ⟨-, -, s, -, -, hleft⟩ := combRS_surfMax_local_coord hπ.holo q₀ hd₀
  have hcrit : ∀ᶠ x in 𝓝 q₀, mfderiv 𝓘(ℂ) 𝓘(ℂ) π x ≠ 0 := by
    have h1 := eventually_nhdsWithin_iff.1 (combRS_surfMax_eventually_mfderiv_ne hπ q₀)
    filter_upwards [h1] with x hx
    by_cases hxq : x = q₀
    · rw [hxq]
      exact hd₀
    · exact hx hxq
  have hball : ∀ᶠ x in 𝓝 q₀, π x ∈ ball ζ R :=
    hπ.holo.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
  obtain ⟨N, hNp, hNo, hq₀N⟩ := eventually_nhds_iff.1 (hleft.and (hcrit.and hball))
  set F : ℂ → ℂ := fun z ↦ -Complex.I * Complex.log (z / ζ) with hF_def
  have hU : ∀ z ∈ ball ζ R, z / ζ ∈ Complex.slitPlane := by
    intro z hz
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball, dist_eq_norm, ← hζR] at *
    rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp, norm_div,
      div_lt_one (norm_pos_iff.2 hζ0)]
    exact hz
  have hU0 : ∀ z ∈ ball ζ R, z ≠ 0 := fun z hz ↦
    (div_ne_zero_iff.1 (Complex.slitPlane_ne_zero (hU z hz))).1
  have hderiv : ∀ z ∈ ball ζ R, HasDerivAt F (-Complex.I * (1 / ζ / (z / ζ))) z := fun z hz ↦
    (((hasDerivAt_id' z).div_const ζ).clog (hU z hz)).const_mul (-Complex.I)
  have hderiv0 : ∀ z ∈ ball ζ R, -Complex.I * (1 / ζ / (z / ζ)) ≠ 0 := fun z hz ↦ by
    simp [hζ0, hU0 z hz]
  have hinj : Set.InjOn F (ball ζ R) := by
    intro z₁ hz₁ z₂ hz₂ h12
    have h1 : Complex.log (z₁ / ζ) = Complex.log (z₂ / ζ) :=
      mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h12
    have h2 := congrArg Complex.exp h1
    rw [Complex.exp_log (div_ne_zero (hU0 z₁ hz₁) hζ0),
      Complex.exp_log (div_ne_zero (hU0 z₂ hz₂) hζ0)] at h2
    exact (div_left_inj₀ hζ0).1 h2
  have him : ∀ z ∈ ball ζ R, (F z).im = Real.log R - Real.log ‖z‖ := by
    intro z hz
    simp only [hF_def, Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im, Complex.log_re, norm_div, hζR]
    rw [Real.log_div (norm_ne_zero_iff.2 (hU0 z hz)) hR.ne']
    ring
  refine ⟨N, F ∘ π, hNo, hq₀N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show -Complex.I * Complex.log (ζ / ζ) = 0
    rw [div_self hζ0, Complex.log_one, mul_zero]
  · intro q hq
    exact ((hderiv _ (hNp q hq).2.2).differentiableAt.mdifferentiableAt.comp q
      (hπ.holo q)).mdifferentiableWithinAt
  · intro x hx y hy hxy
    have h1 : π x = π y := hinj (hNp x hx).2.2 (hNp y hy).2.2 hxy
    rw [← (hNp x hx).1, ← (hNp y hy).1, h1]
  · rw [Set.image_comp]
    have han : AnalyticOnNhd ℂ F (ball ζ R) :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦
        (hderiv z hz).differentiableAt.differentiableWithinAt) isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball ζ R).isPreconnected with ⟨w, hw⟩ | hopen
    · exfalso
      have hmem : ζ / 2 ∈ ball ζ R := by
        rw [mem_ball, dist_eq_norm, show ζ / 2 - ζ = -(ζ / 2) by ring, norm_neg, norm_div,
          hζR]
        norm_num
        linarith
      have h1 : ζ / 2 = ζ :=
        hinj hmem (mem_ball_self hR) ((hw _ hmem).trans (hw _ (mem_ball_self hR)).symm)
      apply hζ0
      linear_combination (-2 : ℂ) * h1
    · exact hopen _ (by rintro _ ⟨x, hx, rfl⟩; exact (hNp x hx).2.2)
        (combRS_isOpenMap_proj hπ N hNo)
  · intro q hq
    exact combQX_gb_mfderiv_comp_ne_zero (hπ.holo q) (hderiv _ (hNp q hq).2.2)
      (hderiv0 _ (hNp q hq).2.2) (hNp q hq).2.1
  · intro q hq
    have hz := (hNp q hq).2.2
    have hpos : 0 < ‖π q‖ := norm_pos_iff.2 (hU0 _ hz)
    rw [Function.comp_apply, him _ hz, combRS_closure_sublevel hπ hR, hfr]
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff, mem_sphere_zero_iff_norm,
      mem_closedBall_zero_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_pos, Real.log_lt_log_iff hpos hR]
    · rw [sub_eq_zero]
      constructor
      · intro h
        rw [h]
      · intro h
        exact Real.log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 hR) h.symm
    · rw [sub_nonneg, Real.log_le_log_iff hpos hR]

end

end Ising3D
