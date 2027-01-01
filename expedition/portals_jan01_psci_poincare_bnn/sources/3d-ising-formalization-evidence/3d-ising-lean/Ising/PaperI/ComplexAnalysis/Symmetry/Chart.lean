import Ising.PaperI.ComplexAnalysis.GreenFunctions.Fiber
import Ising.PaperI.ComplexAnalysis.Symmetry.Plane

/-!
# Symmetry of the Green function: the pole in an arbitrary chart (all statements proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2466-2467 (the
symmetry of the Green function; overview in `CombQSMain.lean`).

`combQX_IsGreenAt π R q g` normalises the pole of `g` in the preferred chart at `q`:
`g = -log |t| + u`, `t = chartAt ℂ q - chartAt ℂ q q`. The symmetry argument moves the pole `q`
inside ONE fixed chart `φ = chartAt ℂ b₀`, so the normalisation is transported to `φ`.

Definition: `combQS_Disc π R b₀ c ρ`: the closed coordinate disc `|z - c| ≤ ρ` of the chart at
`b₀` lies in the chart target and its image lies in `S_R`.

Statements, all proved (`φ = chartAt ℂ b₀`, `z_q = φ q`):
* `combQS_chart_form`: `g ∘ φ⁻¹ = -log |z - z_q| + w` near `z_q` with `w` harmonic at `z_q`.
  Route: `τ = chartAt ℂ q ∘ φ⁻¹` is analytic at `z_q` with an analytic local inverse
  (`combQS_chart_analyticAt_transition` for both orders of the two charts), hence
  `τ'(z_q) ≠ 0` (chain rule on `τ⁻¹ ∘ τ = id`); `combQS_plane_log_norm_sub` gives
  `log |τ z - τ z_q| = log |z - z_q| + w₁`; `u ∘ φ⁻¹` is harmonic at `z_q`
  (`combRS_harmonicAt_comp_mharmonic`, `mdifferentiableAt_atlas_symm`).
* `combQS_chart_regular`: the regular part `g ∘ φ⁻¹ + log |z - z_q|` extends to a function
  harmonic near a closed coordinate disc inside `S_R` (away from `z_q`:
  `combRS_harmonicAt_comp_mharmonic` and `AnalyticAt.harmonicAt_log_norm`; at `z_q`:
  `combQS_chart_form`; define the extension by cases).
* `combQS_chart_lower`: `g ∘ φ⁻¹ ≥ log (ρ/|z - z_q|)` on a closed coordinate disc of radius `ρ`
  about the pole inside `S_R` (`combRS_harmonic_le_zero_of_finite` with `E = {z_q}` applied to
  `log ρ - log |z - z_q| - g ∘ φ⁻¹` on the open disc: bounded near `z_q` by
  `combQS_chart_form`, `≤ 0` at the circle because `g > 0`).
* `combQS_chart_isGreenAt`: a Green function in the sense of `combRS_IsGreenFn` (pole `p`,
  coordinate `π`) is one in the sense of `combQX_IsGreenAt` (`combQS_plane_log_norm_sub` for
  `π ∘ (chartAt ℂ p)⁻¹`, whose derivative is nonzero by `combRS_surfMax_mfderiv_eq_zero_iff`,
  as in `combQX_ramIdx_base`).
* `combQS_chart_pole_mem`: the pole of a Green function lies in `S_R` (otherwise `g` is
  harmonic and positive on `S_R ∋ p` with boundary values `0`, against
  `combRS_mharmonic_le_of_tendsto`).
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The closed coordinate disc `|z - c| ≤ ρ` of the preferred chart at `b₀` is contained in the
chart target and its image in `S` is contained in `S_R`. -/
def combQS_Disc (π : S → ℂ) (R : ℝ) (b₀ : S) (c : ℂ) (ρ : ℝ) : Prop :=
  closedBall c ρ ⊆ (chartAt ℂ b₀).target ∧
    (chartAt ℂ b₀).symm '' closedBall c ρ ⊆ combRS_sublevel π R

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The inverse of the chart `φ = chartAt ℂ b₀` maps punctured neighbourhoods of `φ q` into
punctured neighbourhoods of `q`, for `q` in the chart domain. -/
theorem combQS_chart_tendsto_symm_punctured {b₀ q : S} (hq : q ∈ (chartAt ℂ b₀).source) :
    Tendsto (chartAt ℂ b₀).symm (𝓝[≠] (chartAt ℂ b₀ q)) (𝓝[≠] q) := by
  have hqt : chartAt ℂ b₀ q ∈ (chartAt ℂ b₀).target := (chartAt ℂ b₀).map_source hq
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((chartAt ℂ b₀).tendsto_symm hq).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ b₀).open_target.mem_nhds hqt)] with z hz0 hzt h
  apply hz0
  show z = chartAt ℂ b₀ q
  rw [← (chartAt ℂ b₀).right_inv hzt, h]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The chart `φ = chartAt ℂ b₀` maps punctured neighbourhoods of `q` into punctured
neighbourhoods of `φ q`, for `q` in the chart domain. -/
theorem combQS_chart_tendsto_punctured {b₀ q : S} (hq : q ∈ (chartAt ℂ b₀).source) :
    Tendsto (chartAt ℂ b₀) (𝓝[≠] q) (𝓝[≠] (chartAt ℂ b₀ q)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((chartAt ℂ b₀).continuousAt hq).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ b₀).open_source.mem_nhds hq)] with x hx0 hxs h
  apply hx0
  show x = q
  exact (chartAt ℂ b₀).injOn hxs hq h

omit [T2Space S] [ConnectedSpace S] in
/-- With a holomorphic atlas, the transition map `chartAt a ∘ (chartAt b)⁻¹` is complex analytic
at `chartAt b x` for every `x` in both chart domains (`x` need not be `a` or `b`). -/
theorem combQS_chart_analyticAt_transition {a b x : S} (hxa : x ∈ (chartAt ℂ a).source)
    (hxb : x ∈ (chartAt ℂ b).source) :
    AnalyticAt ℂ (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) := by
  apply combRS_surfChart_analyticAt_of_mdiff
  filter_upwards [((chartAt ℂ b).tendsto_symm hxb).eventually
      ((chartAt ℂ a).open_source.mem_nhds hxa),
    (chartAt ℂ b).open_target.mem_nhds ((chartAt ℂ b).map_source hxb)] with z hz hzt
  exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hz).comp z
    (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ b) hzt)

omit [T2Space S] [ConnectedSpace S] in
/-- The transition map `τ = chartAt a ∘ (chartAt b)⁻¹` has nonzero derivative at `chartAt b x`:
it has the analytic local inverse `σ = chartAt b ∘ (chartAt a)⁻¹`, and `σ'(τ z) τ'(z) = 1`. -/
theorem combQS_chart_transition_deriv_ne_zero {a b x : S} (hxa : x ∈ (chartAt ℂ a).source)
    (hxb : x ∈ (chartAt ℂ b).source) :
    deriv (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) ≠ 0 := by
  have hτa : AnalyticAt ℂ (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) :=
    combQS_chart_analyticAt_transition hxa hxb
  have hσa : AnalyticAt ℂ (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) :=
    combQS_chart_analyticAt_transition hxb hxa
  have hτx : (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) = chartAt ℂ a x := by
    simp only [Function.comp_apply, (chartAt ℂ b).left_inv hxb]
  have hid : (chartAt ℂ b ∘ (chartAt ℂ a).symm) ∘ (chartAt ℂ a ∘ (chartAt ℂ b).symm)
      =ᶠ[𝓝 (chartAt ℂ b x)] id := by
    filter_upwards [((chartAt ℂ b).tendsto_symm hxb).eventually
        ((chartAt ℂ a).open_source.mem_nhds hxa),
      (chartAt ℂ b).open_target.mem_nhds ((chartAt ℂ b).map_source hxb)] with z hz hzt
    simp only [Function.comp_apply, id, (chartAt ℂ a).left_inv hz, (chartAt ℂ b).right_inv hzt]
  intro h0
  have h1 : deriv ((chartAt ℂ b ∘ (chartAt ℂ a).symm) ∘ (chartAt ℂ a ∘ (chartAt ℂ b).symm))
      (chartAt ℂ b x) = 1 := by
    rw [hid.deriv_eq]
    exact deriv_id _
  have hσd : DifferentiableAt ℂ (chartAt ℂ b ∘ (chartAt ℂ a).symm)
      ((chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x)) := by
    rw [hτx]
    exact hσa.differentiableAt
  rw [deriv_comp _ hσd hτa.differentiableAt, h0, mul_zero] at h1
  exact zero_ne_one h1

omit [T2Space S] [ConnectedSpace S] in
/-- A function on `S` harmonic at `φ⁻¹ z` (`φ = chartAt ℂ b₀`, `z` in the chart target) is
harmonic at `z` when read in the chart `φ`. -/
theorem combQS_chart_harmonicAt_comp_symm {b₀ : S} {u : S → ℝ} {z : ℂ}
    (hz : z ∈ (chartAt ℂ b₀).target) (hu : combRS_MHarmonicAt u ((chartAt ℂ b₀).symm z)) :
    InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ b₀).symm) z := by
  refine combRS_harmonicAt_comp_mharmonic u (chartAt ℂ b₀).symm z ?_ hu
  filter_upwards [(chartAt ℂ b₀).open_target.mem_nhds hz] with w hw
  exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ b₀) hw

omit [T2Space S] [ConnectedSpace S] in
/-- **The pole of a Green function in an arbitrary chart.** If `g` is a Green function of `S_R`
with pole `q` and `q` lies in the domain of the chart `φ = chartAt ℂ b₀`, then near `φ q`, off
`φ q`, `g ∘ φ⁻¹ = -log |z - φ q| + w` with `w` harmonic at `φ q` (the coefficient `1` of the
logarithmic pole does not depend on the local coordinate). -/
theorem combQS_chart_form {R : ℝ} {b₀ q : S} (hq : q ∈ (chartAt ℂ b₀).source) {g : S → ℝ}
    (hg : combQX_IsGreenAt π R q g) :
    ∃ w : ℂ → ℝ, InnerProductSpace.HarmonicAt w (chartAt ℂ b₀ q) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ b₀ q),
        g ((chartAt ℂ b₀).symm z) = -Real.log ‖z - chartAt ℂ b₀ q‖ + w z := by
  obtain ⟨-, -, -, u, hu, hgu⟩ := hg
  have hqq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have hqt : chartAt ℂ b₀ q ∈ (chartAt ℂ b₀).target := (chartAt ℂ b₀).map_source hq
  have hsq : (chartAt ℂ b₀).symm (chartAt ℂ b₀ q) = q := (chartAt ℂ b₀).left_inv hq
  obtain ⟨w₁, hw₁, hlog⟩ := combQS_plane_log_norm_sub
    (combQS_chart_analyticAt_transition hqq hq) (combQS_chart_transition_deriv_ne_zero hqq hq)
  have hu2 : InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ b₀).symm) (chartAt ℂ b₀ q) :=
    combQS_chart_harmonicAt_comp_symm hqt (by rw [hsq]; exact hu)
  refine ⟨fun z ↦ (u ∘ (chartAt ℂ b₀).symm) z - w₁ z, hu2.sub hw₁, ?_⟩
  filter_upwards [(combQS_chart_tendsto_symm_punctured hq).eventually hgu, hlog] with z hz hl
  simp only [Function.comp_apply, hsq] at hl ⊢
  rw [hz, hl]
  ring

omit [T2Space S] [ConnectedSpace S] in
/-- **The regular part on a coordinate disc.** For a Green function `g` of `S_R` with pole `q`
in the domain of `φ = chartAt ℂ b₀` and a closed coordinate disc of `φ` inside `S_R`, the
function `g ∘ φ⁻¹ + log |z - φ q|` agrees on the disc, off `φ q`, with a function harmonic near
the closed disc. -/
theorem combQS_chart_regular {R : ℝ} {b₀ : S} {c : ℂ} {ρ : ℝ} (hD : combQS_Disc π R b₀ c ρ)
    {q : S} (hq : q ∈ (chartAt ℂ b₀).source) {g : S → ℝ} (hg : combQX_IsGreenAt π R q g) :
    ∃ w : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd w (closedBall c ρ) ∧
      ∀ z ∈ closedBall c ρ, z ≠ chartAt ℂ b₀ q →
        w z = g ((chartAt ℂ b₀).symm z) + Real.log ‖z - chartAt ℂ b₀ q‖ := by
  classical
  obtain ⟨w₀, hw₀, hgw⟩ := combQS_chart_form hq hg
  let w : ℂ → ℝ := fun z ↦ if z = chartAt ℂ b₀ q then w₀ (chartAt ℂ b₀ q)
    else g ((chartAt ℂ b₀).symm z) + Real.log ‖z - chartAt ℂ b₀ q‖
  refine ⟨w, fun z hz ↦ ?_, fun z _ hzq ↦ by simp only [w, hzq, ↓reduceIte]⟩
  by_cases hzz : z = chartAt ℂ b₀ q
  · rw [hzz]
    have heq : w =ᶠ[𝓝 (chartAt ℂ b₀ q)] w₀ := by
      filter_upwards [eventually_nhdsWithin_iff.mp hgw] with y hy
      by_cases hyz : y = chartAt ℂ b₀ q
      · simp only [w, hyz, ↓reduceIte]
      · simp only [w, hyz, ↓reduceIte]
        rw [hy hyz]
        ring
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 hw₀
  · have heq : w =ᶠ[𝓝 z] fun y ↦ (g ∘ (chartAt ℂ b₀).symm) y +
        Real.log ‖y - chartAt ℂ b₀ q‖ := by
      filter_upwards [eventually_ne_nhds hzz] with y hy
      simp only [w, hy, ↓reduceIte, Function.comp_apply]
    have hzt := hD.1 hz
    have hne : (chartAt ℂ b₀).symm z ≠ q := by
      intro h
      apply hzz
      rw [← h, (chartAt ℂ b₀).right_inv hzt]
    have h1 : InnerProductSpace.HarmonicAt (g ∘ (chartAt ℂ b₀).symm) z :=
      combQS_chart_harmonicAt_comp_symm hzt (hg.1 _ (hD.2 ⟨z, hz, rfl⟩) hne)
    have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ ↦ Real.log ‖y - chartAt ℂ b₀ q‖) z :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hzz)
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 (h1.add h2)

omit [T2Space S] [ConnectedSpace S] in
/-- **Lower bound near the pole.** If the closed coordinate disc of radius `ρ` about the pole
`q` (chart `φ = chartAt ℂ b₀`) lies in `S_R`, then `g ∘ φ⁻¹ ≥ log ρ - log |z - φ q|` on it:
the Green function dominates the Green function of the coordinate disc. -/
theorem combQS_chart_lower {R : ℝ} {b₀ q : S} (hq : q ∈ (chartAt ℂ b₀).source) {ρ : ℝ}
    (hρ : 0 < ρ) (hD : combQS_Disc π R b₀ (chartAt ℂ b₀ q) ρ) {g : S → ℝ}
    (hg : combQX_IsGreenAt π R q g) :
    ∀ z ∈ closedBall (chartAt ℂ b₀ q) ρ, z ≠ chartAt ℂ b₀ q →
      Real.log ρ - Real.log ‖z - chartAt ℂ b₀ q‖ ≤ g ((chartAt ℂ b₀).symm z) := by
  obtain ⟨w₀, hw₀, hgw⟩ := combQS_chart_form hq hg
  have hne : ∀ z ∈ closedBall (chartAt ℂ b₀ q) ρ, z ≠ chartAt ℂ b₀ q →
      (chartAt ℂ b₀).symm z ≠ q := by
    intro z hz hzz h
    apply hzz
    rw [← h, (chartAt ℂ b₀).right_inv (hD.1 hz)]
  have hgpos : ∀ z ∈ closedBall (chartAt ℂ b₀ q) ρ, z ≠ chartAt ℂ b₀ q →
      0 < g ((chartAt ℂ b₀).symm z) :=
    fun z hz hzz ↦ hg.2.1 _ (hD.2 ⟨z, hz, rfl⟩) (hne z hz hzz)
  set v : ℂ → ℝ := fun z ↦ Real.log ρ - Real.log ‖z - chartAt ℂ b₀ q‖ -
    (g ∘ (chartAt ℂ b₀).symm) z with hv
  have hvh : ∀ z ∈ closedBall (chartAt ℂ b₀ q) ρ, z ≠ chartAt ℂ b₀ q →
      InnerProductSpace.HarmonicAt v z := by
    intro z hz hzz
    have h1 : InnerProductSpace.HarmonicAt (g ∘ (chartAt ℂ b₀).symm) z :=
      combQS_chart_harmonicAt_comp_symm (hD.1 hz)
        (hg.1 _ (hD.2 ⟨z, hz, rfl⟩) (hne z hz hzz))
    have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ ↦ Real.log ‖y - chartAt ℂ b₀ q‖) z :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hzz)
    exact ((InnerProductSpace.harmonicAt_const (Real.log ρ)).sub h2).sub h1
  have key := combRS_harmonic_le_zero_of_finite (U := ball (chartAt ℂ b₀ q) ρ) isOpen_ball
    isBounded_ball (Set.finite_singleton (chartAt ℂ b₀ q)) (u := v)
    (fun z hz ↦ hvh z (ball_subset_closedBall hz.1) hz.2) ?_ ?_
  · intro z hz hzz
    rcases (mem_closedBall.1 hz).eq_or_lt with heq | hlt
    · have hn : ‖z - chartAt ℂ b₀ q‖ = ρ := by
        rw [← dist_eq_norm]
        exact heq
      rw [hn, sub_self]
      exact (hgpos z hz hzz).le
    · have h3 := key z ⟨mem_ball.2 hlt, hzz⟩
      simp only [hv, Function.comp_apply] at h3
      linarith
  · rintro e ⟨he, -⟩
    rw [Set.mem_singleton_iff] at he
    rw [he]
    refine ⟨Real.log ρ - w₀ (chartAt ℂ b₀ q) + 1, ?_⟩
    have hc : ∀ᶠ z in 𝓝 (chartAt ℂ b₀ q), w₀ (chartAt ℂ b₀ q) - 1 < w₀ z :=
      hw₀.1.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hgw, nhdsWithin_le_nhds hc] with z hz hz1
    simp only [hv, Function.comp_apply]
    rw [hz]
    linarith
  · intro ζ hζ ε hε
    rw [frontier_ball _ hρ.ne'] at hζ
    have hζc : ζ ∈ closedBall (chartAt ℂ b₀ q) ρ := sphere_subset_closedBall hζ
    have hζz : ζ ≠ chartAt ℂ b₀ q := by
      rintro rfl
      rw [mem_sphere, dist_self] at hζ
      exact hρ.ne hζ
    have hcont : ContinuousAt v ζ := (hvh ζ hζc hζz).1.continuousAt
    have hlt : v ζ < ε := by
      have h1 := hgpos ζ hζc hζz
      have h2 : ‖ζ - chartAt ℂ b₀ q‖ = ρ := by
        rw [← dist_eq_norm]
        exact hζ
      simp only [hv, Function.comp_apply, h2, sub_self]
      linarith
    exact nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds hlt))

omit [T2Space S] [ConnectedSpace S] in
/-- **The two normalisations agree at `p`.** A Green function of `S_R` with pole `p` in the
sense of `combRS_IsGreenFn` (singularity `-log |π|`, `π` a local coordinate at the unramified
point `p`) is a Green function in the sense of `combQX_IsGreenAt` (singularity `-log |t|` in
the chart coordinate). -/
theorem combQS_chart_isGreenAt (hπ : combRS_CoverData π p) {R : ℝ} {g : S → ℝ} {r : ℝ}
    (hg : combRS_IsGreenFn π p R g r) : combQX_IsGreenAt π R p g := by
  obtain ⟨hgh, hgp, hgb, u, hu, -, hgu⟩ := hg
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hz₀ : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpp
  have han : AnalyticAt ℂ (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    combRS_surfMax_analyticAt_chart hπ.holo p hz₀
  have hd : deriv (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun h0 ↦
    hπ.unram ((combRS_surfMax_mfderiv_eq_zero_iff hπ.holo p p hpp).mpr h0)
  obtain ⟨w₁, hw₁, hlog⟩ := combQS_plane_log_norm_sub han hd
  have hw₁m : combRS_MHarmonicAt (w₁ ∘ chartAt ℂ p) p :=
    combRS_greenSubh_mharmonicAt_comp_chart hpp hw₁
  refine ⟨hgh, hgp, hgb, fun x ↦ u x - (w₁ ∘ chartAt ℂ p) x,
    combRS_mharmonicAt_sub hu hw₁m, ?_⟩
  filter_upwards [hgu, (combQS_chart_tendsto_punctured hpp).eventually hlog,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds hpp)] with x hx hl hxs
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv hxs, (chartAt ℂ p).left_inv hpp,
    hπ.over0, sub_zero] at hl ⊢
  rw [hx, hl]
  ring

omit [T2Space S] in
/-- **The pole lies in `S_R`.** If `g` is a Green function of `S_R` (`R > 0`) with pole `q` in
the sense of `combQX_IsGreenAt`, then `q ∈ S_R`. -/
theorem combQS_chart_pole_mem (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q : S}
    {g : S → ℝ} (hg : combQX_IsGreenAt π R q g) : q ∈ combRS_sublevel π R := by
  by_contra hq
  have := combRS_noncompactSpace hπ
  obtain ⟨hSo, hpS⟩ := combRS_greenSchwarz_sublevel hπ hR
  have hne : ∀ x ∈ combRS_sublevel π R, x ≠ q := fun x hx h ↦ hq (h ▸ hx)
  have hle := combRS_mharmonic_le_of_tendsto hSo (combRS_isCompact_closure_sublevel hπ R)
    (fun x hx ↦ hg.1 x hx (hne x hx)) (M := 0)
    (fun z hz ε hε ↦ (hg.2.2.1 z hz).eventually_lt_const (by linarith))
  exact absurd (hg.2.1 p hpS (hne p hpS)) (not_lt.2 (hle p hpS))

end

end Ising3D
