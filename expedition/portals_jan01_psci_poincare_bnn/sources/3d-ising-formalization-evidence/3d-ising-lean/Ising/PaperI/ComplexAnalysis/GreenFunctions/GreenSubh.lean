import Ising.PaperI.ComplexAnalysis.Coverings.SurfMax

/-!
# Stage G4a: continuous subharmonic functions and Poisson modification on `S` (locked statements)

Potential theory on a Riemann surface for the existence of the Green function by Perron's method
(`manuscript/ising_obstructions_combined.tex` l.2433, l.2445, which cite Farkas-Kra Ch. IV).
Subharmonicity is the chart-free comparison property `combRS_SubharmonicOn` (`CombRSDefs.lean`).

Routes.
* `combRS_subharmonicOn_max`, `combRS_subharmonicOn_mono`: immediate from the definition; proved
  below.
* `combRS_subharmonicOn_of_mharmonic`: `v - h` is harmonic on `W`, `≤ 0` on the frontier;
  `combRS_mharmonic_le_of_tendsto` (continuity on `closure W` gives the frontier condition).
* `combRS_subharmonicOn_of_local_support`: if `v - h` had a positive maximum `M` on the compact
  `closure W` at an interior point `q₀`, a harmonic `u ≤ v` near `q₀` with `u q₀ = v q₀` makes
  `u - h` attain a local maximum `M` at `q₀`, hence `u - h ≡ M` near `q₀` (strong principle in a
  chart, `combRS_harmonic_eventually_eq_of_isLocalMax`), hence `v - h ≡ M` near `q₀`; so the
  set `{q ∈ closure W | v q - h q = M}` is open and closed in `S`, nonempty and compact, which
  contradicts `NoncompactSpace S` on the connected `S`.
* `combRS_poissonMod_spec`: on the disc, `poissonMod v q r = P[v ∘ chart.symm] ∘ chart` is
  harmonic (`combRS_poisson_harmonic`, `combRS_greenSubh_mharmonicAt_comp_chart`) and continuous
  up to the circle (`combRS_poisson_tendsto`), so continuous on `U`; `v ≤ P[v]` on the disc
  because `v` is subharmonic (definition with `W` = the disc image); subharmonicity of the
  modification: for `W`, `h` with `poissonMod ≤ h` on `∂W`, first `v ≤ h` on `W`, then on
  `W ∩ disc` the harmonic `P[v] - h` is `≤ 0` on `∂(W ∩ disc)` (`combRS_mharmonic_le_of_tendsto`).
* `combRS_poissonMod_mono`: positivity of `poissonKernel` on the open disc.

Manifold hypothesis. The section variable `[IsManifold 𝓘(ℂ) ω S]` (`ω` from `scoped ContDiff`,
analytic chart changes) is needed only for `combRS_poissonMod_spec`, through the analyticity of
chart changes (`combRS_greenSubh_analyticAt_transition`) and harmonic after holomorphic
(`combRS_greenSubh_mharmonicAt_comp_chart`, proved here without the chart lemmas of
`CombRSSurfChart.lean`). Without it that statement is false: on `S = ℂ` with `chartAt 0 = id`
and `chartAt x = ψ` for `x ≠ 0`, `ψ` a non-smooth homeomorphism equal to the identity off a small
disc inside the Poisson disc, `v = Re ∘ ψ` is subharmonic but its modification equals `Re` on the
disc, which is not harmonic in the chart `ψ`. The other locked statements need no chart
compatibility; `combRS_subharmonicOn_of_mharmonic` keeps the instance only because
`combRS_mharmonic_le_of_tendsto` assumes it. The hypothesis `IsOpen U` of
`combRS_poissonMod_spec` is not used (binder renamed `_hU`).
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The maximum of two subharmonic functions is subharmonic. -/
theorem combRS_subharmonicOn_max {v w : S → ℝ} {U : Set S} (hv : combRS_SubharmonicOn v U)
    (hw : combRS_SubharmonicOn w U) : combRS_SubharmonicOn (fun q ↦ max (v q) (w q)) U := by
  refine ⟨ContinuousOn.sup hv.1 hw.1, fun W hW hWc hWU h hh hhh hle q hq ↦ ?_⟩
  exact max_le (hv.2 W hW hWc hWU h hh hhh (fun x hx ↦ (le_max_left _ _).trans (hle x hx)) q hq)
    (hw.2 W hW hWc hWU h hh hhh (fun x hx ↦ (le_max_right _ _).trans (hle x hx)) q hq)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Subharmonicity passes to subsets. -/
theorem combRS_subharmonicOn_mono {v : S → ℝ} {U V : Set S} (hv : combRS_SubharmonicOn v U)
    (hVU : V ⊆ U) : combRS_SubharmonicOn v V :=
  ⟨hv.1.mono hVU, fun W hW hWc hWV ↦ hv.2 W hW hWc (hWV.trans hVU)⟩

omit [T2Space S] [IsManifold 𝓘(ℂ) ω S] in
/-- A continuous function harmonic on `U` is subharmonic on `U`. -/
theorem combRS_subharmonicOn_of_mharmonic [NoncompactSpace S] {v : S → ℝ} {U : Set S}
    (hc : ContinuousOn v U) (hh : ∀ q ∈ U, combRS_MHarmonicAt v q) :
    combRS_SubharmonicOn v U := by
  refine ⟨hc, fun W hW hWc hWU h hhc hhh hfr x hxW ↦ ?_⟩
  have key := combRS_mharmonic_le_of_tendsto hW hWc (u := fun y ↦ v y - h y) (M := 0)
    (fun y hy ↦ (hh y (hWU (subset_closure hy))).sub (hhh y hy)) ?_ x hxW
  · linarith
  intro y₀ hy₀ ε hε
  have hy₀W : y₀ ∈ closure W := frontier_subset_closure hy₀
  have hcont : ContinuousWithinAt (fun y ↦ v y - h y) (closure W) y₀ :=
    ((hc y₀ (hWU hy₀W)).mono hWU).sub (hhc y₀ hy₀W)
  have hlt : v y₀ - h y₀ < 0 + ε := by linarith [hfr y₀ hy₀]
  exact (hcont.eventually_lt_const hlt).filter_mono (nhdsWithin_mono y₀ subset_closure)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Strong local maximum principle on `S`.** A function harmonic at `x` with a local maximum
at `x` is constant near `x` (read in the preferred chart at `x`). -/
theorem combRS_greenSubh_eventually_eq_of_isLocalMax {w : S → ℝ} {x : S}
    (hw : combRS_MHarmonicAt w x) (hmax : IsLocalMax w x) : ∀ᶠ y in 𝓝 x, w y = w x := by
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hsymm : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have h0 := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hx)
    rwa [ContinuousAt, (chartAt ℂ x).left_inv hx] at h0
  have hmax' : IsLocalMax (w ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    have h0 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), w ((chartAt ℂ x).symm z) ≤ w x :=
      hsymm.eventually hmax
    filter_upwards [h0] with z hz
    simpa only [Function.comp_apply, (chartAt ℂ x).left_inv hx] using hz
  have h1 := combRS_harmonic_eventually_eq_of_isLocalMax hw hmax'
  filter_upwards [(chartAt ℂ x).continuousAt hx |>.eventually h1,
    (chartAt ℂ x).eventually_left_inverse hx] with y hy hy'
  simpa only [Function.comp_apply, hy', (chartAt ℂ x).left_inv hx] using hy

omit [T2Space S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Local harmonic support criterion.** A continuous function that at every point of `U` has a
harmonic minorant near the point touching it at the point is subharmonic on `U` (covers
`max (log (ρ/|π|), 0)` and `0`). -/
theorem combRS_subharmonicOn_of_local_support [NoncompactSpace S] {v : S → ℝ} {U : Set S}
    (hc : ContinuousOn v U)
    (hsupp : ∀ q ∈ U, ∃ u : S → ℝ, combRS_MHarmonicAt u q ∧ u q = v q ∧
      ∀ᶠ x in 𝓝 q, u x ≤ v x) :
    combRS_SubharmonicOn v U := by
  refine ⟨hc, fun W hW hWc hWU h hhc hhh hfr x hxW ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hfc : ContinuousOn (fun y ↦ v y - h y) (closure W) := (hc.mono hWU).sub hhc
  obtain ⟨x₀, hx₀, hmax⟩ := hWc.exists_isMaxOn ⟨x, subset_closure hxW⟩ hfc
  have hmax2 : ∀ y ∈ closure W, v y - h y ≤ v x₀ - h x₀ := fun y hy ↦ hmax hy
  have hMpos : 0 < v x₀ - h x₀ := (sub_pos.2 hlt).trans_le (hmax2 x (subset_closure hxW))
  set A : Set S := closure W ∩ (fun y ↦ v y - h y) ⁻¹' {v x₀ - h x₀}
  have hAW : A ⊆ W := by
    rintro y ⟨hyc, hyM⟩
    by_contra hyW
    have hyf : y ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨hyc, hyW⟩
    have h1 := hfr y hyf
    have h2 : v y - h y = v x₀ - h x₀ := hyM
    linarith
  have hAclosed : IsClosed A :=
    hfc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hyA
    have hyW := hAW hyA
    have hyM : v y - h y = v x₀ - h x₀ := hyA.2
    obtain ⟨u, hu, huv, hule⟩ := hsupp y (hWU (subset_closure hyW))
    have hloc : IsLocalMax (fun z ↦ u z - h z) y := by
      have h0 : ∀ᶠ z in 𝓝 y, u z - h z ≤ u y - h y := by
        filter_upwards [hule, hW.mem_nhds hyW] with z hz hzW
        have h3 := hmax2 z (subset_closure hzW)
        linarith
      exact h0
    have hsub : combRS_MHarmonicAt (fun z ↦ u z - h z) y := hu.sub (hhh y hyW)
    have heq := combRS_greenSubh_eventually_eq_of_isLocalMax hsub hloc
    filter_upwards [heq, hule, hW.mem_nhds hyW] with z hz hzu hzW
    refine ⟨subset_closure hzW, ?_⟩
    have h3 := hmax2 z (subset_closure hzW)
    have h4 : v z - h z = v x₀ - h x₀ := by linarith
    exact h4
  have hAne : A ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨x₀, hx₀, rfl⟩
  have hAuniv : A = Set.univ := (isClopen_iff.1 ⟨hAclosed, hAopen⟩).resolve_left hAne
  have hcomp : IsCompact (Set.univ : Set S) :=
    hWc.of_isClosed_subset isClosed_univ (hAuniv ▸ Set.inter_subset_left)
  exact noncompact_univ S hcomp

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Off the open disc the Poisson modification does not change `v`. -/
theorem combRS_poissonMod_eq_of_not_mem {v : S → ℝ} {q x : S} {r : ℝ}
    (hx : ¬ (x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r)) :
    combRS_poissonMod v q r x = v x := by
  simp only [combRS_poissonMod, hx, ite_false]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Inside the open disc the Poisson modification is the Poisson integral of the boundary values
`v ∘ e.symm`, evaluated at the chart image. -/
theorem combRS_greenSubh_poissonMod_of_mem {v : S → ℝ} {q x : S} {r : ℝ}
    (hx : x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r) :
    combRS_poissonMod v q r x =
      combRS_poisson (v ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) r (chartAt ℂ q x) := by
  simp only [combRS_poissonMod, hx, and_self, ↓reduceIte]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- On an admissible disc, the boundary function `v ∘ e.symm` (`e` the preferred chart at `q`) is
continuous on the closed disc. -/
theorem combRS_greenSubh_continuousOn_comp_symm {v : S → ℝ} {U : Set S} (hv : ContinuousOn v U)
    {q : S} {r : ℝ} (hd : combRS_AdmDisc U q r) :
    ContinuousOn (v ∘ (chartAt ℂ q).symm) (closedBall (chartAt ℂ q q) r) :=
  hv.comp ((chartAt ℂ q).continuousOn_symm.mono hd.2.2.1) (fun z hz ↦ hd.2.2.2 ⟨z, hz, rfl⟩)

omit [T2Space S] [ConnectedSpace S] in
/-- With a holomorphic atlas, the transition map `chartAt q ∘ (chartAt x).symm` is complex
analytic at `chartAt x x` for every `x` in the source of `chartAt q`. -/
theorem combRS_greenSubh_analyticAt_transition {q x : S}
    (hx : x ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ q ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hsymm : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have h0 := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxx)
    rwa [ContinuousAt, (chartAt ℂ x).left_inv hxx] at h0
  have hN : ∀ᶠ y in 𝓝 x, y ∈ (chartAt ℂ x).source ∧ y ∈ (chartAt ℂ q).source := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxx,
      (chartAt ℂ q).open_source.mem_nhds hx] with y h1 h2 using ⟨h1, h2⟩
  filter_upwards [hsymm.eventually hN,
    (chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hxx)] with z hz hzt
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ q) ((chartAt ℂ x).symm z) :=
    (mdifferentiable_chart (I := 𝓘(ℂ)) q).mdifferentiableAt hz.2
  rw [mdifferentiableAt_iff_of_mem_source (x := x)
    (y := chartAt ℂ q ((chartAt ℂ x).symm z)) hz.1 (mem_chart_source _ _)] at hmd
  have h2 := hmd.2
  simp only [extChartAt_model_space_eq_id, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    differentiableWithinAt_univ, PartialEquiv.refl_coe, Function.id_comp,
    Function.comp_id, Function.comp_apply, id_eq, (chartAt ℂ x).right_inv hzt] at h2
  exact h2

omit [T2Space S] [ConnectedSpace S] in
/-- With a holomorphic atlas, a function harmonic at `chartAt q x` composed with the chart at `q`
is harmonic at `x` (read in the preferred chart at `x`). -/
theorem combRS_greenSubh_mharmonicAt_comp_chart {P : ℂ → ℝ} {q x : S}
    (hx : x ∈ (chartAt ℂ q).source) (hP : InnerProductSpace.HarmonicAt P (chartAt ℂ q x)) :
    combRS_MHarmonicAt (P ∘ chartAt ℂ q) x := by
  have hτ := combRS_greenSubh_analyticAt_transition hx
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hτx : (chartAt ℂ q ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = chartAt ℂ q x := by
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv hxx]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP.eventually
  obtain ⟨F, hF, hFP⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy ↦ hball y hy)
  have hFτ : AnalyticAt ℂ (F ∘ (chartAt ℂ q ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) := by
    refine AnalyticAt.comp ?_ hτ
    rw [hτx]
    exact hF _ (mem_ball_self hε)
  have hev : (fun z ↦ (F ((chartAt ℂ q ∘ (chartAt ℂ x).symm) z)).re) =ᶠ[𝓝 (chartAt ℂ x x)]
      (P ∘ chartAt ℂ q) ∘ (chartAt ℂ x).symm := by
    have hmem : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        (chartAt ℂ q ∘ (chartAt ℂ x).symm) z ∈ ball (chartAt ℂ q x) ε := by
      apply hτ.continuousAt.preimage_mem_nhds
      rw [hτx]
      exact ball_mem_nhds _ hε
    filter_upwards [hmem] with z hz
    exact hFP hz
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).1 hFτ.harmonicAt_re

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Near a point of the open disc the Poisson modification is the Poisson integral composed with
the chart at `q`. -/
theorem combRS_greenSubh_poissonMod_eventuallyEq {v : S → ℝ} {q x : S} {r : ℝ}
    (hx : x ∈ (chartAt ℂ q).source) (hxb : chartAt ℂ q x ∈ ball (chartAt ℂ q q) r) :
    combRS_poissonMod v q r =ᶠ[𝓝 x]
      combRS_poisson (v ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) r ∘ chartAt ℂ q := by
  filter_upwards [((chartAt ℂ q).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, hxb⟩]
    with y hy
  exact combRS_greenSubh_poissonMod_of_mem hy

omit [T2Space S] [ConnectedSpace S] in
/-- With a holomorphic atlas, the Poisson modification on an admissible disc is harmonic at every
point of the open disc. -/
theorem combRS_greenSubh_poissonMod_mharmonic {v : S → ℝ} {U : Set S}
    (hv : ContinuousOn v U) {q : S} {r : ℝ} (hd : combRS_AdmDisc U q r) {x : S}
    (hx : x ∈ (chartAt ℂ q).source) (hxb : chartAt ℂ q x ∈ ball (chartAt ℂ q q) r) :
    combRS_MHarmonicAt (combRS_poissonMod v q r) x := by
  have hφ := (combRS_greenSubh_continuousOn_comp_symm hv hd).mono sphere_subset_closedBall
  rw [combRS_mharmonicAt_congr (combRS_greenSubh_poissonMod_eventuallyEq hx hxb)]
  exact combRS_greenSubh_mharmonicAt_comp_chart hx (combRS_poisson_harmonic hd.2.1 hφ _ hxb)

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The closure of the open disc image `{x ∈ source, |e x - e q| < r}` of an admissible disc is
contained in the compact image `e.symm '' closedBall (e q) r` of the closed disc. -/
theorem combRS_greenSubh_closure_disc_subset {U : Set S} {q : S} {r : ℝ}
    (hd : combRS_AdmDisc U q r) :
    closure ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r) ⊆
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r := by
  have hK : IsCompact ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono hd.2.2.1)
  refine closure_minimal ?_ hK.isClosed
  rintro x ⟨hxs, hxb⟩
  exact ⟨chartAt ℂ q x, ball_subset_closedBall hxb, (chartAt ℂ q).left_inv hxs⟩

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The closure of the open disc image of an admissible disc is compact and lies in `U`. -/
theorem combRS_greenSubh_closure_disc {U : Set S} {q : S} {r : ℝ}
    (hd : combRS_AdmDisc U q r) :
    IsCompact (closure ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)) ∧
      closure ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r) ⊆ U := by
  have hK : IsCompact ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono hd.2.2.1)
  exact ⟨hK.of_isClosed_subset isClosed_closure (combRS_greenSubh_closure_disc_subset hd),
    (combRS_greenSubh_closure_disc_subset hd).trans hd.2.2.2⟩

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The Poisson modification of a function continuous on `U` on an admissible disc is continuous
on `U` (boundary continuity of the Poisson integral at the circle). -/
theorem combRS_greenSubh_poissonMod_continuousOn {v : S → ℝ} {U : Set S}
    (hv : ContinuousOn v U) {q : S} {r : ℝ} (hd : combRS_AdmDisc U q r) :
    ContinuousOn (combRS_poissonMod v q r) U := by
  intro x hxU
  have hφ := (combRS_greenSubh_continuousOn_comp_symm hv hd).mono sphere_subset_closedBall
  by_cases hxD : x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r
  · have hP := (combRS_poisson_harmonic hd.2.1 hφ _ hxD.2).1.continuousAt
    have hc : ContinuousAt
        (combRS_poisson (v ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) r ∘ chartAt ℂ q) x :=
      hP.comp ((chartAt ℂ q).continuousAt hxD.1)
    exact (hc.congr (combRS_greenSubh_poissonMod_eventuallyEq hxD.1 hxD.2).symm).continuousWithinAt
  have hvx : combRS_poissonMod v q r x = v x := combRS_poissonMod_eq_of_not_mem hxD
  by_cases hxc : x ∈ closure ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)
  · obtain ⟨z, hz, rfl⟩ := combRS_greenSubh_closure_disc_subset hd hxc
    have hzt : z ∈ (chartAt ℂ q).target := hd.2.2.1 hz
    have hxs : (chartAt ℂ q).symm z ∈ (chartAt ℂ q).source := (chartAt ℂ q).map_target hzt
    have hex : chartAt ℂ q ((chartAt ℂ q).symm z) = z := (chartAt ℂ q).right_inv hzt
    have hzs : z ∈ sphere (chartAt ℂ q q) r := by
      have hzb : z ∉ ball (chartAt ℂ q q) r := by
        intro h
        refine hxD ⟨hxs, ?_⟩
        rw [hex]
        exact h
      rw [mem_sphere, eq_iff_le_not_lt]
      exact ⟨mem_closedBall.1 hz, hzb⟩
    rw [← Set.inter_union_sdiff U
      ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)]
    refine ContinuousWithinAt.union ?_ ?_
    · have h1 : Tendsto (chartAt ℂ q) (𝓝[U ∩ ((chartAt ℂ q).source ∩
          chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)] ((chartAt ℂ q).symm z))
          (𝓝[ball (chartAt ℂ q q) r] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦ hy.2.2⟩
        have h2 := ((chartAt ℂ q).continuousAt hxs).tendsto
        rw [hex] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h3 := (combRS_poisson_tendsto hd.2.1 hφ hzs).comp h1
      rw [ContinuousWithinAt, hvx]
      refine h3.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
      exact (combRS_greenSubh_poissonMod_of_mem hy.2).symm
    · refine ((hv _ hxU).mono Set.sdiff_subset).congr (fun y hy ↦ ?_) hvx
      exact combRS_poissonMod_eq_of_not_mem hy.2
  · have hev : combRS_poissonMod v q r =ᶠ[𝓝 x] v := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact combRS_poissonMod_eq_of_not_mem fun h ↦ hy (subset_closure h)
    exact (hv x hxU).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds hev) hvx

/-- **Poisson modification** on an admissible disc: the modification of a subharmonic `v` is
subharmonic on `U`, dominates `v` on `U`, and is harmonic on the open disc. -/
theorem combRS_poissonMod_spec [NoncompactSpace S] {v : S → ℝ} {U : Set S} (_hU : IsOpen U)
    (hv : combRS_SubharmonicOn v U) {q : S} {r : ℝ} (hd : combRS_AdmDisc U q r) :
    combRS_SubharmonicOn (combRS_poissonMod v q r) U ∧
      (∀ x ∈ U, v x ≤ combRS_poissonMod v q r x) ∧
      ∀ x ∈ (chartAt ℂ q).source, chartAt ℂ q x ∈ ball (chartAt ℂ q q) r →
        combRS_MHarmonicAt (combRS_poissonMod v q r) x := by
  have hc := combRS_greenSubh_poissonMod_continuousOn hv.1 hd
  have hharm : ∀ x ∈ (chartAt ℂ q).source, chartAt ℂ q x ∈ ball (chartAt ℂ q q) r →
      combRS_MHarmonicAt (combRS_poissonMod v q r) x :=
    fun x hx hxb ↦ combRS_greenSubh_poissonMod_mharmonic hv.1 hd hx hxb
  have hDo : IsOpen ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r) :=
    (chartAt ℂ q).isOpen_inter_preimage isOpen_ball
  obtain ⟨hDc, hDU⟩ := combRS_greenSubh_closure_disc hd
  have hle : ∀ x ∈ U, v x ≤ combRS_poissonMod v q r x := by
    intro x hxU
    by_cases hxD : x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r
    · refine hv.2 _ hDo hDc hDU _ (hc.mono hDU) (fun y hy ↦ hharm y hy.1 hy.2) ?_ x hxD
      intro y hy
      rw [hDo.frontier_eq] at hy
      rw [combRS_poissonMod_eq_of_not_mem hy.2]
    · rw [combRS_poissonMod_eq_of_not_mem hxD]
  refine ⟨⟨hc, ?_⟩, hle, hharm⟩
  intro W hW hWc hWU h hhc hhh hfr x hxW
  have hvW : ∀ y ∈ W, v y ≤ h y := hv.2 W hW hWc hWU h hhc hhh
    (fun y hy ↦ (hle y (hWU (frontier_subset_closure hy))).trans (hfr y hy))
  by_cases hxD : x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r
  swap
  · rw [combRS_poissonMod_eq_of_not_mem hxD]
    exact hvW x hxW
  have hGo : IsOpen (W ∩ ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)) :=
    hW.inter hDo
  have hGc : closure (W ∩ ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) r)) ⊆
      closure W := closure_mono Set.inter_subset_left
  have key := combRS_mharmonic_le_of_tendsto hGo (hWc.of_isClosed_subset isClosed_closure hGc)
    (u := fun y ↦ combRS_poissonMod v q r y - h y) (M := 0)
    (fun y hy ↦ (hharm y hy.2.1 hy.2.2).sub (hhh y hy.1)) ?_ x ⟨hxW, hxD⟩
  · linarith
  intro y₀ hy₀ ε hε
  have hy₀W : y₀ ∈ closure W := hGc (frontier_subset_closure hy₀)
  have hval : combRS_poissonMod v q r y₀ - h y₀ < 0 + ε := by
    by_cases hyW : y₀ ∈ W
    · have hyD : ¬ (y₀ ∈ (chartAt ℂ q).source ∧ chartAt ℂ q y₀ ∈ ball (chartAt ℂ q q) r) := by
        intro hyD
        rw [hGo.frontier_eq] at hy₀
        exact hy₀.2 ⟨hyW, hyD⟩
      rw [combRS_poissonMod_eq_of_not_mem hyD]
      linarith [hvW y₀ hyW]
    · have hyf : y₀ ∈ frontier W := by
        rw [hW.frontier_eq]
        exact ⟨hy₀W, hyW⟩
      linarith [hfr y₀ hyf]
  have hcont : ContinuousWithinAt (fun y ↦ combRS_poissonMod v q r y - h y) (closure W) y₀ :=
    ((hc y₀ (hWU hy₀W)).mono hWU).sub (hhc y₀ hy₀W)
  exact (hcont.eventually_lt_const hval).filter_mono
    (nhdsWithin_mono y₀ (Set.inter_subset_left.trans subset_closure))

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The Poisson modification is monotone in the function (positivity of the Poisson kernel). -/
theorem combRS_poissonMod_mono {v w : S → ℝ} {U : Set S} (hv : combRS_SubharmonicOn v U)
    (hw : combRS_SubharmonicOn w U) {q : S} {r : ℝ} (hd : combRS_AdmDisc U q r)
    (hvw : ∀ x ∈ U, v x ≤ w x) :
    ∀ x ∈ U, combRS_poissonMod v q r x ≤ combRS_poissonMod w q r x := by
  intro x hxU
  by_cases hxD : x ∈ (chartAt ℂ q).source ∧ chartAt ℂ q x ∈ ball (chartAt ℂ q q) r
  · rw [combRS_greenSubh_poissonMod_of_mem hxD, combRS_greenSubh_poissonMod_of_mem hxD]
    have hr : 0 < r := hd.2.1
    have hb : chartAt ℂ q x ∈ ball (chartAt ℂ q q) r := hxD.2
    have hns : chartAt ℂ q x ∉ sphere (chartAt ℂ q q) |r| := by
      rw [abs_of_pos hr, mem_sphere_iff_norm]
      rw [mem_ball_iff_norm] at hb
      exact hb.ne
    have hk : ContinuousOn (poissonKernel (chartAt ℂ q q) (chartAt ℂ q x))
        (sphere (chartAt ℂ q q) |r|) := continuousOn_poissonKernel_sphere hns
    have hvs := (combRS_greenSubh_continuousOn_comp_symm hv.1 hd).mono sphere_subset_closedBall
    have hws := (combRS_greenSubh_continuousOn_comp_symm hw.1 hd).mono sphere_subset_closedBall
    rw [← abs_of_pos hr] at hvs hws
    unfold combRS_poisson
    refine Real.circleAverage_mono (hk.smul hvs).circleIntegrable'
      (hk.smul hws).circleIntegrable' fun z hz ↦ ?_
    have hz' : z ∈ sphere (chartAt ℂ q q) r := by rwa [abs_of_pos hr] at hz
    have hpos : 0 ≤ poissonKernel (chartAt ℂ q q) (chartAt ℂ q x) z := by
      rw [poissonKernel_def]
      refine div_nonneg ?_ (sq_nonneg _)
      have h1 : ‖z - chartAt ℂ q q‖ = r := mem_sphere_iff_norm.1 hz'
      have h2 : ‖chartAt ℂ q x - chartAt ℂ q q‖ < r := mem_ball_iff_norm.1 hb
      rw [h1, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    have hzU : (chartAt ℂ q).symm z ∈ U := hd.2.2.2 ⟨z, sphere_subset_closedBall hz', rfl⟩
    simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hvw _ hzU) hpos
  · rw [combRS_poissonMod_eq_of_not_mem hxD, combRS_poissonMod_eq_of_not_mem hxD]
    exact hvw x hxU

end

end Ising3D
