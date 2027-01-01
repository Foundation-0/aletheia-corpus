import Ising.PaperI.ComplexAnalysis.Coverings.SurfChart

/-!
# Stage G0b: maximum principle, sublevel sets and fibres of `π`

Global facts on a connected Riemann surface `S` with a proper holomorphic map `π : S → ℂ` of
finite degree and an unramified point `p` over `0` (`combRS_CoverData π p`), for Lemma `lem:green`
(`manuscript/ising_obstructions_combined.tex` l.2440-2445). All statements are proved here; the
file uses no statement of the upstream stages that is not yet proved.

Routes.
* Chart helpers: neighbourhoods in `S` are infinite, so the finite-degree map `π` is nowhere
  locally constant (`combRS_surfMax_not_eventually_const`); `π` read in a chart is analytic
  (`mdifferentiableAt_atlas_symm`); on a chart source, `dπ = 0` iff the chart derivative vanishes
  (`combRS_surfMax_mfderiv_eq_zero_iff`, chain rule both ways).
* `combRS_noncompactSpace`: if `S` were compact, `π` would be constant
  (`MDifferentiable.exists_eq_const_of_compactSpace`), contradicting finite fibres.
* `combRS_mharmonic_le_of_tendsto`: if `u > M` somewhere, a superlevel set
  `{u ≥ c}`, `c > M`, is closed (the frontier condition keeps it away from `frontier W`) and
  compact, so `u` attains its maximum over `W`; the maximum set is open by the strong local
  maximum principle (`combRS_surfMax_plane_eventually_eq_of_isLocalMax`: `‖exp F‖` with
  `u = Re F`, maximum modulus) and closed, hence all of the connected `S`, so `W = S` would be
  compact.
* `combRS_isOpenMap_proj`: `AnalyticAt.eventually_constant_or_nhds_le_map_nhds` in charts.
* `combRS_closure_sublevel`, `combRS_frontier_sublevel`: preimages of closures and frontiers
  under the open continuous `π`; `combRS_isCompact_closure_sublevel`: properness.
* `combRS_sublevel_diff_connected` (l.2445): the image of a component of `S_R` is open and closed
  in `|z| < R`, so it meets `π⁻¹(0)`; paths from `p` to the finitely many points of `π⁻¹(0)` lie in
  `S_R` for large `R`, so `S_R` is connected; a punctured chart disc (polar coordinates) shows that
  removing `p` keeps it connected.
* `combRS_nonRegular_finite`: critical points are isolated (identity theorem for the chart
  derivative), hence finitely many in the compact `π⁻¹(closedBall 0 R)`.
* `combRS_local_sections`: the fibre is finite (`finDeg`); at each fibre point the analytic local
  inverse of `π` in the chart (`AnalyticAt.analyticAt_localInverse`) is a holomorphic section that
  is a left inverse of `π` near that point (`combRS_surfMax_local_coord`); `π` is a closed map, so
  near `z₀` every fibre lies in the union of these neighbourhoods.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-! ## Chart helpers -/

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Every neighbourhood of a point of `S` is infinite: the chart maps it onto a neighbourhood of
a point of `ℂ`. -/
theorem combRS_surfMax_infinite_of_mem_nhds {N : Set S} {q : S} (hN : N ∈ 𝓝 q) :
    N.Infinite := by
  intro hfin
  have h1 : (chartAt ℂ q) '' N ∈ 𝓝 (chartAt ℂ q q) :=
    (chartAt ℂ q).image_mem_nhds (mem_chart_source ℂ q) hN
  exact infinite_of_mem_nhds _ h1 (hfin.image _)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The inverse of the preferred chart at `q` tends to `q` at the chart image of `q`. -/
theorem combRS_surfMax_tendsto_chart_symm (q : S) :
    Tendsto (chartAt ℂ q).symm (𝓝 (chartAt ℂ q q)) (𝓝 q) := by
  have := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
  rwa [ContinuousAt, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at this

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- A property of `f ∘ (chartAt ℂ q).symm` holding near the chart image of `q` holds for `f`
near `q`. -/
theorem combRS_surfMax_eventually_of_chart {α : Type} {f : S → α} {P : α → Prop} {q : S}
    (h : ∀ᶠ w in 𝓝 (chartAt ℂ q q), P (f ((chartAt ℂ q).symm w))) :
    ∀ᶠ x in 𝓝 q, P (f x) := by
  have ht : Tendsto (chartAt ℂ q) (𝓝 q) (𝓝 (chartAt ℂ q q)) :=
    (chartAt ℂ q).continuousAt (mem_chart_source ℂ q)
  filter_upwards [ht.eventually h, (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)]
    with x hx hxs
  rwa [(chartAt ℂ q).left_inv hxs] at hx

omit [T2Space S] [ConnectedSpace S] in
/-- A holomorphic `f : S → ℂ` read in the preferred chart at `q` is analytic on the chart
target. -/
theorem combRS_surfMax_analyticAt_chart {f : S → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (q : S)
    {w : ℂ} (hw : w ∈ (chartAt ℂ q).target) : AnalyticAt ℂ (f ∘ (chartAt ℂ q).symm) w := by
  have hd : DifferentiableOn ℂ (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q).target := by
    intro w' hw'
    have := (hf ((chartAt ℂ q).symm w')).comp w'
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q) hw')
    exact (mdifferentiableAt_iff_differentiableAt.mp this).differentiableWithinAt
  exact hd.analyticAt ((chartAt ℂ q).open_target.mem_nhds hw)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- A function harmonic at `q` in the preferred chart is continuous at `q`. -/
theorem combRS_surfMax_continuousAt {u : S → ℝ} {q : S} (hu : combRS_MHarmonicAt u q) :
    ContinuousAt u q := by
  have h1 : ContinuousAt (u ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := hu.1.continuousAt
  have h2 : ContinuousAt ((u ∘ (chartAt ℂ q).symm) ∘ chartAt ℂ q) q :=
    h1.comp ((chartAt ℂ q).continuousAt (mem_chart_source ℂ q))
  refine h2.congr ?_
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with x hx
  simp [(chartAt ℂ q).left_inv hx]

/-- **Strong local maximum principle in `ℂ`.** A function harmonic near `z` with a local maximum
at `z` is constant near `z`: on a ball `u = Re F` with `F` analytic, and `‖exp F‖ = exp u` has a
local maximum, so it is locally constant (maximum modulus principle). -/
theorem combRS_surfMax_plane_eventually_eq_of_isLocalMax {u : ℂ → ℝ} {z : ℂ}
    (hu : InnerProductSpace.HarmonicAt u z) (hmax : IsLocalMax u z) :
    ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hu.eventually
  obtain ⟨F, hFan, hFre⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq fun y hy ↦ hball y hy
  have hnorm : ∀ w ∈ ball z r, ‖Complex.exp (F w)‖ = Real.exp (u w) := by
    intro w hw
    rw [Complex.norm_exp]
    congr 1
    exact hFre hw
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w ↦ Complex.exp (F w)) w := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact (hFan w hw).differentiableAt.cexp
  have hloc : IsLocalMax (norm ∘ fun w ↦ Complex.exp (F w)) z := by
    filter_upwards [hmax, ball_mem_nhds z hr] with w hw hwb
    simp only [Function.comp_apply]
    rw [hnorm w hwb, hnorm z (mem_ball_self hr)]
    exact Real.exp_le_exp.2 hw
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hd hloc, ball_mem_nhds z hr]
    with w hw hwb
  rw [hnorm w hwb, hnorm z (mem_ball_self hr)] at hw
  exact Real.exp_injective hw

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Strong local maximum principle on `S`.** A function harmonic at `q` with a local maximum at
`q` is constant near `q` (`combRS_surfMax_plane_eventually_eq_of_isLocalMax` in the chart). -/
theorem combRS_surfMax_eventually_eq_of_isLocalMax {u : S → ℝ} {q : S}
    (hu : combRS_MHarmonicAt u q) (hmax : IsLocalMax u q) : ∀ᶠ x in 𝓝 q, u x = u q := by
  have hq : (chartAt ℂ q).symm (chartAt ℂ q q) = q :=
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  have hmax' : IsLocalMax (u ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := by
    have : ∀ᶠ w in 𝓝 (chartAt ℂ q q), u ((chartAt ℂ q).symm w) ≤ u q :=
      (combRS_surfMax_tendsto_chart_symm q).eventually hmax
    filter_upwards [this] with w hw
    simpa [hq] using hw
  have h := combRS_surfMax_plane_eventually_eq_of_isLocalMax hu hmax'
  exact combRS_surfMax_eventually_of_chart (P := fun a ↦ a = u q) (by simpa [hq] using h)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- `π` is not constant near any point: its fibres are finite, neighbourhoods are infinite. -/
theorem combRS_surfMax_not_eventually_const (hπ : combRS_CoverData π p) (q : S) :
    ¬ ∀ᶠ x in 𝓝 q, π x = π q := by
  intro h
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hfin : (π ⁻¹' {π q}).Finite := Set.finite_of_encard_le_coe (hd (π q))
  exact (combRS_surfMax_infinite_of_mem_nhds h).mono (fun x hx ↦ hx) hfin

/-- For `f : ℂ → ℂ`, a vanishing manifold derivative is a vanishing derivative. -/
theorem combRS_surfMax_deriv_eq_zero {f : ℂ → ℂ} {w : ℂ} (h : mfderiv 𝓘(ℂ) 𝓘(ℂ) f w = 0) :
    deriv f w = 0 := by
  rw [mfderiv_eq_fderiv] at h
  have h2 := congrArg (fun L ↦ (NormedSpace.fromTangentSpace (𝕜 := ℂ) (f w)).toContinuousLinearMap
    ∘L L ∘L (NormedSpace.fromTangentSpace (𝕜 := ℂ) w).symm.toContinuousLinearMap) h
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h2
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc] at h2
  simp only [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.id_comp] at h2
  rw [ContinuousLinearMap.comp_assoc] at h2
  simp only [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.comp_id] at h2
  rw [← fderiv_apply_one_eq_deriv, h2]
  rfl

/-- For `f : ℂ → ℂ`, a vanishing derivative is a vanishing manifold derivative. -/
theorem combRS_surfMax_mfderiv_eq_zero {f : ℂ → ℂ} {w : ℂ} (h : deriv f w = 0) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f w = 0 := by
  rw [mfderiv_eq_fderiv]
  have : fderiv ℂ f w = 0 := by
    rw [← toSpanSingleton_deriv, h]
    simp
  rw [this, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

omit [T2Space S] [ConnectedSpace S] in
/-- **Critical points in a chart.** On the source of the preferred chart `e` at `q`, the
derivative of a holomorphic `f : S → ℂ` vanishes exactly where the derivative of `f ∘ e⁻¹`
vanishes. -/
theorem combRS_surfMax_mfderiv_eq_zero_iff {f : S → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (q x : S) (hx : x ∈ (chartAt ℂ q).source) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0 ↔ deriv (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q x) = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ q).symm (chartAt ℂ q x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q) ((chartAt ℂ q).map_source hx)
  have hsx : (chartAt ℂ q).symm (chartAt ℂ q x) = x := (chartAt ℂ q).left_inv hx
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ((chartAt ℂ q).symm (chartAt ℂ q x)) := hf _
  constructor
  · intro h0
    have h3 := mfderiv_comp (chartAt ℂ q x) h2 h1
    have h0' : mfderiv 𝓘(ℂ) 𝓘(ℂ) f ((chartAt ℂ q).symm (chartAt ℂ q x)) = 0 := by
      rw [hsx]; exact h0
    rw [h0', ContinuousLinearMap.zero_comp] at h3
    exact combRS_surfMax_deriv_eq_zero h3
  · intro h0
    have hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q x) :=
      h2.comp _ h1
    have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ q) x :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hx
    have heq : f =ᶠ[𝓝 x] (f ∘ (chartAt ℂ q).symm) ∘ (chartAt ℂ q) := by
      filter_upwards [(chartAt ℂ q).open_source.mem_nhds hx] with y hy
      simp [(chartAt ℂ q).left_inv hy]
    rw [heq.mfderiv_eq, mfderiv_comp x hf' he, combRS_surfMax_mfderiv_eq_zero h0,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

omit [T2Space S] [ConnectedSpace S] in
/-- **Local coordinate given by `π`** (inverse function theorem in the preferred chart). If
`dπ_{q₀} ≠ 0` there is a holomorphic local section `s` of `π` on `ball (π q₀) δ` with
`s (π q₀) = q₀`, and `s` is a left inverse of `π` near `q₀`. -/
theorem combRS_surfMax_local_coord {f : S → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (q₀ : S)
    (hq₀ : mfderiv 𝓘(ℂ) 𝓘(ℂ) f q₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℂ → S, s (f q₀) = q₀ ∧
      (∀ z ∈ ball (f q₀) δ, f (s z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z) ∧
      ∀ᶠ x in 𝓝 q₀, s (f x) = x := by
  have ha : chartAt ℂ q₀ q₀ ∈ (chartAt ℂ q₀).target := mem_chart_target ℂ q₀
  have hsa : (chartAt ℂ q₀).symm (chartAt ℂ q₀ q₀) = q₀ :=
    (chartAt ℂ q₀).left_inv (mem_chart_source ℂ q₀)
  have han : AnalyticAt ℂ (f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀) :=
    combRS_surfMax_analyticAt_chart hf q₀ ha
  have hd : deriv (f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀) ≠ 0 := fun h ↦
    hq₀ ((combRS_surfMax_mfderiv_eq_zero_iff hf q₀ q₀ (mem_chart_source ℂ q₀)).2 h)
  have hfa : (f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀) = f q₀ := by simp [hsa]
  set g := han.hasStrictDerivAt.localInverse _ _ _ hd with hg_def
  have hgan : AnalyticAt ℂ g ((f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀)) :=
    han.analyticAt_localInverse hd
  have hga : g ((f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀)) = chartAt ℂ q₀ q₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ z in 𝓝 ((f ∘ (chartAt ℂ q₀).symm) (chartAt ℂ q₀ q₀)),
      (f ∘ (chartAt ℂ q₀).symm) (g z) = z :=
    HasStrictDerivAt.eventually_right_inverse ..
  have hleft : ∀ᶠ w in 𝓝 (chartAt ℂ q₀ q₀), g ((f ∘ (chartAt ℂ q₀).symm) w) = w :=
    HasStrictDerivAt.eventually_left_inverse ..
  rw [hfa] at hgan hga hright
  have hgt : ∀ᶠ z in 𝓝 (f q₀), g z ∈ (chartAt ℂ q₀).target :=
    hgan.continuousAt.preimage_mem_nhds (hga ▸ (chartAt ℂ q₀).open_target.mem_nhds ha)
  have hP : ∀ᶠ z in 𝓝 (f q₀), f (((chartAt ℂ q₀).symm ∘ g) z) = z ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((chartAt ℂ q₀).symm ∘ g) z := by
    filter_upwards [hright, hgt, hgan.eventually_analyticAt] with z h1 h2 h3
    exact ⟨h1, (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) h2).comp z
      h3.differentiableAt.mdifferentiableAt⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  refine ⟨δ, hδ, (chartAt ℂ q₀).symm ∘ g, by simp [hga, hsa], hball, ?_⟩
  have hl : ∀ᶠ x in 𝓝 q₀, g (f x) = chartAt ℂ q₀ x :=
    combRS_surfMax_eventually_of_chart (f := fun x ↦ (g (f x), chartAt ℂ q₀ x))
      (P := fun a ↦ a.1 = a.2) (by
        filter_upwards [hleft, (chartAt ℂ q₀).open_target.mem_nhds ha] with w hw hwt
        simpa [(chartAt ℂ q₀).right_inv hwt] using hw)
  filter_upwards [hl, (chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀)] with x hx hxs
  simp [hx, (chartAt ℂ q₀).left_inv hxs]

omit [T2Space S] [ConnectedSpace S] in
/-- **Critical points of `π` are isolated**: `π` is not locally constant, so the derivative of
`π` read in a chart is an analytic function that is not locally zero. -/
theorem combRS_surfMax_eventually_mfderiv_ne (hπ : combRS_CoverData π p) (q : S) :
    ∀ᶠ x in 𝓝[≠] q, mfderiv 𝓘(ℂ) 𝓘(ℂ) π x ≠ 0 := by
  have hq : (chartAt ℂ q).symm (chartAt ℂ q q) = q :=
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  have han : AnalyticAt ℂ (π ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) :=
    combRS_surfMax_analyticAt_chart hπ.holo q (mem_chart_target ℂ q)
  rcases han.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and han.eventually_analyticAt)
    apply combRS_surfMax_not_eventually_const hπ q
    have hc : ∀ᶠ w in 𝓝 (chartAt ℂ q q), π ((chartAt ℂ q).symm w) = π q := by
      filter_upwards [ball_mem_nhds (chartAt ℂ q q) hr] with w hw
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (chartAt ℂ q q) r).isPreconnected
        (fun z hz ↦ (hball z hz).2.differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hball z hz).1) hw (mem_ball_self hr)
      simpa [hq] using this
    exact combRS_surfMax_eventually_of_chart (P := fun a ↦ a = π q) hc
  · have hne : ∀ᶠ x in 𝓝[≠] q, chartAt ℂ q x ≠ chartAt ℂ q q := by
      filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds
        (mem_chart_source ℂ q)), self_mem_nhdsWithin] with x hxs hxq
      exact fun h' ↦ hxq ((chartAt ℂ q).injOn hxs (mem_chart_source ℂ q) h')
    have ht : Tendsto (chartAt ℂ q) (𝓝[≠] q) (𝓝[≠] (chartAt ℂ q q)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).mono_left nhdsWithin_le_nhds) hne
    filter_upwards [ht.eventually h, nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds
      (mem_chart_source ℂ q))] with x hx hxs
    exact fun h0 ↦ hx ((combRS_surfMax_mfderiv_eq_zero_iff hπ.holo q x hxs).1 h0)

/-- A punctured disc in `ℂ` is preconnected (image of `(0, r) × ℝ` in polar coordinates). -/
theorem combRS_surfMax_isPreconnected_ball_diff (c : ℂ) (r : ℝ) :
    IsPreconnected (ball c r \ {c}) := by
  have hcont : Continuous fun x : ℝ × ℝ ↦ c + (x.1 : ℂ) * Complex.exp (x.2 * Complex.I) := by
    fun_prop
  have himg : (fun x : ℝ × ℝ ↦ c + (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) ''
      (Set.Ioo 0 r ×ˢ Set.univ) = ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, -⟩, rfl⟩
      have hn : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        exact hρr
      · intro h
        rw [Set.mem_singleton_iff, add_eq_left] at h
        rw [h, norm_zero] at hn
        exact hρ0.ne hn
    · rintro ⟨hz, hzc⟩
      rw [Set.mem_singleton_iff] at hzc
      refine ⟨⟨‖z - c‖, Complex.arg (z - c)⟩, ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hzc), ?_⟩,
        Set.mem_univ _⟩, ?_⟩
      · rwa [mem_ball, dist_eq_norm] at hz
      · simp only [Complex.norm_mul_exp_arg_mul_I]
        ring
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ hcont.continuousOn

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Removing a point from a preconnected open subset `U` of `S` leaves it preconnected: the
punctured chart disc about the point lies in one component of `U \ {p₀}`, and that component
together with the disc is open and closed in `U`. -/
theorem combRS_surfMax_isPreconnected_diff_singleton {U : Set S} (hU : IsOpen U)
    (hUc : IsPreconnected U) {p₀ : S} (hp₀ : p₀ ∈ U) : IsPreconnected (U \ {p₀}) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hp₀s : p₀ ∈ (chartAt ℂ p₀).source := mem_chart_source ℂ p₀
  have hO : IsOpen ((chartAt ℂ p₀).target ∩ (chartAt ℂ p₀).symm ⁻¹' U) :=
    (chartAt ℂ p₀).isOpen_inter_preimage_symm hU
  have hpO : chartAt ℂ p₀ p₀ ∈ (chartAt ℂ p₀).target ∩ (chartAt ℂ p₀).symm ⁻¹' U :=
    ⟨mem_chart_target ℂ p₀, by simp [(chartAt ℂ p₀).left_inv hp₀s, hp₀]⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hpO
  set V := (chartAt ℂ p₀).symm '' ball (chartAt ℂ p₀ p₀) r with hV_def
  have hVopen : IsOpen V :=
    (chartAt ℂ p₀).symm.isOpen_image_of_subset_source isOpen_ball fun w hw ↦ (hrO hw).1
  have hpV : p₀ ∈ V := ⟨chartAt ℂ p₀ p₀, mem_ball_self hr, (chartAt ℂ p₀).left_inv hp₀s⟩
  set P := (chartAt ℂ p₀).symm '' (ball (chartAt ℂ p₀ p₀) r \ {chartAt ℂ p₀ p₀}) with hP_def
  have hPc : IsPreconnected P :=
    (combRS_surfMax_isPreconnected_ball_diff _ _).image _
      ((chartAt ℂ p₀).continuousOn_symm.mono fun w hw ↦ (hrO hw.1).1)
  have hVP : V \ {p₀} ⊆ P := by
    rintro x ⟨⟨w, hw, rfl⟩, hx⟩
    refine ⟨w, ⟨hw, fun hw' ↦ hx ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hw' ⊢
    rw [hw', (chartAt ℂ p₀).left_inv hp₀s]
  have hPU : P ⊆ U \ {p₀} := by
    rintro x ⟨w, ⟨hw, hwp⟩, rfl⟩
    refine ⟨(hrO hw).2, fun h ↦ hwp ?_⟩
    rw [Set.mem_singleton_iff] at h ⊢
    rw [← (chartAt ℂ p₀).right_inv (hrO hw).1, h]
  have hv : chartAt ℂ p₀ p₀ + ((r / 2 : ℝ) : ℂ) ∈
      ball (chartAt ℂ p₀ p₀) r \ {chartAt ℂ p₀ p₀} := by
    have hn : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      linarith
    · intro h
      rw [Set.mem_singleton_iff, add_eq_left] at h
      rw [h, norm_zero] at hn
      linarith
  set v₀ := (chartAt ℂ p₀).symm (chartAt ℂ p₀ p₀ + ((r / 2 : ℝ) : ℂ))
  have hv₀ : v₀ ∈ P := ⟨_, hv, rfl⟩
  set C := connectedComponentIn (U \ {p₀}) v₀ with hC_def
  have hPC : P ⊆ C := hPc.subset_connectedComponentIn hv₀ hPU
  have hWo : IsOpen (U \ {p₀}) := hU.sdiff isClosed_singleton
  have hCopen : IsOpen C := hWo.connectedComponentIn
  have hDopen : IsOpen ((U \ {p₀}) \ C) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset (hWo.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hx.1)) ?_
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy, fun hyC ↦ hx.2 ?_⟩
    rw [hC_def, connectedComponentIn_eq hyC, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx.1
  have hsub : U ⊆ C ∪ V := by
    refine hUc.subset_left_of_subset_union (hCopen.union hVopen) hDopen ?_ ?_
      ⟨p₀, hp₀, Or.inr hpV⟩
    · rw [Set.disjoint_left]
      rintro x (hxC | hxV) ⟨⟨-, hxp⟩, hxC'⟩
      · exact hxC' hxC
      · exact hxC' (hPC (hVP ⟨hxV, hxp⟩))
    · intro x hx
      by_cases hxp : x = p₀
      · exact Or.inl (Or.inr (hxp ▸ hpV))
      · by_cases hxC : x ∈ C
        · exact Or.inl (Or.inl hxC)
        · exact Or.inr ⟨⟨hx, hxp⟩, hxC⟩
  have hEq : U \ {p₀} = C := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (connectedComponentIn_subset _ _)
    rcases hsub hx.1 with h | h
    · exact h
    · exact hPC (hVP ⟨h, hx.2⟩)
  rw [hEq]
  exact isPreconnected_connectedComponentIn

/-! ## The locked statements -/

omit [T2Space S] in
/-- **`S` is not compact** (`π` is a nonconstant holomorphic map of finite degree). -/
theorem combRS_noncompactSpace (hπ : combRS_CoverData π p) : NoncompactSpace S := by
  by_contra h
  have hc : CompactSpace S := by
    by_contra h'
    exact h (not_compactSpace_iff.1 h')
  obtain ⟨v, hv⟩ := hπ.holo.exists_eq_const_of_compactSpace
  apply combRS_surfMax_not_eventually_const hπ p
  exact Eventually.of_forall fun x ↦ by simp [hv]

omit [T2Space S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Maximum principle for harmonic functions on `S`.** Let `W` be open with compact closure,
`u` harmonic on `W` with `limsup u ≤ M` at every frontier point of `W` (approach from `W`). Then
`u ≤ M` on `W`. (l.2454, "`B_R` harmonic on `S_R`, `B_R = 0` on `∂S_R` ⟹ `B_R ≡ 0`".) -/
theorem combRS_mharmonic_le_of_tendsto [NoncompactSpace S] {W : Set S} (hW : IsOpen W)
    (hWc : IsCompact (closure W)) {u : S → ℝ} (hu : ∀ q ∈ W, combRS_MHarmonicAt u q) {M : ℝ}
    (hb : ∀ q₀ ∈ frontier W, ∀ ε > 0, ∀ᶠ q in 𝓝[W] q₀, u q < M + ε) :
    ∀ q ∈ W, u q ≤ M := by
  have hcont : ∀ q ∈ W, ContinuousAt u q := fun q hq ↦ combRS_surfMax_continuousAt (hu q hq)
  -- superlevel sets of `u` in `W` above `M` are closed in `S`
  have hclosed : ∀ c, M < c → IsClosed {q | q ∈ W ∧ c ≤ u q} := by
    intro c hc
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    have hxW : x ∈ W := by
      by_contra hxW
      have hfr : x ∈ frontier W := by
        rw [frontier, hW.interior_eq]
        exact ⟨closure_mono (fun y (hy : y ∈ {q | q ∈ W ∧ c ≤ u q}) ↦ hy.1) hx, hxW⟩
      obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.1 (hb x hfr (c - M) (by linarith))
      obtain ⟨y, hyO, hyW, hyc⟩ := _root_.mem_closure_iff.1 hx O hO hxO
      have := hOW ⟨hyO, hyW⟩
      simp only [Set.mem_ofPred_eq] at this
      linarith
    refine ⟨hxW, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, hy, hyW, hyc⟩ :=
      mem_closure_iff_nhds.1 hx _ ((hcont x hxW).eventually (gt_mem_nhds hlt))
    exact absurd hyc (not_le.2 hy)
  by_contra hcon
  push Not at hcon
  obtain ⟨q₁, hq₁W, hq₁⟩ := hcon
  have hc : M < (M + u q₁) / 2 := by linarith
  have hK : IsCompact {q | q ∈ W ∧ (M + u q₁) / 2 ≤ u q} :=
    hWc.of_isClosed_subset (hclosed _ hc)
      fun y (hy : y ∈ {q | q ∈ W ∧ (M + u q₁) / 2 ≤ u q}) ↦ subset_closure hy.1
  obtain ⟨qm, hqm, hmax⟩ := hK.exists_isMaxOn ⟨q₁, hq₁W, by linarith⟩
    fun y hy ↦ (hcont y hy.1).continuousWithinAt
  have hmaxW : ∀ y ∈ W, u y ≤ u qm := by
    intro y hy
    by_cases hyc : (M + u q₁) / 2 ≤ u y
    · exact hmax ⟨hy, hyc⟩
    · linarith [hqm.2]
  have hA : IsClopen {q | q ∈ W ∧ u qm ≤ u q} := by
    refine ⟨hclosed _ (by linarith [hqm.2]), ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyeq : u y = u qm := le_antisymm (hmaxW y hy.1) hy.2
    have hloc : IsLocalMax u y := by
      filter_upwards [hW.mem_nhds hy.1] with z hz
      rw [hyeq]
      exact hmaxW z hz
    filter_upwards [combRS_surfMax_eventually_eq_of_isLocalMax (hu y hy.1) hloc,
      hW.mem_nhds hy.1] with z hz hzW
    exact ⟨hzW, by rw [hz, hyeq]⟩
  have huniv := hA.eq_univ ⟨qm, hqm.1, le_rfl⟩
  have hWuniv : W = Set.univ := by
    refine Set.eq_univ_of_univ_subset fun y _ ↦ ?_
    have hy : y ∈ {q | q ∈ W ∧ u qm ≤ u q} := by
      rw [huniv]
      exact Set.mem_univ y
    exact hy.1
  rw [hWuniv, closure_univ] at hWc
  exact noncompact_univ S hWc

omit [T2Space S] [ConnectedSpace S] in
/-- **Open mapping**: `π` is an open map (l.2445, "maps properly and openly"). -/
theorem combRS_isOpenMap_proj (hπ : combRS_CoverData π p) : IsOpenMap π := by
  rw [isOpenMap_iff_nhds_le]
  intro q
  have hq : (chartAt ℂ q).symm (chartAt ℂ q q) = q :=
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  have han := combRS_surfMax_analyticAt_chart hπ.holo q (mem_chart_target ℂ q)
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    apply combRS_surfMax_not_eventually_const hπ q
    exact combRS_surfMax_eventually_of_chart (P := fun a ↦ a = π q) (by simpa [hq] using h)
  · calc 𝓝 (π q) = 𝓝 ((π ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)) := by simp [hq]
      _ ≤ map (π ∘ (chartAt ℂ q).symm) (𝓝 (chartAt ℂ q q)) := h
      _ = map π (map (chartAt ℂ q).symm (𝓝 (chartAt ℂ q q))) := (map_map).symm
      _ ≤ map π (𝓝 q) := map_mono (combRS_surfMax_tendsto_chart_symm q)

omit [T2Space S] [ConnectedSpace S] in
/-- The closure of `S_R` is `π⁻¹(|z| ≤ R)` for `R > 0`. -/
theorem combRS_closure_sublevel (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    closure (combRS_sublevel π R) = π ⁻¹' closedBall (0 : ℂ) R := by
  rw [combRS_sublevel, ← (combRS_isOpenMap_proj hπ).preimage_closure_eq_closure_preimage
    hπ.holo.continuous, closure_ball (0 : ℂ) hR.ne']

omit [T2Space S] [ConnectedSpace S] in
/-- The frontier of `S_R` is `π⁻¹(|z| = R)` for `R > 0`. -/
theorem combRS_frontier_sublevel (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    frontier (combRS_sublevel π R) = π ⁻¹' sphere (0 : ℂ) R := by
  rw [combRS_sublevel, ← (combRS_isOpenMap_proj hπ).preimage_frontier_eq_frontier_preimage
    hπ.holo.continuous, frontier_ball (0 : ℂ) hR.ne']

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- `S_R` is relatively compact (`π` is proper). -/
theorem combRS_isCompact_closure_sublevel (hπ : combRS_CoverData π p) (R : ℝ) :
    IsCompact (closure (combRS_sublevel π R)) :=
  (hπ.proper.isCompact_preimage (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
    isClosed_closure (closure_minimal (Set.preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage hπ.holo.continuous))

omit [T2Space S] [ConnectedSpace S] in
/-- Every connected component of `S_R` meets the fibre `π⁻¹(0)`: its image under `π` is open
(open mapping) and closed (properness) in the disc `|z| < R`. -/
theorem combRS_surfMax_exists_zero_mem_component (hπ : combRS_CoverData π p) {R : ℝ} {x : S}
    (hx : x ∈ combRS_sublevel π R) :
    ∃ q ∈ connectedComponentIn (combRS_sublevel π R) x, π q = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have hCo : IsOpen (connectedComponentIn (combRS_sublevel π R) x) := hUo.connectedComponentIn
  have hCcl : closure (connectedComponentIn (combRS_sublevel π R) x) ∩ combRS_sublevel π R ⊆
      connectedComponentIn (combRS_sublevel π R) x := by
    rintro y ⟨hyc, hyU⟩
    have hpre : IsPreconnected (insert y (connectedComponentIn (combRS_sublevel π R) x)) :=
      isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hyc subset_closure)
    exact hpre.subset_connectedComponentIn (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (Set.insert_subset hyU (connectedComponentIn_subset _ _)) (Set.mem_insert _ _)
  have hR : 0 < R :=
    lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 (show π x ∈ ball (0 : ℂ) R from hx))
  have hball : ball (0 : ℂ) R ⊆ π '' connectedComponentIn (combRS_sublevel π R) x := by
    refine (convex_ball (0 : ℂ) R).isPreconnected.subset_left_of_subset_union
      (combRS_isOpenMap_proj hπ _ hCo)
      (hπ.proper.isClosedMap _
        (isClosed_closure (s := connectedComponentIn (combRS_sublevel π R) x))).isOpen_compl ?_ ?_
      ⟨π x, hx, x, mem_connectedComponentIn hx, rfl⟩
    · rw [Set.disjoint_left]
      rintro z ⟨y, hy, rfl⟩ hz
      exact hz ⟨y, subset_closure hy, rfl⟩
    · intro z hz
      by_cases hz' : z ∈ π '' closure (connectedComponentIn (combRS_sublevel π R) x)
      · obtain ⟨y, hy, rfl⟩ := hz'
        exact Or.inl ⟨y, hCcl ⟨hy, hz⟩, rfl⟩
      · exact Or.inr hz'
  obtain ⟨q, hq, hq0⟩ := hball (mem_ball_self hR)
  exact ⟨q, hq, hq0⟩

omit [T2Space S] in
/-- For `R` large, `S_R` is preconnected and contains `p`: paths from `p` to the finitely many
points of `π⁻¹(0)` stay in `S_R`, and every component of `S_R` meets `π⁻¹(0)`. -/
theorem combRS_surfMax_sublevel_preconnected (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      IsPreconnected (combRS_sublevel π R) ∧ p ∈ combRS_sublevel π R := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hF : (π ⁻¹' {0}).Finite := Set.finite_of_encard_le_coe (hd 0)
  set K := ⋃ q ∈ π ⁻¹' {0}, Set.range (PathConnectedSpace.somePath p q) with hK_def
  have hK : IsCompact K := hF.isCompact_biUnion fun q _ ↦ isCompact_range (Path.continuous _)
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : ℂ)).1 (hK.image hπ.holo.continuous).isBounded
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hKU : K ⊆ combRS_sublevel π R := fun y hy ↦ ball_subset_ball hR (hR₀ ⟨y, hy, rfl⟩)
  have hpK : p ∈ K := Set.mem_biUnion (hπ.over0 : π p ∈ ({0} : Set ℂ)) ⟨0, Path.source _⟩
  refine ⟨?_, hKU hpK⟩
  have hsub : combRS_sublevel π R ⊆ connectedComponentIn (combRS_sublevel π R) p := by
    intro x hx
    obtain ⟨q, hqC, hq0⟩ := combRS_surfMax_exists_zero_mem_component hπ hx
    have hγ : Set.range (PathConnectedSpace.somePath p q) ⊆
        connectedComponentIn (combRS_sublevel π R) p :=
      (isPreconnected_range (Path.continuous _)).subset_connectedComponentIn ⟨0, Path.source _⟩
        fun y hy ↦ hKU (Set.mem_biUnion (hq0 : π q ∈ ({0} : Set ℂ)) hy)
    have hqp : q ∈ connectedComponentIn (combRS_sublevel π R) p := hγ ⟨1, Path.target _⟩
    rw [connectedComponentIn_eq hqp, ← connectedComponentIn_eq hqC]
    exact mem_connectedComponentIn hx
  rw [Set.Subset.antisymm hsub (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- **`S_R \ {p}` is connected for large `R`** (l.2441-2445). -/
theorem combRS_sublevel_diff_connected (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → IsConnected (combRS_sublevel π R \ {p}) := by
  obtain ⟨R₀, hR₀⟩ := combRS_surfMax_sublevel_preconnected hπ
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨hpre, hpU⟩ := hR₀ R hR
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  refine ⟨?_, combRS_surfMax_isPreconnected_diff_singleton hUo hpre hpU⟩
  exact ((combRS_surfMax_infinite_of_mem_nhds (hUo.mem_nhds hpU)).sdiff
    (Set.finite_singleton p)).nonempty

omit [T2Space S] [ConnectedSpace S] in
/-- **Critical values are locally finite**: only finitely many non-regular values of `π` lie in
any closed disc (l.2445, "the moduli of the critical values"). -/
theorem combRS_nonRegular_finite (hπ : combRS_CoverData π p) (R : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) R ∧ ¬ combRS_RegularValue π z}.Finite := by
  have hK : IsCompact (π ⁻¹' closedBall (0 : ℂ) R) :=
    hπ.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hfin : {q | q ∈ π ⁻¹' closedBall (0 : ℂ) R ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) π q = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun q hq ↦ hq.1
    rw [accPt_iff_frequently] at hx
    have h := combRS_surfMax_eventually_mfderiv_ne hπ x
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨y, hyx, hy⟩ := (hx.and_eventually h).exists
    exact hy hyx.1 hyx.2.2
  refine (hfin.image π).subset ?_
  rintro z ⟨hz, hreg⟩
  simp only [combRS_RegularValue, not_forall, not_not] at hreg
  obtain ⟨q, hqz, hq⟩ := hreg
  exact ⟨q, ⟨by rw [Set.mem_preimage, hqz]; exact hz, hq⟩, hqz⟩

omit [ConnectedSpace S] in
/-- **Local sections over a regular value.** Near a regular value `z₀`, the fibres of `π` are the
values of finitely many holomorphic sections `s j` of `π`, pairwise distinct. -/
theorem combRS_local_sections (hπ : combRS_CoverData π p) {z₀ : ℂ}
    (hreg : combRS_RegularValue π z₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (k : ℕ) (s : Fin k → ℂ → S),
      (∀ j, ∀ z ∈ ball z₀ δ, π (s j z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j) z) ∧
      ∀ z ∈ ball z₀ δ, Function.Injective (fun j ↦ s j z) ∧
        π ⁻¹' {z} = Set.range (fun j ↦ s j z) := by
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hF : (π ⁻¹' {z₀}).Finite := Set.finite_of_encard_le_coe (hd z₀)
  obtain ⟨k, q, hq⟩ := hF.fin_embedding
  have hqz : ∀ j, π (q j) = z₀ := fun j ↦ by
    have : q j ∈ π ⁻¹' {z₀} := hq ▸ Set.mem_range_self j
    exact this
  have hloc := fun j ↦ combRS_surfMax_local_coord hπ.holo (q j) (hreg (q j) (hqz j))
  choose δ hδ s hs0 hs hleft using hloc
  have hs0' : ∀ j, s j z₀ = q j := fun j ↦ hqz j ▸ hs0 j
  have hs' : ∀ j, ∀ᶠ z in 𝓝 z₀, π (s j z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j) z := by
    intro j
    have hb := ball_mem_nhds (π (q j)) (hδ j)
    rw [hqz j] at hb
    filter_upwards [hb] with z hz
    exact hs j z (by rwa [hqz j])
  have hNo : IsOpen (⋃ j, interior {x | s j (π x) = x}) := isOpen_iUnion fun j ↦ isOpen_interior
  have hz₀ : z₀ ∉ π '' (⋃ j, interior {x | s j (π x) = x})ᶜ := by
    rintro ⟨x, hxN, hx⟩
    have : x ∈ Set.range q := hq ▸ hx
    obtain ⟨j, rfl⟩ := this
    exact hxN (Set.mem_iUnion.2 ⟨j, mem_interior_iff_mem_nhds.2 (hleft j)⟩)
  have hfib : ∀ᶠ z in 𝓝 z₀, z ∉ π '' (⋃ j, interior {x | s j (π x) = x})ᶜ :=
    (hπ.proper.isClosedMap _ hNo.isClosed_compl).isOpen_compl.mem_nhds hz₀
  have hcont : ∀ j, ContinuousAt (s j) z₀ := fun j ↦ (hs' j).self_of_nhds.2.continuousAt
  have hinj : ∀ᶠ z in 𝓝 z₀, ∀ i j, s i z = s j z → i = j := by
    refine Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ ↦ hij
    · have hne : s i z₀ ≠ s j z₀ := by
        rw [hs0' i, hs0' j]
        exact fun h ↦ hij (q.injective h)
      have hev : ∀ᶠ z in 𝓝 z₀, (s i z, s j z) ∈ (Set.diagonal S)ᶜ :=
        ((hcont i).prodMk (hcont j)).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      filter_upwards [hev] with z hz h
      exact absurd h hz
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((Filter.eventually_all.2 hs').and (hfib.and hinj))
  refine ⟨ε, hε, k, s, fun j z hz ↦ (hball z hz).1 j, fun z hz ↦
    ⟨fun i j h ↦ (hball z hz).2.2 i j h, ?_⟩⟩
  ext x
  constructor
  · intro hx
    have hxN : x ∈ ⋃ j, interior {x | s j (π x) = x} := by
      by_contra hxN
      exact (hball z hz).2.1 ⟨x, hxN, hx⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxN
    refine ⟨j, ?_⟩
    have hsj : s j (π x) = x := interior_subset hj
    have hxz : π x = z := hx
    simp only
    rw [← hxz, hsj]
  · rintro ⟨j, rfl⟩
    exact ((hball z hz).1 j).1

end

end Ising3D
