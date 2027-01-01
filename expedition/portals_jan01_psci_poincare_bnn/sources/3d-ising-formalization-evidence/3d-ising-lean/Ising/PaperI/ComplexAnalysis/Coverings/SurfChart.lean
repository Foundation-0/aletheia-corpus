import Ising.PaperI.ComplexAnalysis.GreenFunctions.Tools

/-!
# Stage G0a: harmonic functions and local coordinates on a Riemann surface (locked statements)

Chart calculus for Lemma `lem:green` (`manuscript/ising_obstructions_combined.tex` l.2432-2487)
on an abstract complex curve `S` (`ChartedSpace ℂ S`, `IsManifold 𝓘(ℂ) ω S`). Harmonicity is
read in the preferred chart (`combRS_MHarmonicAt`); the two composition lemmas below are the
chart-independence statements every later stage uses.

Routes.
* `combRS_mharmonicAt_comp`, `combRS_harmonicAt_comp_mharmonic`: a harmonic function is locally
  the real part of a holomorphic one
  (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`,
  `Mathlib/Analysis/Complex/Harmonic/Analytic.lean`); `Re (F ∘ φ)` with `φ` holomorphic is harmonic
  (`AnalyticAt.harmonicAt_re`, `Mathlib/Analysis/InnerProductSpace/Harmonic/Constructions.lean`).
  The maps between charts are holomorphic because the atlas is analytic (`IsManifold`); an
  `MDifferentiableAt` map is complex differentiable in any pair of charts
  (`mdifferentiableAt_iff_of_mem_source`).
* Algebra (`add`, `sub`, `const_mul`, `const`) unfolds to `HarmonicAt.add` etc.; proved below.
* `combRS_mharmonicAt_log_norm`: `AnalyticAt.harmonicAt_log_norm` and `combRS_mharmonicAt_comp`;
  proved below.
* `combRS_local_coord`: inverse function theorem in the charts at `q₀` and `π q₀`
  (`HasStrictDerivAt.to_localInverse`; `mfderiv ≠ 0` means the chart derivative is nonzero).

Size: 400-650 lines. Risk: medium (manifold API; `chartAt` versus arbitrary atlas charts).
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- A function harmonic at `g z` composed with a map `g : ℂ → ℂ` complex analytic at `z` is
harmonic at `z`: locally the harmonic function is the real part of a holomorphic `F`, and
`Re (F ∘ g)` is harmonic. -/
theorem combRS_surfChart_harmonicAt_comp_analyticAt {h : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hh : InnerProductSpace.HarmonicAt h (g z)) (hg : AnalyticAt ℂ g z) :
    InnerProductSpace.HarmonicAt (h ∘ g) z := by
  obtain ⟨R, hR, hball⟩ :=
    Metric.isOpen_iff.1 (InnerProductSpace.isOpen_setOfPred_harmonicAt h) (g z) hh
  obtain ⟨F, hF, hFh⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := h) (z := g z)
      (R := R) (fun w hw ↦ hball hw)
  have hev : ∀ᶠ w in 𝓝 z, g w ∈ ball (g z) R :=
    hg.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
  have hFg : AnalyticAt ℂ (F ∘ g) z := (hF (g z) (mem_ball_self hR)).comp hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hFg.harmonicAt_re
  filter_upwards [hev] with w hw
  exact hFh hw

/-- A map `ℂ → ℂ` that is holomorphic (in the manifold sense) near `z` is complex analytic
at `z`. -/
theorem combRS_surfChart_analyticAt_of_mdiff {g : ℂ → ℂ} {z : ℂ}
    (hg : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w) : AnalyticAt ℂ g z :=
  Complex.analyticAt_iff_eventually_differentiableAt.2
    (hg.mono fun _ hw ↦ hw.differentiableAt)

/-- **Harmonic after holomorphic is harmonic** (`S → ℂ → ℝ`). If `f : S → ℂ` is holomorphic near
`q` and `h` is harmonic at `f q`, then `h ∘ f` is harmonic at `q`. -/
theorem combRS_mharmonicAt_comp (h : ℂ → ℝ) (f : S → ℂ) (q : S)
    (hf : ∀ᶠ q' in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f q')
    (hh : InnerProductSpace.HarmonicAt h (f q)) : combRS_MHarmonicAt (h ∘ f) q := by
  have hq := mem_chart_source ℂ q
  refine combRS_surfChart_harmonicAt_comp_analyticAt (g := f ∘ (chartAt ℂ q).symm) ?_ ?_
  · simpa [Function.comp, (chartAt ℂ q).left_inv hq] using hh
  · apply combRS_surfChart_analyticAt_of_mdiff
    filter_upwards [((chartAt ℂ q).tendsto_symm hq).eventually hf,
      (chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with w hw hwt
    exact hw.comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q) hwt)

/-- **Harmonic after holomorphic is harmonic** (`ℂ → S → ℝ`). If `s : ℂ → S` is holomorphic near
`z₀` and `u` is harmonic at `s z₀`, then `u ∘ s` is harmonic at `z₀`. -/
theorem combRS_harmonicAt_comp_mharmonic (u : S → ℝ) (s : ℂ → S) (z₀ : ℂ)
    (hs : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z)
    (hu : combRS_MHarmonicAt u (s z₀)) : InnerProductSpace.HarmonicAt (u ∘ s) z₀ := by
  set e := chartAt ℂ (s z₀)
  have hz := mem_chart_source ℂ (s z₀)
  have hsrc : ∀ᶠ z in 𝓝 z₀, s z ∈ e.source :=
    hs.self_of_nhds.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)
  have heq : u ∘ s =ᶠ[𝓝 z₀] (u ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [hsrc] with z hz'
    simp [Function.comp, e.left_inv hz']
  refine (InnerProductSpace.harmonicAt_congr_nhds heq).2
    (combRS_surfChart_harmonicAt_comp_analyticAt hu ?_)
  apply combRS_surfChart_analyticAt_of_mdiff
  filter_upwards [hs, hsrc] with z hz1 hz2
  exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ (s z₀)) hz2).comp z hz1

omit [IsManifold 𝓘(ℂ) ω S] in
/-- Harmonicity is local: functions that agree near `q` are harmonic at `q` together. -/
theorem combRS_mharmonicAt_congr {u v : S → ℝ} {q : S} (h : u =ᶠ[𝓝 q] v) :
    combRS_MHarmonicAt u q ↔ combRS_MHarmonicAt v q :=
  InnerProductSpace.harmonicAt_congr_nhds
    (h.comp_tendsto ((chartAt ℂ q).tendsto_symm (mem_chart_source ℂ q)))

/-- A function harmonic at `q` is harmonic at all points near `q`. -/
theorem combRS_mharmonicAt_eventually {u : S → ℝ} {q : S} (hu : combRS_MHarmonicAt u q) :
    ∀ᶠ q' in 𝓝 q, combRS_MHarmonicAt u q' := by
  set e := chartAt ℂ q
  have hq := mem_chart_source ℂ q
  have h1 : ∀ᶠ q' in 𝓝 q, InnerProductSpace.HarmonicAt (u ∘ e.symm) (e q') :=
    Filter.Tendsto.eventually (e.continuousAt hq) (InnerProductSpace.HarmonicAt.eventually hu)
  filter_upwards [h1, e.open_source.mem_nhds hq] with q' hq1 hq2
  have hmd : ∀ᶠ x in 𝓝 q', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x := by
    filter_upwards [e.open_source.mem_nhds hq2] with x hx
    exact mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hx
  refine (combRS_mharmonicAt_congr ?_).1
    (combRS_mharmonicAt_comp (u ∘ e.symm) e q' hmd hq1)
  filter_upwards [e.open_source.mem_nhds hq2] with x hx
  simp [e.left_inv hx]

omit [IsManifold 𝓘(ℂ) ω S] in
/-- A function harmonic at `q` is continuous at `q`. -/
theorem combRS_continuousAt_of_mharmonicAt {u : S → ℝ} {q : S}
    (hu : combRS_MHarmonicAt u q) : ContinuousAt u q := by
  set e := chartAt ℂ q
  have hq := mem_chart_source ℂ q
  have huc : InnerProductSpace.HarmonicAt (u ∘ e.symm) (e q) := hu
  have h1 : ContinuousAt ((u ∘ e.symm) ∘ e) q :=
    ContinuousAt.comp (f := e) huc.1.continuousAt (e.continuousAt hq)
  refine h1.congr ?_
  filter_upwards [e.open_source.mem_nhds hq] with x hx
  simp [e.left_inv hx]

omit [IsManifold 𝓘(ℂ) ω S] in
/-- Sums of harmonic functions are harmonic. -/
theorem combRS_mharmonicAt_add {u v : S → ℝ} {q : S} (hu : combRS_MHarmonicAt u q)
    (hv : combRS_MHarmonicAt v q) : combRS_MHarmonicAt (fun x ↦ u x + v x) q :=
  InnerProductSpace.HarmonicAt.add hu hv

omit [IsManifold 𝓘(ℂ) ω S] in
/-- Differences of harmonic functions are harmonic. -/
theorem combRS_mharmonicAt_sub {u v : S → ℝ} {q : S} (hu : combRS_MHarmonicAt u q)
    (hv : combRS_MHarmonicAt v q) : combRS_MHarmonicAt (fun x ↦ u x - v x) q :=
  InnerProductSpace.HarmonicAt.sub hu hv

omit [IsManifold 𝓘(ℂ) ω S] in
/-- Constant multiples of harmonic functions are harmonic. -/
theorem combRS_mharmonicAt_const_mul {u : S → ℝ} {q : S} (c : ℝ)
    (hu : combRS_MHarmonicAt u q) : combRS_MHarmonicAt (fun x ↦ c * u x) q :=
  InnerProductSpace.HarmonicAt.const_smul hu

omit [IsManifold 𝓘(ℂ) ω S] in
/-- Constants are harmonic. -/
theorem combRS_mharmonicAt_const (c : ℝ) (q : S) : combRS_MHarmonicAt (fun _ ↦ c) q :=
  InnerProductSpace.harmonicAt_const c

/-- `log |f|` is harmonic where the holomorphic `f : S → ℂ` does not vanish (l.2448-2451,
`log (R/|π|)`). -/
theorem combRS_mharmonicAt_log_norm (f : S → ℂ) (q : S)
    (hf : ∀ᶠ q' in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f q') (hq : f q ≠ 0) :
    combRS_MHarmonicAt (fun x ↦ Real.log ‖f x‖) q :=
  combRS_mharmonicAt_comp (fun z ↦ Real.log ‖z‖) f q hf
    (analyticAt_id.harmonicAt_log_norm hq)

/-- **Local coordinate** (l.2433, "in the coordinate `z = π`"). If `π` is holomorphic near `q₀`
with `dπ_{q₀} ≠ 0`, there are `δ > 0` and a holomorphic local inverse `s` of `π` on
`ball (π q₀) δ` with `s (π q₀) = q₀` whose image is an open neighbourhood of `q₀`. -/
theorem combRS_local_coord (π : S → ℂ) (q₀ : S)
    (hd : ∀ᶠ q in 𝓝 q₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π q)
    (hq₀ : mfderiv 𝓘(ℂ) 𝓘(ℂ) π q₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℂ → S, s (π q₀) = q₀ ∧
      (∀ z ∈ ball (π q₀) δ, π (s z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z) ∧
      IsOpen (s '' ball (π q₀) δ) := by
  set e := chartAt ℂ q₀
  have hq := mem_chart_source ℂ q₀
  set a := e q₀
  set g : ℂ → ℂ := π ∘ e.symm
  have hgm : ∀ᶠ w in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w := by
    filter_upwards [(e.tendsto_symm hq).eventually hd,
      e.open_target.mem_nhds (mem_chart_target ℂ q₀)] with w hw hwt
    exact hw.comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) hwt)
  have hga : AnalyticAt ℂ g a := combRS_surfChart_analyticAt_of_mdiff hgm
  have hder : deriv g a ≠ 0 := by
    intro h0
    apply hq₀
    have hfd : fderiv ℂ g a = 0 := by
      rw [← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
    have heq : π =ᶠ[𝓝 q₀] g ∘ e := by
      filter_upwards [e.open_source.mem_nhds hq] with x hx
      simp [g, e.left_inv hx]
    have hc : mfderiv 𝓘(ℂ) 𝓘(ℂ) (g ∘ e) q₀ = 0 := by
      refine (mfderiv_comp q₀ hgm.self_of_nhds
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ q₀) hq)).trans ?_
      rw [mfderiv_eq_fderiv]
      erw [hfd]
      ext
      rfl
    rw [heq.mfderiv_eq, hc]
    simp
  have hstrict : HasStrictDerivAt g (deriv g a) a := hga.hasStrictDerivAt
  set Φ := (hstrict.hasStrictFDerivAt_equiv hder).toOpenPartialHomeomorph g
  have haΦ : a ∈ Φ.source :=
    (hstrict.hasStrictFDerivAt_equiv hder).mem_toOpenPartialHomeomorph_source
  have hga0 : g a = π q₀ := by simp [g, a, e.left_inv hq]
  have hderev : ∀ᶠ w in 𝓝 a, deriv g w ≠ 0 := hga.deriv.continuousAt.eventually_ne hder
  have hN : ∀ᶠ w in 𝓝 a, w ∈ e.target ∧ DifferentiableAt ℂ g w ∧ deriv g w ≠ 0 := by
    filter_upwards [e.open_target.mem_nhds (mem_chart_target ℂ q₀), hgm, hderev]
      with w h1 h2 h3
    exact ⟨h1, h2.differentiableAt, h3⟩
  have hM : ∀ᶠ z in 𝓝 (π q₀), z ∈ Φ.target ∧ (Φ.symm z ∈ e.target ∧
      DifferentiableAt ℂ g (Φ.symm z) ∧ deriv g (Φ.symm z) ≠ 0) := by
    have htgt : Φ.target ∈ 𝓝 (π q₀) := by
      rw [← hga0]
      exact Φ.open_target.mem_nhds (Φ.map_source haΦ)
    have hsymm : Tendsto Φ.symm (𝓝 (π q₀)) (𝓝 a) := by
      rw [← hga0]
      exact Φ.tendsto_symm haΦ
    filter_upwards [htgt, hsymm.eventually hN] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hM
  refine ⟨δ, hδ, e.symm ∘ Φ.symm, ?_, ?_, ?_⟩
  · show e.symm (Φ.symm (π q₀)) = q₀
    rw [← hga0, show g a = Φ a from rfl, Φ.left_inv haΦ]
    exact e.left_inv hq
  · intro z hz
    obtain ⟨hzt, hze, hzd, hzder⟩ := hball hz
    refine ⟨Φ.right_inv hzt, ?_⟩
    have hd1 : HasDerivAt Φ.symm (deriv g (Φ.symm z))⁻¹ z :=
      Φ.hasDerivAt_symm hzt hzder hzd.hasDerivAt
    exact (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) hze).comp z
      hd1.differentiableAt.mdifferentiableAt
  · rw [Set.image_comp]
    have hsub : ball (π q₀) δ ⊆ Φ.target := fun z hz ↦ (hball hz).1
    have h1 : IsOpen (Φ.symm '' ball (π q₀) δ) :=
      Φ.isOpen_image_symm_of_subset_target isOpen_ball hsub
    refine e.isOpen_image_symm_of_subset_target h1 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2.1

end

end Ising3D
