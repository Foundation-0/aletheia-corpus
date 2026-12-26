/- Reading edition
Shows that the analytic input bundle guarantees every datum satisfies the approximate
closure condition, using logarithmic derivation frames to control vanishing on finite
point sets.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.C.ChartHeightBudgetEstimates

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace ProjectiveVarieties2.OperatorModel
open nuProps

theorem valid_data_of_analytic_inputs : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.IteratedDerivativeNormBound J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P hMemU y hy s hs => by
  obtain ⟨pj, -, hLift53⟩ := ok (G' y) (o.holomorphicCharts _ _ _ _ _ _ J' U G' hMemU.top y hy)
  have pa := hMemU.patch y hy
  obtain ⟨hLift53, mp, pf⟩ := hLift53 (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := hMemU.base.canonical
  rw [(o.normSquaredIntegral σ J J' D ok p U G G' P hMemU y hy).2]
  refine int o.hGNonneg8 (D.K (G' y)).exists_measure_of_chart_densities (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.PerturbedDeterminantContinuity _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).holomorphic x, mem_chart_source _ x,
      continuousAt_chartMetric_sum o.toProjectiveGeometryInputs.toCoreAnalyticInputs.toCurvatureLaws.toExtendedLaws.toChartAnalysisLaws.toBaseLaws2 fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).holomorphic x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).holomorphic x
  obtain ⟨r1, r2⟩ := chartAt_pair o.D1 _ x
  obtain ⟨q, hChart⟩ := (pj.holomorphic _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 hChart
  have on : ∀ᶠ z in 𝓝 (c x), On2 (gen (G' y)) (RingHom.id ℂ) (q z) := hChart.2.mono fun z hz => (o.ConeTangentCriterion _ _ (G' y) _).1.2 hz.2.1
  have hAnalytic := hChart.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.periodPoints2 ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.chartTransform2 σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β hAnalytic hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), On2 (gen (G y)) (RingHom.id ℂ) ((P y).point2 (RingHom.id ℂ) β (q z) i) ∧ (P y).point2 (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := exists_hasFDerivAt_eval_comp hAnalytic.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.periodPoints2 ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [PatchPolynomials.point2, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 hMulLe17 using fun i => exists_finrank_tangent (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = pullbackMetricMatrix (fun z => (P y).point2 (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.lineField σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc hChart hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), hLift53.2 c q x β hc hChart hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.FrameDeterminantBounds2 _ _ _ (fun i => (P y).point2 (RingHom.id ℂ) β (q (c x)) i) T (fun i => partialDeriv3 (fun z => (P y).point2 (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (hMulLe17 i _).2 ?_, (ev i).self_of_nhds.2, fun a => (fderiv_mem_tangent (a1 i).differentiableAt (ev i) a).imp_left (hMulLe17 i _).2⟩)
    fun w hw => hs _ hChart.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (hMulLe17 i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.ConeTangentCriterion _ _ (G y) ((P y).point2 (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (hMemU.base.form y hy) m).1

end ProjectiveVarieties2.OperatorModel
