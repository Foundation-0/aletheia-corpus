/- Reading edition
Shows from the analytic inputs that every valid datum has a locally constant closure
invariant and nonvanishing discriminant for its associated coefficient data.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem valid_data_const_and_discriminant : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.const J D.ν ∧ Cert.LiftVanishesOfZeroDerivative J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, hOSpec, hOAux, Φ, μ', mt, -, tr⟩ := o.localTrivialization3 σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, hxData, hi, rk⟩ := o.derivativeRepr σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds hOSpec, hi.isOpen.mem_nhds hxData] with t a b c
    have hTrace := (o.classBound _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [ThetaFamilyData2.ν, ThetaFamilyData2.ν, (rk t c).1, (rk y hxData).1, o.MetricLinearCombinations _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) hTrace (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.PullbackMetricCohomology _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (hOAux b)).2.2 i) hTrace (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (hOAux b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨hTFst, e⟩ := o.normSquaredIntegral σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).exists_measure_of_chart_densities.1
    have v₁ := (D.K (G' y)).exists_measure_of_chart_densities.2.1
    have hPos := fun x => ((o.hGNonneg8 _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (hPos x).le)
      (hTFst.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (hTFst.ae_eq_iff_eq _ continuous_zero).1 e1
    have hOmegaZero : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (hPos x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [hOmegaZero] at t
    exact (o.chartTransform2 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end ProjectiveVarieties2.OperatorModel
