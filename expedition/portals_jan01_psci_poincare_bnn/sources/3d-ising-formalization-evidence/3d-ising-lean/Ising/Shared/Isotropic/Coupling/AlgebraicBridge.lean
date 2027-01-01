import Ising.Shared.Isotropic.Coupling.KDerivativeBridge

/-!
# From a polynomial relation between `K`, `tanh K` and the physical pressure to a formal one
-/

open scoped Topology

namespace Ising3D

/-- A polynomial expression in geometrically bounded series is geometrically bounded, and its sum
is the polynomial evaluated at the sums of the series. -/
theorem geomBounded_seriesSum_mvAeval {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin n → PowerSeries ℂ)
    (hv : ∀ i, GeomBounded (v i) R) (Q : MvPolynomial (Fin n) ℂ) :
    GeomBounded (MvPolynomial.aeval v Q) R ∧ ∀ z : ℂ, ‖z‖ * R < 1 →
      seriesSum (MvPolynomial.aeval v Q) z =
        MvPolynomial.eval (fun i ↦ seriesSum (v i) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, show algebraMap ℂ (PowerSeries ℂ) c = PowerSeries.C c from rfl]
    exact ⟨geomBounded_C c R hR, fun z _ ↦ by rw [seriesSum_C, MvPolynomial.eval_C]⟩
  | add p q hp hq =>
    rw [map_add]
    refine ⟨geomBounded_add hR hp.1 hq.1, fun z hz ↦ ?_⟩
    rw [seriesSum_add hR hp.1 hq.1 hz, hp.2 z hz, hq.2 z hz, map_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine ⟨geomBounded_mul hR hp.1 (hv i), fun z hz ↦ ?_⟩
    rw [seriesSum_mul hR hp.1 (hv i) hz, hp.2 z hz, map_mul, MvPolynomial.eval_X]

/-- If `P(K, tanh K, ψ(K)) = 0` for all small `K > 0`, then `P(κ, x, Ψ) = 0` as a formal power
series in `x = tanh K`. -/
theorem formal_relation_of_isoPressure_relation (P : MvPolynomial (Fin 3) ℂ)
    (h : ∀ᶠ K : ℝ in 𝓝[>] 0,
      MvPolynomial.eval ![(K : ℂ), (Real.tanh K : ℂ), (isoPressure K : ℂ)] P = 0) :
    MvPolynomial.aeval ![artanhSeriesC, (PowerSeries.X : PowerSeries ℂ), pressureSeriesC] P =
      0 := by
  have hR : (0 : ℝ) ≤ 10 := by norm_num
  set v : Fin 3 → PowerSeries ℂ :=
    ![artanhSeriesC, (PowerSeries.X : PowerSeries ℂ), pressureSeriesC]
  have hX : (PowerSeries.X : PowerSeries ℂ) = ((Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) :=
    Polynomial.coe_X.symm
  have hv : ∀ i, GeomBounded (v i) 10 := by
    intro i
    fin_cases i
    · exact geomBounded_artanhSeriesC
    · show GeomBounded PowerSeries.X 10
      rw [hX]
      exact geomBounded_polynomial _ 10 (by norm_num)
    · exact geomBounded_pressureSeriesC
  obtain ⟨hB, hS⟩ := geomBounded_seriesSum_mvAeval hR v hv P
  have hval : ∀ K : ℝ, Real.tanh K ^ 2 < 1 / 100 →
      (fun i ↦ seriesSum (v i) ((Real.tanh K : ℝ) : ℂ)) =
        ![(K : ℂ), (Real.tanh K : ℂ), (isoPressure K : ℂ)] := by
    intro K hK
    funext i
    fin_cases i
    · exact seriesSum_artanhSeriesC_tanh K hK
    · show seriesSum PowerSeries.X _ = _
      rw [hX, seriesSum_polynomial, Polynomial.eval_X]
      rfl
    · exact seriesSum_pressureSeriesC_tanh K hK
  have hall : ∀ᶠ K : ℝ in 𝓝[>] 0,
      MvPolynomial.eval ![(K : ℂ), (Real.tanh K : ℂ), (isoPressure K : ℂ)] P = 0 ∧
        Real.tanh K ^ 2 < 1 / 100 := by
    filter_upwards [h, nhdsWithin_le_nhds eventually_tanh_sq_lt] with K h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hδ : 0 < Real.tanh ε := by
    by_contra hle
    have h0 := Real.artanh_nonpos (not_lt.mp hle)
    rw [Real.artanh_tanh] at h0
    exact absurd hε (not_lt.mpr h0)
  exact eq_zero_of_seriesSum_eq_zero hR hB (Real.tanh ε) hδ fun x hx0 hxδ ↦ by
    obtain ⟨K, hK0, hKε, rfl⟩ := exists_tanh_eq_of_lt hx0 hxδ
    obtain ⟨h1, h2⟩ := hsub ⟨hK0, hKε⟩
    rw [hS _ (norm_tanh_mul_lt h2), hval K h2, h1]

end Ising3D
