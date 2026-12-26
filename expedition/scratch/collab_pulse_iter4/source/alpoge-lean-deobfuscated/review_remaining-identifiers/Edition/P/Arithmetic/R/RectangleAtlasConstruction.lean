/- Reading edition
Builds an atlas from separating plane charts satisfying divisor and covering conditions.
It extracts plane models, pole divisors and good-reduction criteria, then relates
pluricanonical coordinates to derivative numerators.
-/

module
public import P.Arithmetic.R.RectangleCoreAtlasAndPoleDivisor

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.coefficientSpace → k[X][Y]}

private theorem attainsDivisorBound_mul {A : Divisor3 k K} {s f : K} {P : Place2 k K} (h : AttainsDivisorBound A s P) (hf : f ≠ 0) :
    AttainsDivisorBound (A - principalDivisorOfFunction k f) (s * f) P := by
  rw [AttainsDivisorBound, map_mul, h, P.v_eq_sum_V hf, ← WithZero.exp_add, Finsupp.sub_apply, principal_divisor_apply, sub_eq_add_neg]

theorem IsSeparatingPlaneChart.rescale_and_ratios_eq {A : Divisor3 k K} {s : Fin 3 → K} {E : k[X][Y]} (h : IsSeparatingPlaneChart A s E) {f : K} (hf : f ≠ 0) :
    IsSeparatingPlaneChart (A - principalDivisorOfFunction k f) (fun j => s j * f) E ∧ chartX (fun j => s j * f) = chartX s ∧
      chartY (fun j => s j * f) = chartY s := by
  have hx : chartX (fun j => s j * f) = chartX s := mul_div_mul_right _ _ hf
  have hy : chartY (fun j => s j * f) = chartY s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (attainsDivisorBound_mul · hf) (attainsDivisorBound_mul · hf), ?_, ?_⟩,
    ?_, h.isDeg, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [mem_riemann_roch_iff_effective (mul_ne_zero e hf), principal_divisor_mul e hf]
    convert (mem_riemann_roch_iff_effective e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.heightBound22
  · rw [hx, hy]; exact h.isPlaneModel
  · rw [hx]; exact h.is_separating_parameter2

namespace RectangleRepresentation

theorem atlas_of_separating_charts (hg : genus2 k K = σ.g) {x₀ : K} (hx₀ : IsSeparatingElement k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor k x₀) (s c) (G c)) (hξ : ξ = chartX (s σ.baseChart))
    (hYCoord2 : υ = chartY (s σ.baseChart)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.chartTriple ξ υ G N c j = a • (s c j * derivativeWrt k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.sectionValue3 ξ υ G N t ∈ pluricanonicalSpace k ξ (σ.wt t))
    (hcov : ∀ P : Place2 k K, IsRegularChartAt (chartX (s (σ.base 0))) (chartY (s (σ.base 0))) (G (σ.base 0)) P ∨
      IsRegularChartAt (chartX (s (σ.base 1))) (chartY (s (σ.base 1))) (G (σ.base 1)) P)
    (hValBound23 : ∀ P : Place2 k K, P.ord2 (s σ.baseChart 0) + (((4 : ℕ) : ℤ) • differentialDivisor k x₀) P ≤ 1) :
    σ.IsPlaneAtlas ξ υ G N ∧ (∀ c, σ.chartX3 ξ υ G N c = chartX (s c)) ∧ ∀ c, σ.chartY3 ξ υ G N c = chartY (s c) := by
  have hsep : IsSeparatingElement k ξ := hξ ▸ (hs σ.baseChart).is_separating_parameter2
  have hD : derivativeWrt k ξ x₀ ≠ 0 := (isSeparating_iff_derivative_ne_zero hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * derivativeWrt k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have hCoordEq : ∀ c, σ.chartTriple ξ υ G N c = fun j => s c j * (algebraMap k K a * derivativeWrt k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have hDivEq : ((4 : ℕ) : ℤ) • differentialDivisor k x₀ - principalDivisorOfFunction k (algebraMap k K a * derivativeWrt k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • differentialDivisor k ξ := by
    rw [principal_divisor_mul ha' (pow_ne_zero _ hD), principal_divisor_eq_zero_iff.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, principal_divisor_zpow,
      differentialDivisor_change hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor k ξ) (σ.chartTriple ξ υ G N c) (G c) ∧
      chartX (σ.chartTriple ξ υ G N c) = chartX (s c) ∧ chartY (σ.chartTriple ξ υ G N c) = chartY (s c) := by
    intro c
    rw [hCoordEq c, ← hDivEq]
    exact (hs c).rescale_and_ratios_eq hf
  have hcx : ∀ c, σ.chartX3 ξ υ G N c = chartX (s c) := fun c => (hc c).2.1
  have hCoeffEq : ∀ c, σ.chartY3 ξ υ G N c = chartY (s c) := fun c => (hc c).2.2
  have hNatDeg : ∀ c, (G c).natDegree = σ.chartDegree2 := fun c => by
    have e := (hc c).1.natDegree_eq3
    rw [map_zsmul, (degree_and_dimension_differentialDivisor hsep).1, hg, smul_eq_mul] at e
    simp only [chartDegree2]
    push_cast at e
    omega
  have hOrdGe : ∀ P : Place2 k K, -1 ≤ P.ord2 ξ := fun P => by
    have e := congrArg (· P) (hs σ.baseChart).chart_x_pole_divisor_eq
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      principal_divisor_apply, ← hξ] at e
    have := hValBound23 P
    omega
  refine ⟨⟨hg, hNatDeg, fun c => (hc c).1, (hcx _).trans hξ.symm, (hCoeffEq _).trans hYCoord2.symm, hmem, fun P => ?_, hOrdGe⟩,
    hcx, hCoeffEq⟩
  simpa only [chartGoodAt, hcx, hCoeffEq] using hcov P

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsPlaneAtlas.atlas_base_plane_model (h : σ.IsPlaneAtlas ξ υ G N) : IsPlaneModel ξ υ (G σ.baseChart) :=
  h.to_chart_system.base_chart_properties.1

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsPlaneAtlas.is_separating_parameter (h : σ.IsPlaneAtlas ξ υ G N) : IsSeparatingElement k ξ :=
  h.to_chart_system.base_chart_properties.2.1

theorem IsPlaneAtlas.chart_x_pole_divisor_eq (h : σ.IsPlaneAtlas ξ υ G N) (c : σ.Γ) :
    (principalDivisorOfFunction k (σ.chartX3 ξ υ G N c))⁻ = principalDivisorOfFunction k (σ.chartTriple ξ υ G N c 0) + ((4 : ℕ) : ℤ) • differentialDivisor k ξ :=
  (h.chart2 c).toBasePointFreeGeneratingTriple.chart_x_pole_divisor_eq

theorem IsPlaneAtlas.goodReduction_iff_attains (h : σ.IsPlaneAtlas ξ υ G N) (c : σ.Γ) (P : Place2 k K) :
    σ.chartGoodAt ξ υ G N c P ↔ AttainsDivisorBound (((4 * σ.chartDegree2 : ℕ) : ℤ) • differentialDivisor k ξ)
      (σ.baseSectionEval ξ υ G (4 * σ.chartDegree2) (N (σ.s c 0) * σ.homogenizedDerivative G N c)) P := by
  have e : ((4 * σ.chartDegree2 : ℕ) : ℤ) • differentialDivisor k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • differentialDivisor k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.to_chart_system.derivative_numerator_eval c, e, (h.chart2 c).nonvanishing_iff_good_reduction]

theorem Core.atlas_core_realization {x : σ.ChartParameterIndex → k} (h : Core x) (hA : σ.IsPlaneAtlas ξ υ (equation2 x) (baseNumerator x)) :
    RealizesPlaneAtlas x ξ υ :=
  { hA with value := h.sectionValue_eq_chartSectionEval hA.to_chart_system }

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem RealizesPlaneAtlas.pluricanonical_coordinate_identity {x : σ.ChartParameterIndex → k} (h : RealizesPlaneAtlas x ξ υ) (c : σ.Γ) (t : σ.coefficientSpace) :
    σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) t *
        aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
          (derivative (equation2 x c)) ^ (σ.wt t * σ.chartDegree2) =
      aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
        (chartNumerator x c t) * derivativeWrt k ξ (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
      (derivative (equation2 x c)) ≠ 0 :=
    (h.chart2 c).isPlaneModel.derivative_ne_zero_iff_separating.2 (h.chart2 c).is_separating_parameter2
  rw [h.value c t, chartSectionEval, normalizedEval, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
