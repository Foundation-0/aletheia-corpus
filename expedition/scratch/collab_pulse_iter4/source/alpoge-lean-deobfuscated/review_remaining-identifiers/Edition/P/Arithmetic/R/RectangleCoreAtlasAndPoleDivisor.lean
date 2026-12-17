/- Reading edition
Derives simple poles and an exact pole divisor formula from rectangle core identities,
then establishes atlas realization and a criterion for pluricanonical bases.
-/

module
public import P.Arithmetic.C.ChartCoverageAndPluricanonicalSections
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {x : σ.ChartParameterIndex → k}

private theorem chartX_pole_divisor_le {A : Divisor3 k K} {s : Fin 3 → K} (h0 : s 0 ∈ riemannRochSpace A) (h1 : s 1 ∈ riemannRochSpace A)
    (hs0 : s 0 ≠ 0) (hx : chartX s ≠ 0) : (principalDivisorOfFunction k (chartX s))⁻ ≤ principalDivisorOfFunction k (s 0) + A := by
  have hmul : chartX s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (mem_riemann_roch_iff_neg_le_order hs0).1 h0 P
  have b := (mem_riemann_roch_iff_neg_le_order hs1).1 h1 P
  have c := P.order_mul3 hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    principal_divisor_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem attains_or_of_pole_divisor_eq {A : Divisor3 k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : chartX s ≠ 0)
    (he : (principalDivisorOfFunction k (chartX s))⁻ = principalDivisorOfFunction k (s 0) + A) (P : Place2 k K) : AttainsDivisorBound A (s 0) P ∨ AttainsDivisorBound A (s 1) P := by
  have hmul : chartX s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.order_mul3 hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    principal_divisor_apply, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold AttainsDivisorBound
  rw [P.v_eq_sum_V hs0, P.v_eq_sum_V hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace RectangleRepresentation

private theorem Core.chartTriple_mem_four_canonical (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x))
    (c : σ.Γ) (j : Fin 3) :
    σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c j ∈ riemannRochSpace (((4 : ℕ) : ℤ) • differentialDivisor k ξ) := by
  have hm := h.sectionValue_mem_pluricanonicalSpace hc (σ.s c j)
  simp only [sectionValue3, σ.sectionWeight] at hm
  exact hm

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem Core.infinity_power_identity (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) :
    σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base 1) 0 ^ 19 =
      σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (σ.inf 0) *
          σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 ^ 9 +
        σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (σ.inf 1) *
          σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 ^ 8 := by
  obtain ⟨hGen23, -, hy⟩ := hc.base_chart_properties
  have hinf := h.inf
  simp only [infinityCoverCondition] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, hGen23.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [chartTriple, sectionValue3, baseSectionEval, normalizedEval, σ.infWeight, pow_mul']
  have hz := pow_ne_zero σ.chartDegree2 hy
  generalize aevalAeval ξ υ (derivative (equation2 x σ.baseChart)) ^ σ.chartDegree2 = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.base_section_order_bounds (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x))
    (P : Place2 k K) :
    0 ≤ P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P ∧
      -(P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P) ≤ P.ord2 ξ ∧
      (1 ≤ P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P →
        P.ord2 ξ = -1 ∧ P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P = 1) := by
  obtain ⟨hGen23, hsep, -⟩ := hc.base_chart_properties
  have hξ : ξ ≠ 0 := hGen23.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.baseChart
  have hmul : ξ * σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 =
      σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 1 := by
    calc ξ * σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 =
        σ.chartX3 ξ υ (equation2 x) (baseNumerator x) σ.baseChart *
          σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 := by rw [hc.xEq]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (mem_riemann_roch_iff_neg_le_order hs0).1 (h.chartTriple_mem_four_canonical hc σ.baseChart 0) P
  have b := (mem_riemann_roch_iff_neg_le_order hs1).1 (h.chartTriple_mem_four_canonical hc σ.baseChart 1) P
  have c := P.order_mul3 hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.chartGoodAt ξ υ (equation2 x) (baseNumerator x) (σ.base 0) P := fun hg => by
    have he := h.chart_zero_attains_divisor_bound hc hg
    unfold AttainsDivisorBound at he
    rw [P.v_eq_sum_V hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.chart_zero_attains_divisor_bound hc ((h.base_chart_good_at_or hc P).resolve_left hnot)
  unfold AttainsDivisorBound at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have hValSectionZeroLe := (mem_riemann_roch_iff_valuation_le.1 (h.sectionValue_mem_pluricanonicalSpace hc (σ.inf 0))) P
  have hga := (mem_riemann_roch_iff_valuation_le.1 (h.sectionValue_mem_pluricanonicalSpace hc (σ.inf 1))) P
  simp only [σ.infWeight, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hValSectionZeroLe hga
  have hValAdd := P.1.map_add (σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (σ.inf 0) *
      σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 ^ 9)
    (σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (σ.inf 1) *
      σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0 ^ 8)
  rw [← h.infinity_power_identity hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.v_eq_sum_V hs0] at hValAdd
  have hv' := hValAdd.trans (max_le_max (mul_le_mul_left hValSectionZeroLe _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : differentialDivisor k ξ P = P.ord2 (derivativeWrt k P.u ξ) := differentialDivisor_apply hsep P
  have hValXiNotLeOne : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_derivative_le_one P hreg)
    omega
  have hOrderXiNotNonneg : ¬0 ≤ P.ord2 ξ := fun h0 => hValXiNotLeOne ((P.order_nonneg_iff_valuation_le_one2 ξ).1 h0)
  have hXiTermNeZero : derivativeWrt k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [Place2.ord2, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := valuation_derivative_le P hξ
  rw [P.v_eq_sum_V hXiTermNeZero, WithZero.exp_le_exp] at hd
  omega

theorem Core.simple_poles_and_pole_divisor_eq (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) :
    (∀ P : Place2 k K, -1 ≤ P.ord2 ξ) ∧
      (principalDivisorOfFunction k ξ)⁻ = principalDivisorOfFunction k (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) +
        ((4 : ℕ) : ℤ) • differentialDivisor k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.base_section_order_bounds hc P
    by_cases ho : 1 ≤ P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.base_section_order_bounds hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      principal_divisor_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.ord2 (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) σ.baseChart 0) + 4 * differentialDivisor k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.realizes_atlas_of_plane_model (h : Core x) (hk : NonzeroNatCastsThrough k σ.chartDegree2) (hc : IsPlaneModel ξ υ (baseEquation x)) :
    RealizesPlaneAtlas x ξ υ := by
  have hp := h.to_chart_system hk hc
  obtain ⟨-, hsep, -⟩ := hp.base_chart_properties
  have hNegDegreeEq : ∀ c, (principalDivisorOfFunction k (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c))⁻.degree = σ.chartDegree2 := fun c => by
    rw [degree_pole_divisor_eq_finrank (hp.isPlaneModel c).transcendental, ← (hp.isPlaneModel c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (degree_and_dimension_differentialDivisor hsep).1
  have hg := σ.two_le
  have hGenusEq : genus2 k K = σ.g := by
    have h1 := hNegDegreeEq σ.baseChart
    rw [hp.xEq, (h.simple_poles_and_pole_divisor_eq hp).2, map_add, degree_principal_divisor, map_zsmul, hdx, chartDegree2] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have hPointwiseOr : ∀ c P, AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k ξ) (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0) P ∨
      AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k ξ) (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 1) P := fun c =>
    attains_or_of_pole_divisor_eq (hp.ne_zero c) (hp.isPlaneModel c).transcendental.ne_zero <|
      eq_of_le_of_degree_ge2 (chartX_pole_divisor_le (h.chartTriple_mem_four_canonical hp c 0) (h.chartTriple_mem_four_canonical hp c 1) (hp.ne_zero c)
        (hp.isPlaneModel c).transcendental.ne_zero) <| by
        have h1 := hNegDegreeEq c
        simp only [chartX3] at h1
        rw [h1, map_add, degree_principal_divisor, map_zsmul, hdx, hGenusEq, chartDegree2]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { genusEq := hGenusEq
      natDegree_eq := hp.natDegree_eq
      chart2 := fun c =>
        { mem := h.chartTriple_mem_four_canonical hp c
          free := hPointwiseOr c
          transcendental := (hp.isPlaneModel c).transcendental
          heightBound22 := (hp.isPlaneModel c).heightBound22
          isPlaneModel := hp.isPlaneModel c
          isDeg := by rw [hp.natDegree_eq c]; exact hp.isDeg c
          is_separating_parameter2 := hp.is_separating_parameter2 c }
      xEq := hp.xEq
      yEq := hp.yEq
      mem := h.sectionValue_mem_pluricanonicalSpace hp
      cover := h.base_chart_good_at_or hp
      degreeEq2 := (h.simple_poles_and_pole_divisor_eq hp).1
      value := h.sectionValue_eq_chartSectionEval hp }

theorem RealizesPlaneAtlas.section_values_linear_independent_and_span (h : RealizesPlaneAtlas x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.coefficientSpace}
    {L : α → BivariateCoeffIndex d → k} (hL : IsNumeratorRemainderDual x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (f a)) = pluricanonicalSpace k ξ w := by
  obtain ⟨hGen23, hsep, -⟩ := h.toIsPlaneAtlas.to_chart_system.base_chart_properties
  have hSectionValueEq : ∀ a, σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (f a) =
      normalizedEval ξ υ (baseEquation x) σ.chartDegree2 w (baseNumerator x (f a)) := fun a => by
    simp only [sectionValue3, baseSectionEval, hf a]
  have hli : LinearIndependent k fun a => σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [hSectionValueEq] at ht
    rw [← weightedQuotient_sum] at ht
    have h0 : normalizedEval ξ υ (baseEquation x) σ.chartDegree2 w (∑ a, t a • baseNumerator x (f a)) =
        normalizedEval ξ υ (baseEquation x) σ.chartDegree2 w 0 := by
      rw [ht]
      simp [normalizedEval]
    rw [hGen23.weightedQuotient_eq_iff_dvd hsep, sub_zero] at h0
    exact congrFun (IsCoefficientDual.coeff_eq_zero_of_dvd_sum_smul (equation_monic x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (f a)) ≤
      pluricanonicalSpace k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := finrank_pluricanonicalSpace hsep hw (h.genusEq ▸ hg)
  rw [h.genusEq] at hrank
  have hfin : Module.finrank k (pluricanonicalSpace k ξ w) = Fintype.card α := by
    have hCardAlpha : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans hCardAlpha.symm
  have : FiniteDimensional k (pluricanonicalSpace k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
