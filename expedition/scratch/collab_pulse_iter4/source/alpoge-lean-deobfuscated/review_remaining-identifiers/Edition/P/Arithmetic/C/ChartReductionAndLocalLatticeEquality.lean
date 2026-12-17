/- Reading edition
Constructs reduction data for the selected chart and uses its frame properties to identify
the frame system’s local lattice with the prescribed unit sublattice.
-/

module
public import P.Arithmetic.C.ChartFrameDegreeAndLocalBounds
public import P.Arithmetic.L.LiftingSeparatingPlaneCharts
public import P.Arithmetic.I.IntegralSectionCriteriaAndReduction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) {J : ℝ} (he : X.IsIntegralSpanningBasis J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure IsChartReduction (c : s.σ.Γ) (e' : Fin (gridDimension s.σ.g d) → (X.place l hl).functionField3)
    (G : (X.place l hl).ResidueField7[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  hCoeffReduction : ∀ j i, (X.place l hl).reduction.reduceBase
    (algebraMap X.F X.closure2 (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  reduces : (X.place l hl).reduction.IsFrame2 (algebraMap X.K X.L (C.chartX3 c))
    fun j : Fin s.σ.chartDegree2 => algebraMap X.K X.L (C.chartY3 c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.IsSeparatingReduction (algebraMap X.K X.L (C.chartX3 c))
  hYMem11 : algebraMap X.K X.L (C.chartY3 c) ∈ (X.place l hl).reduction.W
  hXReduction : (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (C.chartX3 c)) = chartX (evalLinearTriple e' (la c))
  hYReduction : (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (C.chartY3 c)) = chartY (evalLinearTriple e' (la c))
  hValOne14 : (X.place l hl).reduction.valuation4 (algebraMap X.K X.L (C.chartDerivative2 c)) = 1

include he

theorem chart_reduction_of_separating_plane_chart (c : s.σ.Γ) {e' : Fin (gridDimension s.σ.g d) → (X.place l hl).functionField3}
    {G : (X.place l hl).ResidueField7[X][Y]}
    (hOneLeE4 : ∀ a, e' a = (X.place l hl).reduction.residueMap8
      (algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4)))
    (hG : IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor (X.place l hl).ResidueField7
      ((X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (X.place l hl).coord))) (evalLinearTriple e' (la c)) G) :
    C.IsChartReduction hl c e' G := by
  classical
  obtain rfl : e' = _ := funext hOneLeE4
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hGoodSpec := (X.place l hl).good.is_good_reduction
  obtain ⟨sp, hSpanEq⟩ := hGoodSpec.exists_preserving_specialization
  have hD : derivativeWrt X.F X.x (X.place l hl).coord ≠ 0 := FrobeniusPointReduction.IsSeparatingReduction.differential_x_functional_ne_zero hx hz
  have hEMem : ∀ a, e a ∈ X.indexedComponent 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hEMemLocal : ∀ a, e a ∈ X.levelLattice l hl 4 := fun a => by
    rw [← he.unitSublatticeEq l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hQuotMem : ∀ a, algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.IsIntegralSection X.F X.x (X.place l hl).coord 4 (e a) from hEMemLocal a).mem
  have hCombMem : ∀ i, evalLinearTriple e (la c) i ∈ X.indexedComponent 4 := fun i => by
    simp only [evalLinearTriple, evalLinearForm]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (hEMem a) _
  set w : Fin 3 → X.K := fun i => evalLinearTriple e (la c) i / derivativeWrt X.F X.x (X.place l hl).coord ^ 4 with hw
  have hWImageEq : ∀ i, algebraMap X.K X.L (w i) =
      evalLinearForm (fun a => algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, evalLinearTriple, evalLinearForm, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have hWMemReduction : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [hWImageEq]; exact (FrobeniusPointReduction.reduce_eval_linear_form hQuotMem _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      riemannRochSpace (((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (FrobeniusPointReduction.div_deriv_pow_mem_sections_iff (k := X.closure2) (L := X.L) hx
      (FrobeniusPointReduction.IsSeparatingReduction.transcendental_of_map X.F hz) (n := 4)).2 (hCombMem i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (w i))) =
      evalLinearTriple (fun a => (X.place l hl).reduction.residueMap8
        (algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [hWImageEq, (FrobeniusPointReduction.reduce_eval_linear_form hQuotMem _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • differentialDivisor (X.place l hl).ResidueField7
        ((X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, hSpanEq.differential_divisor_reduction hGoodSpec hz]
  have hc : IsSeparatingPlaneChart ((((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, hCoeffBound, hfr, hFactorSpec, hprim, hWitness⟩ := hSpanEq.lift_separating_chart_over_base X.F hsL hWMemReduction hc
  obtain ⟨-, -, hxr, hyr, -⟩ := hSpanEq.chart_and_frame_of_reduced_chart hsL hWMemReduction hc.toBasePointFreeGeneratingTriple
  have hx1 : w 1 / w 0 = C.chartX3 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.chartY3 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : chartX (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.chartX3 c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : chartY (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.chartY3 c) := by
    rw [← hy1, map_div₀]; rfl
  have hPlaneHeight := hG₀.isPlaneModel
  rw [hxL, hyL] at hPlaneHeight
  have hCurveHeight := (show IsSeparatingPlaneChart _ _ _ from C.localCharts c).isPlaneModel
  rw [show chartX (fun i => algebraMap X.K X.L (evalLinearTriple e (la c) i)) = algebraMap X.K X.L (C.chartX3 c) from
      (map_div₀ _ _ _).symm,
    show chartY (fun i => algebraMap X.K X.L (evalLinearTriple e (la c) i)) = algebraMap X.K X.L (C.chartY3 c) from
      (map_div₀ _ _ _).symm] at hCurveHeight
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.closure2).injective) (hPlaneHeight.unique2 hCurveHeight)
  have hIndexWeightEq : (C.G c).natDegree = s.σ.chartDegree2 := (C.localCharts c).natDegree_eq3 s.σ.two_le
  rw [hIndexWeightEq, hx1, hy1] at hfr
  rw [hx1, hy1] at hWitness
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (hCoeffBound j i).1, fun j i => (hCoeffBound j i).2, hfr, hx1 ▸ hprim, hy1 ▸ hFactorSpec, hxr, hyr, hWitness⟩

private theorem exists_selected_chart_reduction :
    ∃ (e' : Fin (gridDimension s.σ.g d) → (X.place l hl).functionField3) (G : (X.place l hl).ResidueField7[X][Y]),
      C.IsChartReduction hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, hOneLeE4, hG, -, -⟩ := C.goodReduction4 l hl
  exact ⟨e', G, C.chart_reduction_of_separating_plane_chart he hl _ hOneLeE4 hG⟩

theorem selected_frame_good_reduction : (C.eventual_base_mem (.inl (C.pair l).1)).IntegralPlaneModel l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.chartY3 (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.exists_selected_chart_reduction he hl
  have hGoodPair : IsPlaneModel (C.chartX3 (C.pair l).1) (C.chartY3 (C.pair l).1) (C.G (C.pair l).1) :=
    (C.localCharts _).plane_model
  have hIndexWeightEq : (C.G (C.pair l).1).natDegree = s.σ.chartDegree2 := (C.localCharts _).natDegree_eq3 s.σ.two_le
  have hfd : (C.eventual_base_mem (.inl (C.pair l).1)).degree3 = s.σ.chartDegree2 := hGoodPair.natDegree_eq.symm.trans hIndexWeightEq
  refine ⟨hGoodPair, fun a ha => ?_, hr.isPrimitive.mem, hr.hYMem11, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.chartDegree2 :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.reduces.mapped_aeval_aeval_mem_iff_coeff_mem hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, FrobeniusPointReduction.mem_iff_valuation_le_one, map_inv₀]
    change ((X.place l hl).reduction.valuation4 (algebraMap X.K X.L (C.chartDerivative2 (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.hValOne14, inv_one]

omit he in
private theorem regular_differential_coeff_aeval_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.IsIntegralOverParameter y) (P : F[X][Y]) : η.IsIntegralOverParameter (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem selected_auxiliary_mem_frame_lattice :
    C.lineMultiplier (.inl (C.pair l).1) ∈ (C.eventual_base_mem (.inl (C.pair l).1)).localIntegralClosure l := by
  obtain ⟨e', G, hr⟩ := C.exists_selected_chart_reduction he hl
  have hg := C.selected_frame_good_reduction he hl
  refine hg.mem_local_integral_closure (IsIntegral.pow (regular_differential_coeff_aeval_aeval (Frame.integral_of_mem_order_ring hg.y_mem_parameterClosure)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, FrobeniusPointReduction.mem_iff_valuation_le_one]
  exact hr.hValOne14.le

theorem local_lattice_eq_unit_sublattice (hT : ChartTreeHypotheses) (k : ℕ) : (C.selectedLineFrames hT).localLattice (X.indexedComponent k) k l = X.levelLattice l hl k := by
  obtain ⟨e', G, hr⟩ := C.exists_selected_chart_reduction he hl
  have hc : (C.selectedLineFrames hT).initialData6 l = {.inl (C.pair l).1} := by simp [selectedLineFrames, hl]
  have hd := (C.line_differential_reciprocal (.inl (C.pair l).1)).2
  have ha : derivativeWrt X.F (C.chartX3 (C.pair l).1) X.x = (derivativeWrt X.F X.x (C.chartX3 (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have hWitness : (X.place l hl).reduction.valuation4
      (algebraMap X.K X.L (C.chartDerivative2 (C.pair l).1 ^ (s.σ.chartDegree2 * k))) = 1 := by
    rw [map_pow, map_pow, hr.hValOne14, one_pow]
  ext u
  have hμ : (C.eventual_base_mem (.inl (C.pair l).1)).triv k u =
      u / derivativeWrt X.F X.x (C.chartX3 (C.pair l).1) ^ k * C.chartDerivative2 (C.pair l).1 ^ (s.σ.chartDegree2 * k) := by
    change u * (C.lineMultiplier (.inl (C.pair l).1) * derivativeWrt X.F (C.chartX3 (C.pair l).1) X.x) ^ k = _
    rw [ha, lineMultiplier, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [FrameSystem.mem_local_lattice_iff_of_singleton hc (C.selected_frame_good_reduction he hl) (C.pluricanonical_frame_bounds hT k)]
  change u ∈ X.indexedComponent k ∧ algebraMap X.K X.L ((C.eventual_base_mem (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.IsIntegralSection X.F X.x (X.place l hl).coord k u
  rw [FrobeniusPointReduction.isIntegralSection_iff_change_param X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, FrobeniusPointReduction.mem_iff_valuation_le_one, map_mul, map_mul, hWitness, mul_one,
    ← FrobeniusPointReduction.mem_iff_valuation_le_one]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
