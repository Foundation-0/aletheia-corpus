/- Reading edition
Uses homogenized cover identities to prove that two base charts cover every place and that
the resulting sections satisfy their weighted pluricanonical divisor bounds.
-/

module
public import P.Arithmetic.C.CoreChartPlaneModels

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {x : σ.ChartParameterIndex → k}

namespace RectangleRepresentation
omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_const_le_one5 (P : Place2 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_homogenization_le_pow (P : Place2 k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (hWitness : P.1 v ≤ μ) : P.1 (homogeneousEval4 d q w u v) ≤ μ ^ d := by
  unfold homogeneousEval4
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (valuation_const_le_one5 P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' hWitness j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem eq_of_mul_ge_of_le {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra hNonzero
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb hNonzero)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem Core.chart_triple_pow_eq_sum_cover_witness (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) (b : Fin 2)
    (j : Fin 3) :
    σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b) j ^ (4 * σ.chartDegree2 + 1) =
      ∑ b', homogeneousEval4 (3 * σ.chartDegree2 + 1) (coverWitness x b j b')
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 0)
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 1)
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 2) *
        (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 0 *
          homogeneousEval4 (σ.chartDegree2 - 1) (derivative (equation2 x (σ.base b')))
            (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 0)
            (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 1)
            (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.chartDegree2 := by have := σ.two_le; unfold chartDegree2; omega
  have hb := hc.base_chart_properties
  have key := (hb.1.weightedQuotient_eq_iff_dvd hb.2.1 σ.chartDegree2 (4 * (4 * σ.chartDegree2 + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, normalizedEval ξ υ (equation2 x σ.baseChart) σ.chartDegree2 (4 * d) (σ.evalHomogenizedNumerator (baseNumerator x) c d q) =
      homogeneousEval4 d q (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0)
        (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 1) (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 2) :=
    fun c d q => hc.homogeneous_numerator_eval c d q
  rw [show 4 * (4 * σ.chartDegree2 + 1) = (4 * σ.chartDegree2 + 1) * 4 by ring, weightedQuotient_pow] at key
  refine key.trans ?_
  rw [show (4 * σ.chartDegree2 + 1) * 4 = 4 * (3 * σ.chartDegree2 + 1) + (4 + 4 * (σ.chartDegree2 - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.evalHomogenizedNumerator (baseNumerator x) (σ.base b') (3 * σ.chartDegree2 + 1)
    (coverWitness x b j b') * (baseNumerator x (σ.s (σ.base b') 0) * σ.homogenizedDerivative (equation2 x) (baseNumerator x) (σ.base b'))),
    weightedQuotient_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, weightedQuotient_mul, weightedQuotient_mul, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem homogenized_derivative_eval_eq (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) (c : σ.Γ) :
    σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0 *
        homogeneousEval4 (σ.chartDegree2 - 1) (derivative (equation2 x c))
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0)
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 1)
          (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 2) =
      σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0 ^ σ.chartDegree2 *
        aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
          (derivative (equation2 x c)) := by
  have hn : 1 ≤ σ.chartDegree2 := by have := σ.two_le; unfold chartDegree2; omega
  have hp := hc.derivative_numerator_eval c
  have hF := hc.homogeneous_numerator_eval c (σ.chartDegree2 - 1) (derivative (equation2 x c))
  unfold scaledPlaneDerivative at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [baseSectionEval]
  rw [show 4 * σ.chartDegree2 = 4 + 4 * (σ.chartDegree2 - 1) by omega, weightedQuotient_mul]
  rfl

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem Core.base_chart_good_at_or (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) (P : Place2 k K) :
    σ.chartGoodAt ξ υ (equation2 x) (baseNumerator x) (σ.base 0) P ∨
      σ.chartGoodAt ξ υ (equation2 x) (baseNumerator x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.chartDegree2 := by have := σ.two_le; unfold chartDegree2; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.chartTriple ξ υ (equation2 x) (baseNumerator x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have hValZero := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 hValZero)
  have hPowNe : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have hPrevBound := h.chart_triple_pow_eq_sum_cover_witness hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.chartDegree2 + 1) ≤
      P.1 (homogeneousEval4 (3 * σ.chartDegree2 + 1) (coverWitness x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * homogeneousEval4 (σ.chartDegree2 - 1) (derivative (equation2 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra hNonzero
    simp only [not_exists, not_le] at hNonzero
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (hPowNe _) fun b' _ => hNonzero b'
    rw [← hPrevBound, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := valuation_homogenization_le_pow P (3 * σ.chartDegree2 + 1) (coverWitness x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := valuation_homogenization_le_pow P (σ.chartDegree2 - 1) (derivative (equation2 x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.chartDegree2 + 1) =
      P.1 (S b j) ^ (3 * σ.chartDegree2 + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.chartDegree2 - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := eq_of_mul_ge_of_le hH (mul_le_mul' (hle b' 0) hQ) (hPowNe _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine eq_of_mul_ge_of_le hQ (hle b' 0) (hPowNe _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (homogeneousEval4 (σ.chartDegree2 - 1) (derivative (equation2 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.chartDegree2 - 1) := by
    refine eq_of_mul_ge_of_le (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have hBase := homogenized_derivative_eval_eq hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.chartDegree2 = z * z ^ (σ.chartDegree2 - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at hBase
  have hCancel := mul_left_cancel₀ hS0 hBase
  have hEquation : σ.chartGoodAt ξ υ (equation2 x) (baseNumerator x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have hWitness := congrArg P.1 hCancel
      rw [h3, map_mul, map_pow, h2] at hWitness
      exact (mul_eq_left₀ (hPowNe _)).1 hWitness.symm
  fin_cases b'
  · exact Or.inl hEquation
  · exact Or.inr hEquation

theorem Core.sectionValue_eq_chartSectionEval (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) (c : σ.Γ)
    (s : σ.coefficientSpace) : σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) s =
      σ.chartSectionEval ξ υ (equation2 x) (baseNumerator x) c (σ.wt s) (chartNumerator x c s) :=
  (hc.numerator_relation_iff c _ (totalDegreeLE_coordinateNumerator x c s)).1 (h.transition c s)

theorem Core.sectionValue_mem_pluricanonicalSpace (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) (s : σ.coefficientSpace) :
    σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) s ∈ pluricanonicalSpace k ξ (σ.wt s) :=
  hc.mem_pluricanonical_of_cover (h.base_chart_good_at_or hc) (h.sectionValue_eq_chartSectionEval hc _ s)

theorem Core.chart_zero_attains_divisor_bound (h : Core x) (hc : σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x)) {c : σ.Γ}
    {P : Place2 k K} (hP : σ.chartGoodAt ξ υ (equation2 x) (baseNumerator x) c P) :
    AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k ξ) (σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0) P := by
  have hcAux := hc.valuation_transition hP (σ.wt (σ.s c 0)) (chartNumerator x c (σ.s c 0))
  rw [← h.sectionValue_eq_chartSectionEval hc c (σ.s c 0)] at hcAux
  have hEqS : σ.sectionValue3 ξ υ (equation2 x) (baseNumerator x) (σ.s c 0) =
      σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c 0 := by
    change σ.baseSectionEval ξ υ (equation2 x) (σ.wt (σ.s c 0)) _ = σ.baseSectionEval ξ υ (equation2 x) 4 _
    rw [σ.sectionWeight]
  rw [hEqS, σ.sectionWeight] at hcAux
  unfold AttainsDivisorBound
  rw [hcAux]
  have hcProp := hc.isPlaneModel c
  have hx := hP.1
  have hy := valuation_root_le_one_of_monic P hcProp.monic hcProp.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c)
    (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)) hq
  rw [map_sub, map_mul, map_mul, hcProp.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
      (chartNumerator x c (σ.s c 0))) * P.1 (aevalAeval (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c)
      (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c) (unitWitness x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (valuation_aevalAeval_le_one P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (valuation_aevalAeval_le_one P hx hy _)))
  rw [hN, one_mul]

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
