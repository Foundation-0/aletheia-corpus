/- Reading edition
Uses linear descent to lift chart congruences and construct global numerator witnesses,
core chart parameters and independence certificates from fibrewise atlas data.
-/

module
public import P.Arithmetic.P.PluricanonicalAtlasLinearDescent
public import P.Arithmetic.W.WeightedOperatorDivisibilityInjective

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, hasGraphSizeBound (k o) (K o)] {σ : RectangleRepresentation}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.coefficientSpace → B[X][Y]}

namespace RectangleRepresentation

omit [∀ o, CharZero (k o)] in
private theorem sum_chart_monomials_eq_sum_polynomials {R : Type} [CommRing R] (N' : σ.coefficientSpace → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × BivariateCoeffIndex d → R) :
    ∑ l : Fin 2 × BivariateCoeffIndex d, T l • (σ.evalHomogenizedNumerator N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.evalHomogenizedNumerator N' (σ.base b) d (bivariateOfCoeffs2 fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bivariate_of_coeffs_eq_sum_smul, evalHomogenizedNumerator, homogeneous_eval_sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem chart_ratio_mul_base_numerator {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.coefficientSpace → F[X][Y]} (h : σ.PlaneChartConditions x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.chartTriple x y G' N' c j / σ.chartTriple x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.base_chart_properties.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [chartTriple, baseSectionEval, normalizedEval, e, zero_div]
  simp only [chartTriple, baseSectionEval, normalizedEval]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem map_chart_transition {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.coefficientSpace → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.IsChartTransition G' N' c w u u') :
    σ.IsChartTransition (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [IsChartTransition, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    chartHomogenization_map, homogenizedDerivative_map, chartTransitionOperator_map] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem congruence_of_fibrewise (hB : LinearDescent ev) {G' : σ.Γ → B[X][Y]} {N' : σ.coefficientSpace → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.baseChart).Monic)
    (h : ∀ o, σ.IsChartTransition (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.IsChartTransition G' N' c w u u' := by
  refine hB.dvd_of_monic hG fun o => ?_
  have := h o
  simpa only [IsChartTransition, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    chartHomogenization_map, homogenizedDerivative_map, chartTransitionOperator_map] using this

omit [∀ o, CharZero (k o)] in
private theorem map_bivariate_monomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (bivariateMonomial R n a).map (mapRingHom f) = bivariateMonomial S n a := by
  simp [bivariateMonomial]

theorem FibrewiseAtlas.exists_base_power_decomposition (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.IsGlobalNumerator ev ξ υ G 40 (u j)) ∧
      G σ.baseChart ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.baseChart 0) ^ 9 +
        u 1 * (N (σ.s σ.baseChart 0) ^ 8 * derivative (G σ.baseChart) ^ (4 * σ.chartDegree2))) := by
  obtain ⟨u, hu, hdvd⟩ := h.exists_global_numerators_of_fibrewise_solve hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.baseChart 0) ^ 9, N (σ.s σ.baseChart 0) ^ 8 * derivative (G σ.baseChart) ^ (4 * σ.chartDegree2)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).exists_base_power_decomposition
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).to_chart_system.base_chart_properties.2.2
      simp only [chartTriple, baseSectionEval, normalizedEval] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.baseChart)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.chartDegree2)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.baseChart 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.chartDegree2)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.baseChart 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.chartDegree2)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem FibrewiseAtlas.exists_core_with_equation_and_numerator (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev)
    (hN : ∀ s, TotalDegreeLE (σ.wt s * σ.chartDegree2 ^ 2) (N s)) (hinf : σ.infinityCoverCondition G N) :
    ∃ x : σ.ChartParameterIndex → B, Core x ∧ equation2 x = G ∧ baseNumerator x = N := by
  classical
  have hValNorm := fun c => h.monic3 hB c
  have hreg : ∀ s, σ.IsGlobalNumerator ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose defaultValue hCastAux3 using fun c s => h.exists_chart_transition_coeffs hB c (σ.hWeightPos10 s) (hreg s)
  let additionXNumerator : ∀ c s, BivariateCoeffIndex (σ.wt s * σ.chartDegree2 ^ 2) → B := fun c s =>
    if c = σ.baseChart then bivariateCoeff3 _ (N s) else defaultValue c s
  have hReadN : ∀ s, bivariateOfCoeffs2 (additionXNumerator σ.baseChart s) = N s := fun s => by
    simp only [additionXNumerator, ↓reduceIte]
    exact bivariate_of_coeffs_reconstruct (hN s)
  have hT : ∀ c s, σ.IsChartTransition G N c (σ.wt s) (N s) (bivariateOfCoeffs2 (additionXNumerator c s)) := by
    intro c s
    by_cases hc : c = σ.baseChart
    · rw [hc, hReadN]
      exact congruence_of_fibrewise hB (hValNorm _).1 fun o => ((h o).to_chart_system.numerator_relation_iff σ.baseChart _
        ((hN s).map _)).2 ((h o).to_chart_system.transition_base_eq _ _).symm
    · simp only [additionXNumerator, hc, ↓reduceIte]
      exact hCastAux3 c s
  have hRegAux : ∀ o c s, σ.baseSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.chartSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((bivariateOfCoeffs2 (additionXNumerator c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).to_chart_system.numerator_relation_iff c _ ((total_degree_le_bivariate_of_coeffs _).map _)).1 (map_chart_transition _ (hT c s))
  have hunit : ∀ c, ∃ A : BivariateCoeffIndex (σ.chartDegree2 + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.chartDegree2 + 1) -
      bivariateOfCoeffs2 (additionXNumerator c (σ.s c 0)) * bivariateOfCoeffs2 A := by
    intro c
    refine hB.exists_bounded_linear_congruence (hValNorm c).1 (LinearMap.mulLeft B (bivariateOfCoeffs2 (additionXNumerator c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((bivariateOfCoeffs2 (additionXNumerator c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := hRegAux o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.chartSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((bivariateOfCoeffs2 (additionXNumerator c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.sectionWeight c 0)
    have hCongr := congrArg (fun w => σ.baseSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.sectionWeight c 0)
    obtain ⟨V, hV, hAdmissible71⟩ := (h o).exists_derivative_power_congruence c
      (u := (bivariateOfCoeffs2 (additionXNumerator c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [chartTriple]
        rw [← hCongr, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using hAdmissible71
  have hirr : ∀ c, ∃ L : Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1) → BivariateCoeffIndex (4 * σ.chartDegree2) → B,
      IsCoefficientDual L fun a => weightedCurveOperator (G c) (derivative (G c)) (bivariateMonomial B σ.chartDegree2 a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := hValNorm c
    refine hB.exists_dual_of_fibre_independent hm hG'
      (fun a => (hG.weightedCurveOperator hG.derivative2 (total_degree_le_bivariate_monomial a)).mono ?_) fun o t ht => ?_
    · have := σ.eight_le_chartDegree
      omega
    · simp only [← weightedCurveOperator_map, map_bivariate_monomial, ← derivative_map] at ht
      exact ((h o).chart2 c).isPlaneModel.eq_zero_of_dvd_weighted_operator ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → BivariateCoeffIndex (4 * σ.chartDegree2 ^ 3) → B,
      IsCoefficientDual L fun _ => (N (σ.s c 0) * σ.homogenizedDerivative G N c) %ₘ G σ.baseChart := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := hValNorm σ.baseChart
    have h4 : ∀ j, TotalDegreeLE (4 * σ.chartDegree2 ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.sectionWeight] at this
    refine hB.exists_dual_of_fibre_independent hm hG'
      (fun _ => ((h4 0).mul (TotalDegreeLE.homogeneousEval4 (h4 0) (h4 1) (h4 2) (σ.chartDegree2 - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.chartDegree2 = m + 1 := ⟨σ.chartDegree2 - 1, by have := σ.eight_le_chartDegree; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).to_chart_system
      have h0 := hp.base_chart_properties.1.aeval_aeval_eq_zero_iff_dvd.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).chart2 c).derivative_section_ne_zero
        rw [← hp.derivative_numerator_eval c]
        simp only [baseSectionEval, normalizedEval, homogenizedDerivative_map, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1) → B,
      G σ.baseChart ∣ N (σ.s (σ.base b) j) ^ (4 * σ.chartDegree2 + 1) - ∑ b', σ.evalHomogenizedNumerator N (σ.base b')
        (3 * σ.chartDegree2 + 1) (bivariateOfCoeffs2 fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.homogenizedDerivative G N (σ.base b')) := by
    intro b j
    refine (hB.exists_simultaneous_linear_congruences (κ := Unit) (fun _ => (hValNorm σ.baseChart).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.chartDegree2 + 1))
      (fun _ (l : Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) => σ.evalHomogenizedNumerator N (σ.base l.1) (3 * σ.chartDegree2 + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.homogenizedDerivative G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, hAdmissible71⟩ := (h o).exists_base_chart_power_relation (σ.base b) j
      refine ⟨fun l => bivariateCoeff3 _ (A l.1) l.2, fun _ => ?_⟩
      have e := sum_chart_monomials_eq_sum_polynomials (d := 3 * σ.chartDegree2 + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.homogenizedDerivative (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => bivariateCoeff3 _ (A l.1) l.2
      simp only [bivariate_of_coeffs_reconstruct (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← chartHomogenization_map, ← homogenizedDerivative_map, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact hAdmissible71
    · have := hT' ()
      rwa [sum_chart_monomials_eq_sum_polynomials N (fun b' => N (σ.s (σ.base b') 0) * σ.homogenizedDerivative G N (σ.base b'))] at this
  have hbase : ∀ o, σ.PlaneChartConditions (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).to_chart_system
  have hDvdOne : G σ.baseChart ∣ N (σ.s σ.baseChart 1) - C X * N (σ.s σ.baseChart 0) := by
    refine hB.dvd_of_monic (hValNorm _).1 fun o => ?_
    apply (hbase o).base_chart_properties.1.aeval_aeval_eq_zero_iff_dvd.1
    have e := chart_ratio_mul_base_numerator (hbase o) σ.baseChart 1
    have hx := (hbase o).xEq
    simp only [chartX3, chartX] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have hDvdTwo : G σ.baseChart ∣ N (σ.s σ.baseChart 2) - Y * N (σ.s σ.baseChart 0) := by
    refine hB.dvd_of_monic (hValNorm _).1 fun o => ?_
    apply (hbase o).base_chart_properties.1.aeval_aeval_eq_zero_iff_dvd.1
    have e := chart_ratio_mul_base_numerator (hbase o) σ.baseChart 2
    have hy := (hbase o).yEq
    simp only [chartY3, chartY] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have hDvdAll : ∀ c, G σ.baseChart ∣ σ.evalHomogenizedNumerator N c σ.chartDegree2 (G c) := by
    intro c
    refine hB.dvd_of_monic (hValNorm _).1 fun o => ?_
    apply (hbase o).base_chart_properties.1.aeval_aeval_eq_zero_iff_dvd.1
    rw [← chartHomogenization_map, aeval_aeval_homogenized_substitution (chart_ratio_mul_base_numerator (hbase o) c 1) (chart_ratio_mul_base_numerator (hbase o) c 2)
      ((hValNorm c).2.2.1.map _)]
    have := ((h o).chart2 c).isPlaneModel.aeval_eq_zero
    simp only [chartX, chartY] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose irredWitness hL3 using hirr
  choose nonzeroWitness hLogN using hnz
  choose coverWitness2 hCountBound using hcov
  let x : σ.ChartParameterIndex → B := fun v => match v with
    | .eqn c q => bivariateCoeff3 σ.chartDegree2 (G c) q
    | .num c s q => additionXNumerator c s q
    | .unit c q => U c q
    | .cover b j b' q => coverWitness2 b j (b', q)
    | .irred c a q => irredWitness c a q
    | .nonzero c q => nonzeroWitness c () q
  have hE : equation2 x = G :=
    funext fun c => monic_bivariate_reconstruct (hValNorm c).2.1 (hValNorm c).2.2.1
  have hNEq : baseNumerator x = N := funext hReadN
  have hGEq : baseEquation x = G σ.baseChart := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, hNEq⟩
  · rw [hE]
    exact hL3 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, hNEq, hGEq]
    exact hLogN c
  · rw [hNEq, hGEq]
    exact hDvdOne
  · rw [hNEq, hGEq]
    exact hDvdTwo
  · rw [hE, hNEq, hGEq]
    exact hDvdAll c
  · rw [hE, hNEq]
    exact hT c s
  · rw [hE, hNEq, hGEq]
    exact hCountBound b j
  · rw [hE, hNEq]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, hasGraphSizeBound (k o) (K o)] [∀ o, CharZero (k o)] in
theorem FibrewiseAtlas.exists_coefficient_dual_of_fibrewise_li {x : σ.ChartParameterIndex → B} (h : σ.FibrewiseAtlas ev ξ υ (equation2 x) (baseNumerator x))
    (hB : LinearDescent ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.coefficientSpace} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.chartDegree2 ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.fibreSection ev ξ υ (equation2 x) o w (baseNumerator x (f a))) :
    ∃ L : α → BivariateCoeffIndex d → B, IsNumeratorRemainderDual x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.monic3 hB σ.baseChart
  refine hB.exists_dual_of_fibre_independent hm hd' (fun a => (totalDegreeLE_coordinateNumerator x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).to_chart_system.base_chart_properties
  have key := (hp.1.weightedQuotient_eq_iff_dvd hp.2.1 σ.chartDegree2 w
    (∑ a, t a • (baseNumerator x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [weightedQuotient_sum] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [fibreSection, baseSectionEval, normalizedEval] using key

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
