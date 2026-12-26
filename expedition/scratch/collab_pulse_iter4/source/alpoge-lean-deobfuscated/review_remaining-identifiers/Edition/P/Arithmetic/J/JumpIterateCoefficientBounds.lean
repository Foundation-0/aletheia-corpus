/- Reading edition
Combines growth-function inequalities for iterated jumps to bound sizes of coefficients of
univariate and bivariate polynomials by the sixth jump iterate, supporting bounds for
reduced basis families.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.I.IntegralityOfSelectiveStackElements
public import P.Arithmetic.C.ChartFrameDataSizeBounds
public import P.Arithmetic.R.ResultantDenominatorsWithBoundedSize

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

private theorem le_jump_six_of_le_iterate (hG : Good G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ jump2^[k] G ((jump2^[5] G)^[1] b)) :
    x ≤ jump2^[6] G b :=
  hG.le_next_jump_of_billion_iterates (by norm_num) (hG.le_succ_iterate_of_le_jump_level hk hx)

private theorem bivariateCoeffs_size_le_jump_six {R : Type} [CommRing R] (ν : RingSize2 R) (hG : Good G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.doubleCoverPoly.size q ≤ jump2^[k] G ((jump2^[5] G)^[1] b)) : ∀ z ∈ coeffRange q, ν.size z ≤ jump2^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.le_next_jump_of_billion_iterates (by norm_num) (ν.size_coeff_le_iterate (hG.jump_iterate_step_bounded 5) (hG.le_succ_iterate_of_le_jump_level hk hq) i)

private theorem bivariateCoeffSet_size_le_jump_six {R : Type} [CommRing R] (ν : RingSize2 R) (hG : Good G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.bivariatePolySize.size q ≤ jump2^[k] G ((jump2^[5] G)^[1] b)) :
    ∀ z ∈ bivariateCoeffSet q, ν.size z ≤ jump2^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.le_next_jump_of_billion_iterates (by norm_num)
    (ν.size_coeff_le_iterate (hG.jump_iterate_step_bounded 5) (ν.doubleCoverPoly.size_coeff_le_iterate (hG.jump_iterate_step_bounded 5) (hG.le_succ_iterate_of_le_jump_level hk hq) j) i)

theorem ReducedBasisFamily.PolynomialSizeBound.exists_selective_stack_data (hG : Good G) (hs : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Ω} (hV : V.PolynomialSizeBound b) {t : ChartBranchData s V.coefficientRing}
    (ht : ∀ o, (V.C o).CompatibleBranchData (V.f o) (t.filtrationRingMap (V.value2 o)))
    (hU : ∀ o, (scaledHeightSize (V.X o).F (V.J o)).size (V.value2 o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : RationalEquationData V.coefficientRing, ∀ o, (P.filtrationRingMap (V.value2 o)).Valid2 (t.filtrationRingMap (V.value2 o)) A B s.coverExponent ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value2 o t.U) ≤ 1 →
        ∀ z ∈ (P.filtrationRingMap (V.value2 o)).selectiveStack (t.filtrationRingMap (V.value2 o)) A s.coverExponent, FinitePlace.mk l z ≤ 1) ∧
      (P.filtrationRingMap (V.value2 o)).PolynomialSizeBound (trivialSize _) (jump2^[6] G b) ∧
      ∀ z ∈ (P.filtrationRingMap (V.value2 o)).selectiveStack (t.filtrationRingMap (V.value2 o)) A s.coverExponent,
        (scaledHeightSize (V.X o).F (V.J o)).size z ≤ jump2^[6] G b := by
  have key : ∀ o, MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) ((V.C o).normalizedConstantCoeff2 A B) ∧
      IsCoprime ((V.C o).normalizedConstantCoeff2 A B) ((V.C o).additional_joint_input_proof A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).selected_pair_has_good_reduction (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).closure2), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.exists_uniform_pair_arithmetic_data A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, hWSpec⟩ := heightControlledRing.exists_mulCoeffOne_companion P.n fun o => (hP o).nonzero.ne_zero_of_ne_zero
  let P' : RationalEquationData V.coefficientRing := { P with poly8 := w, degree12 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).IsCoverCertificate A B (P'.filtrationRingMap (V.value2 o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).hCoeffDvd2⟩
  have hb : b ≤ (jump2^[5] G)^[1] b := (hG.jump_iterate_step_bounded 5).le_growth_iterate 1 b
  have hs' : s.PolynomialSizeBound ((jump2^[5] G)^[1] b) := hs.mono hb
  have hOrbit : ∀ o, (V.C o).ChartExpressionBounds (V.J o) ((jump2^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact BoundedDatumFamily.PolynomialSizeBound.chart_frame_bounds_of_family hG hs hd hV.towerData3 o
  have hn : ∀ o, (scaledHeightSize (V.X o).F (V.J o)).doubleCoverPoly.size (P'.filtrationRingMap (V.value2 o)).n ≤ jump2^[6] G b := fun o =>
    le_jump_six_of_le_iterate hG (k := 1) (by norm_num) (ChartFrameData.ChartExpressionBounds.size_n_le_jump hG hs' (hOrbit o) (hcan o))
  have hnd : P.n.natDegree ≤ jump2^[6] G b := heightControlledRing.values_jointly_detect_zero.natDegree_le2 fun o =>
    ((scaledHeightSize (V.X o).F (V.J o)).natDegree_le_polySize _).trans (hn o)
  refine ⟨P', fun o => ⟨ChartFrameData.IsCoverCertificate.valid_of_compatible_branch_data (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).levelLattice l hl i.1.1 := fun i => by
      rw [← (V.C o).local_lattice_eq_unit_sublattice (V.admissible o) hl hT]
      exact FrameSystem.mem_unit_sublattice_iff.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).IsCoverCertificate ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.filtrationRingMap (V.value2 o)) := by
      rw [hp]
      exact hcan o
    have hle := ChartFrameData.IsCoverCertificate.finite_place_le_one (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := scaledHeightSize (V.X o).F (V.J o)
    refine ⟨(trivialSize_bivariate_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_num_le_jump_two hG (hOrbit o) (hcan o))),
      (trivialSize_bivariate_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_den_le_jump_two hG (hOrbit o) (hcan o))),
      (trivialSize_bivariate_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_aux_le_jump_two hG hs' (hOrbit o) (hcan o))),
      (trivialSize_bivariate_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.auxiliary_poly_size_le hG hs' (hOrbit o) (hcan o))),
      (trivialSize_poly_le ν _).trans (hn o), ?_, hnd,
      (trivialSize_poly_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.normalized_poly_size_le hG hs' (hOrbit o) (hcan o) (key o).1.monic3)),
      (trivialSize_bivariate_le ν _).trans
        (le_jump_six_of_le_iterate hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_chi_le_jump_three hG hs' (hOrbit o) (hcan o))),
      trivialSize_le _⟩
    rw [trivialSize_poly_eq_natDegree]
    exact natDegree_map_le.trans (hWSpec.trans hnd)
  · set ν := scaledHeightSize (V.X o).F (V.J o)
    simp only [RationalEquationData.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.le_iterated_jump_of_le 6 (hU o)
    · rw [(ht o).equation2 A] at hz
      exact bivariateCoeffSet_size_le_jump_six ν hG (k := 0) (by norm_num) (hG.le_iterated_jump_of_le 0 ((hOrbit o).equation2 A)) z hz
    · exact bivariateCoeffSet_size_le_jump_six ν hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_num_le_jump_two hG (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffSet_size_le_jump_six ν hG (by norm_num) (ChartFrameData.ChartExpressionBounds.size_den_le_jump_two hG (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffSet_size_le_jump_six ν hG (by norm_num)
        (ChartFrameData.ChartExpressionBounds.size_aux_le_jump_two hG hs' (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffSet_size_le_jump_six ν hG (by norm_num)
        (ChartFrameData.ChartExpressionBounds.auxiliary_poly_size_le hG hs' (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffs_size_le_jump_six ν hG (k := 1) (by norm_num) (ChartFrameData.ChartExpressionBounds.size_n_le_jump hG hs' (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffs_size_le_jump_six ν hG (by norm_num)
        (ChartFrameData.ChartExpressionBounds.normalized_poly_size_le hG hs' (hOrbit o) (hcan o) (key o).1.monic3) z hz
    · exact bivariateCoeffs_size_le_jump_six ν hG (by norm_num)
        (ChartFrameData.ChartExpressionBounds.size_constCoeff_pow_le_jump_four hG hs' (hOrbit o) (hcan o)) z hz
    · exact bivariateCoeffSet_size_le_jump_six ν hG (by norm_num) (ChartFrameData.ChartExpressionBounds.numerator_mod_equation_size_le hG hs' (hOrbit o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end ArithmeticCore.FrobeniusProjectiveFiltration
