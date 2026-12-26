/- Reading edition
Lifts chart conditions and good reduction from specialized data, obtaining separating
plane equations with integral coefficients, compatible reductions and power basis frames.
-/

module
public import P.Arithmetic.P.PolynomialIntegralityAndFrameDescent
public import P.Arithmetic.L.LiftingSeparatingResidueParameters
public import P.Arithmetic.D.DivisorSpecializationAndReduction
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem aeval_aeval_map_algebra_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem algebra_map_aeval_aeval {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem degree_x_pow_sub_monic_lt {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem reduce_eval_linear_form {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    evalLinearForm e la ∈ R.W ∧ R.residueMap8 (evalLinearForm e la) = evalLinearForm (fun a => R.residueMap8 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.residueMap8 (m : L) = m := fun m => by
    have h := R.reduce_coe (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold evalLinearForm
  rw [R.reduce_sum2 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.reduce_mul3 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] {sp : Place2 k L → Place2 residueField6 boundedField} {A : Divisor3 k L} {s : Fin 3 → L}

theorem preservesStageValues.attains_divisor_bound_of_reduction (hStage12 : R.preservesStageValues sp) {f : L} (hf : f ∈ riemannRochSpace A) {P : Place2 k L}
    (hP : AttainsDivisorBound (A.mapDomain sp) (R.residueMap8 f) (sp P)) : AttainsDivisorBound A f P := by
  have h0 : R.residueMap8 f ≠ 0 := hP.ne_zero_of_ne_zero
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (nonvanishing_iff_order_eq hfNe).2 (hStage12.order_eq_of_reduced_order_eq hf h0 ((nonvanishing_iff_order_eq h0).1 hP))

theorem preservesStageValues.chart_and_frame_of_reduced_chart (hStage12 : R.preservesStageValues sp) (hs : ∀ i, s i ∈ riemannRochSpace A)
    (hW : ∀ i, s i ∈ R.W) (hc : BasePointFreeGeneratingTriple (A.mapDomain sp) fun i => R.residueMap8 (s i)) :
    BasePointFreeGeneratingTriple A s ∧ chartY s ∈ R.W ∧ R.residueMap8 (chartX s) = chartX (fun i => R.residueMap8 (s i)) ∧
      R.residueMap8 (chartY s) = chartY (fun i => R.residueMap8 (s i)) ∧
      R.IsFrame2 (chartX s) fun j : Fin (finrank k⟮chartX s⟯ L) => chartY s ^ (j : ℕ) := by
  have hc0 := hc.ne_zero_of_ne_zero
  have h0 : R.valuation4 (s 0) = 1 := R.reduce_ne_zero_iff_valuation_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.div_mem_and_reduce_div (hW 1) h0
  obtain ⟨hChartX, hyr⟩ := R.div_mem_and_reduce_div (hW 2) h0
  have hMapX : R.residueMap8 (chartX s) = chartX fun i => R.residueMap8 (s i) := hxr
  have hxWAux : chartX s ∈ R.W := hxW
  have hyW : chartY s ∈ R.W := hChartX
  have hMapY2 : R.residueMap8 (chartY s) = chartY fun i => R.residueMap8 (s i) := hyr
  have hsNe : ∀ i, R.residueMap8 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have hPointCases : ∀ P, AttainsDivisorBound A (s 0) P ∨ AttainsDivisorBound A (s 1) P := fun P =>
    (hc.free (sp P)).imp (hStage12.attains_divisor_bound_of_reduction (hs 0)) (hStage12.attains_divisor_bound_of_reduction (hs 1))
  have hTransc : Transcendental residueField6 (R.residueMap8 (chartX s)) := hMapX ▸ hc.transcendental
  have hGoodChart : R.IsGoodReductionParameter (chartX s) := by
    refine ⟨hxWAux, hTransc, ?_⟩
    have h1 := hc.finrank_eq_degree
    have h2 : ((principalDivisorOfFunction k (s 1 / s 0))⁻).degree = finrank k⟮chartX s⟯ L :=
      degree_pole_divisor_eq_finrank (transcendental_of_residue_transcendental hTransc)
    rw [pole_divisor_ratio_of_no_common_zero (hs 0) (hs 1) (hsNe 0 hc0.1) (hsNe 1 hc0.2) hPointCases, map_add, degree_principal_divisor, zero_add] at h2
    rw [degree_map_domain2, ← hMapX] at h1
    exact_mod_cast h1.trans h2
  have hfr := hGoodChart.power_frame_of_adjoin_eq_top hyW (by rw [hMapX, hMapY2]; exact hc.heightBound22)
  refine ⟨⟨hs, hPointCases, transcendental_of_residue_transcendental hTransc, ?_⟩, hyW, hMapX, hMapY2, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮chartX s⟯ (Set.range fun j : Fin (finrank k⟮chartX s⟯ L) =>
      chartY s ^ (j : ℕ)) := by
    rw [hfr.span_eq_top3]
    trivial
  have hle : k⟮chartX s⟯ ≤ adjoin k {chartX s, chartY s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem preservesStageValues.lift_separating_plane_chart [CharZero k] (hStage12 : R.preservesStageValues sp)
    (hs : ∀ i, s i ∈ riemannRochSpace A) (hW : ∀ i, s i ∈ R.W) {minPoly3 : residueField6[X][Y]}
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (s i)) minPoly3) :
    ∃ G : R.baseValuationSubring[X][Y], IsSeparatingPlaneChart A s (G.map (mapRingHom (algebraMap R.baseValuationSubring k))) ∧
      G.map (mapRingHom R.baseMap9) = minPoly3 ∧ R.IsSeparatingReduction (chartX s) ∧
      R.valuation4 (aevalAeval (chartX s) (chartY s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, hChartX, hxr, hyr, hfr⟩ := hStage12.chart_and_frame_of_reduced_chart hs hW hc.toBasePointFreeGeneratingTriple
  have hIndexWeightEq : (minPoly3.natDegree : ℤ) = A.degree := by rw [hc.natDegree_eq3, degree_map_domain2]
  have hpos := hc.isPlaneModel.nat_degree_pos
  obtain ⟨hPlace, hParamSpec⟩ := hch.exists_chart_model (by rw [← hIndexWeightEq, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : hPlace.natDegree = finrank k⟮chartX s⟯ L := hParamSpec.isPlaneModel.natDegree_eq
  have hMonic74 : hPlace.Monic := hParamSpec.isPlaneModel.monic
  rw [← hn] at hfr
  have hq := degree_x_pow_sub_monic_lt hMonic74
  have hqW : aevalAeval (chartX s) (chartY s) (X ^ hPlace.natDegree - hPlace) ∈ R.W := by
    rw [map_sub, hParamSpec.isPlaneModel.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem hChartX _
  have hqc := (hfr.aeval_aeval_mem_iff_coeff_mem hq).1 hqW
  have hc0 : ∀ j i, (hPlace.coeff j).coeff i ∈ R.baseValuationSubring := fun j i => by
    have h : hPlace = X ^ hPlace.natDegree - (X ^ hPlace.natDegree - hPlace) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := exists_bivariate_over_base_valuation hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.baseValuationSubring k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have hGMonic : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ hMonic74)
  have hGDeg : G.natDegree = hPlace.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have hAevalEq : aevalAeval (chartX s) (chartY s) G = aevalAeval (chartX s) (chartY s) hPlace := by
    rw [← hG, aeval_aeval_map_algebra_map]
  have hxW := hfr.regular4.mem
  have hres := R.aevalAeval_mem_and_reduce hxW hChartX G
  have hMapEq65 : G.map (mapRingHom R.baseMap9) = minPoly3 := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.isPlaneModel.monic (hGMonic.map _) ?_ ?_
    · rw [← hc.isPlaneModel.aeval_aeval_eq_zero_iff_dvd, ← hxr, ← hyr, ← hres.2, hAevalEq, hParamSpec.isPlaneModel.aeval_eq_zero]
      simp
    · rw [hGMonic.natDegree_map, hGDeg, hn, hc.isPlaneModel.natDegree_eq, ← hxr, hfr.regular4.finrank_eq]
  refine ⟨G, hG ▸ hParamSpec, hMapEq65, hfr.regular4.isSeparatingReduction_of_good hParamSpec.is_separating_parameter2 (hxr ▸ hc.is_separating_parameter2), ?_⟩
  refine R.reduce_ne_zero_iff_valuation_eq_one.1 ?_
  rw [(R.aevalAeval_mem_and_reduce hxW hChartX (derivative G)).2, ← derivative_map, hMapEq65, hxr, hyr]
  exact hc.isPlaneModel.derivative_ne_zero_iff_separating.2 hc.is_separating_parameter2

theorem preservesStageValues.good_reduction_of_specialization (hStage12 : R.preservesStageValues sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.baseValuationSubring[X][Y]} (hG : IsSeparatingPlaneChart A s (G.map (mapRingHom (algebraMap R.baseValuationSubring k))))
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (s i)) (G.map (mapRingHom R.baseMap9))) {P : Place2 k L}
    (hP : IsRegularChartAt (chartX fun i => R.residueMap8 (s i)) (chartY fun i => R.residueMap8 (s i))
      (G.map (mapRingHom R.baseMap9)) (sp P)) :
    IsRegularChartAt (chartX s) (chartY s) (G.map (mapRingHom (algebraMap R.baseValuationSubring k))) P := by
  have hc0 := hc.ne_zero_of_ne_zero
  have h0 : R.valuation4 (s 0) = 1 := R.reduce_ne_zero_iff_valuation_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.div_mem_and_reduce_div (hW 1) h0
  obtain ⟨hChartX, hyr⟩ := R.div_mem_and_reduce_div (hW 2) h0
  have hxWAux : chartX s ∈ R.W := hxW
  have hyW : chartY s ∈ R.W := hChartX
  have hMapX : R.residueMap8 (chartX s) = chartX fun i => R.residueMap8 (s i) := hxr
  have hMapY2 : R.residueMap8 (chartY s) = chartY fun i => R.residueMap8 (s i) := hyr
  have hMappedDegree : (G.map (mapRingHom R.baseMap9)).natDegree =
      (G.map (mapRingHom (algebraMap R.baseValuationSubring k))).natDegree := by
    have h1 := hc.natDegree_eq3
    rw [degree_map_domain2] at h1
    exact_mod_cast h1.trans hG.natDegree_eq3.symm
  have hResultant := R.aevalAeval_mem_and_reduce hxWAux hyW (derivative G)
  have hres : R.residueMap8 (scaledPlaneDerivative s (G.map (mapRingHom (algebraMap R.baseValuationSubring k)))) =
      scaledPlaneDerivative (fun i => R.residueMap8 (s i)) (G.map (mapRingHom R.baseMap9)) := by
    unfold scaledPlaneDerivative
    rw [derivative_map, aeval_aeval_map_algebra_map, R.reduce_mul3 (pow_mem (hW 0) _) hResultant.1, R.reduce_pow2,
      hResultant.2, derivative_map, hMappedDegree, hMapX, hMapY2]
  rw [← hG.nonvanishing_iff_good_reduction]
  rw [← hc.nonvanishing_iff_good_reduction] at hP
  refine hStage12.attains_divisor_bound_of_reduction hG.derivative_section_mem_riemann_roch ?_
  rw [hres, Finsupp.mapDomain_smul, ← hMappedDegree]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem preservesStageValues.lift_separating_chart_over_base [CharZero k] (hStage12 : R.preservesStageValues sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ riemannRochSpace A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {minPoly3 : residueField6[X][Y]}
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (algebraMap K L (s i))) minPoly3) :
    ∃ G : F[X][Y], IsSeparatingPlaneChart A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.reduceBase (algebraMap F k ((G.coeff j).coeff i)) = (minPoly3.coeff j).coeff i) ∧
      (R.IsFrame2 (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.IsSeparatingReduction (algebraMap K L (s 1 / s 0)) ∧
      R.valuation4 (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, hMapEq65, hprim, hGEval⟩ := hStage12.lift_separating_plane_chart hs hW hc
  obtain ⟨-, hChartX, -, -, hfr⟩ := hStage12.chart_and_frame_of_reduced_chart hs hW hc.toBasePointFreeGeneratingTriple
  obtain ⟨gReduced, hGReduced⟩ : ∃ gReduced, G.map (mapRingHom (algebraMap R.baseValuationSubring k)) = gReduced := ⟨_, rfl⟩
  rw [hGReduced] at hG
  have hx : algebraMap K L (s 1 / s 0) = chartX fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = chartY fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hMonic74 : gReduced.Monic := hG.isPlaneModel.monic
  have hRelationL : IsPlaneModel (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) gReduced := by
    rw [hx, hy]
    exact hG.isPlaneModel
  have hIndepPowers : R.IsFrame2 (algebraMap K L (s 1 / s 0))
      fun j : Fin gReduced.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.isPlaneModel.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := hIndepPowers.exists_bivariate_descent_of_pushout F (degree_x_pow_sub_monic_lt hMonic74)
    (f := (s 2 / s 0) ^ gReduced.natDegree)
    (by rw [map_sub, hRelationL.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ gReduced.natDegree - q₀).map (mapRingHom (algebraMap F k)) = gReduced := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have hIndexWeightEq : (X ^ gReduced.natDegree - q₀).natDegree = gReduced.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have hCoeffMap : ∀ j i, algebraMap F k (((X ^ gReduced.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans hGReduced.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ gReduced.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ hChartX, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, hCoeffMap]
    exact ((G.coeff j).coeff i).2
  · rw [hCoeffMap, reduceBase_coe, ← hMapEq65]
    simp only [coeff_map, coe_mapRingHom]
  · rw [hIndexWeightEq]
    exact hIndepPowers
  · rw [algebra_map_aeval_aeval, hx, hy, ← aeval_aeval_map_algebra_map (B := k), ← derivative_map, hG₀, ← hGReduced,
      derivative_map, aeval_aeval_map_algebra_map]
    exact hGEval

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
