/- Reading edition
Combines degree estimates for chart equations, line restrictions and auxiliary numerators
with polynomial divisibility identities to construct uniformly bounded chart branch data.
-/

module
public import P.Arithmetic.R.ResultantDenominatorsWithBoundedSize
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.R.ReducedFamilyBranchDataWithUnits

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : Good G) (hb : s.PolynomialSizeBound (G^[0] b)) (t : ChartBranchData s R)
include hG hb

private theorem equation_trivial_size_le (c : s.σ.Γ) : (trivialSize R).bivariatePolySize.size (t.equation2 c) ≤ G^[8] b :=
  (trivialSize R).monic_bivariate_of_coeffs_size_le hG (hb.model.plane_degree_le_iterate hG) fun _ => trivialSize_le _

private theorem line_restriction_trivial_size_le (η : s.LineIndex) : (trivialSize R).doubleCoverPoly.size (t.linePolynomial2 η) ≤ G^[1] b :=
  (trivialSize_poly_eq_natDegree _).trans_le ((t.restrict_to_line_monic_of_degree η).2.trans (hb.lineDegree_le_iterate hG η))

private theorem derivative_pow_trivial_size_le (c : s.σ.Γ) :
    (trivialSize R).bivariatePolySize.size (derivative (t.equation2 c) ^ s.σ.chartDegree2) ≤ G^[13] b :=
  (trivialSize R).bivariatePolySize.twice_pow_le hG ((trivialSize R).doubleCoverPoly.size_derivative_le_iterate hG (equation_trivial_size_le hG hb t c))
    (hG.up (hb.model.plane_degree_le_iterate hG) (by norm_num))

private theorem auxiliary_numerator_trivial_size_le (η : s.LineIndex) : (trivialSize R).bivariatePolySize.size (t.auxiliaryNumerator2 η) ≤ G^[13] b := by
  rcases η with c | v
  · exact derivative_pow_trivial_size_le hG hb t c
  · have hc : (trivialSize R).doubleCoverPoly.size (t.coordPoly3 (.inr v)) ≤ G^[3] b :=
      (trivialSize R).doubleCoverPoly.val_prod_le_add hG ((trivialSize R).polySize_C_le_iterate hG (trivialSize_le _))
        ((trivialSize R).doubleCoverPoly.scheme_sub_le_sum_pair hG (line_restriction_trivial_size_le hG hb t _) ((trivialSize R).polySize_C_le_iterate hG (trivialSize_le _)))
    have hSizeLe : (trivialSize R).doubleCoverPoly.size (markedSetPolynomial t.branchDiffRatio v) ≤ G^[5] b :=
      (trivialSize R).indexed_polynomial_size_le hG (hG.natCard_fin_le_iterate hb.branch.values) (fun _ => trivialSize_le _) v
    exact hG.up ((trivialSize R).doubleCoverPoly.polySize_C_le_iterate hG ((trivialSize R).bounded_comp hG hSizeLe (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace BoundedDatumFamily

private theorem exists_bounded_derivative_multiplier (hG : Good G) (hb : s.PolynomialSizeBound b) (V : BoundedDatumFamily s d Ω)
    (t : ChartBranchData s V.coefficientRing) (hMapEq66 : ∀ c o, (t.equation2 c).map (mapRingHom (V.value2 o)) = (V.C o).G c)
    (hπ : ∀ o, (BranchSetup.branchPolynomial t.branch).map (V.value2 o) = (V.C o).π)
    (hBranch10 : BranchSetup.BranchParameterConditions t.branch t.core) (η : s.LineIndex) :
    ∃ (U : V.coefficientRing[X][Y]) (D : V.coefficientRing[X]), (∀ o, D.map (V.value2 o) ≠ 0) ∧ t.equation2 (s.lineChart η) ∣
      U * (derivative (t.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (t.linePolynomial2 η))) -
        Polynomial.C (D.comp (t.coordPoly3 η)) ∧
      (trivialSize _).bivariatePolySize.size U ≤ (jump2 G)^[64] b ∧ D.natDegree ≤ (jump2 G)^[64] b := by
  have hH : Good (jump2 G) := hG.jump_iterate_step_bounded 1
  have hSizeBound44 : s.PolynomialSizeBound ((jump2 G)^[0] b) := hb
  have hρ : t.lineScale η * t.inverseOffset η = 1 := by
    rcases η with c | v
    · simp [ChartBranchData.lineScale, ChartBranchData.inverseOffset]
    · exact hBranch10.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.chartDegree2 := lt_of_lt_of_le (by norm_num) s.σ.eight_le_chartDegree
  have hAevalEta : ∀ o, aevalAeval ((V.C o).chartX3 (s.lineChart η)) ((V.C o).chartY3 (s.lineChart η))
      ((derivative (t.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (t.linePolynomial2 η))).map
        (mapRingHom (V.value2 o))) ≠ 0 := fun o => by
    have hP := ((V.C o).localCharts (s.lineChart η)).ne_zero_of_ne_zero.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hMapEq66, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [ChartBranchData.linePolynomial2]
    · have hPiMap : (t.linePolynomial2 (.inr v)).map (V.value2 o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, hPiMap]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).shifted_weierstrass_x_transcendental s.σ.baseChart) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (trivialSize _).bivariatePolySize.size
      (derivative (t.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (t.linePolynomial2 η))) ≤ (jump2 G)^[14] b :=
    (trivialSize _).bivariatePolySize.val_prod_le_add hH (derivative_pow_trivial_size_le hH hSizeBound44 t _)
      (hH.up ((trivialSize _).doubleCoverPoly.polySize_C_le_iterate hH ((trivialSize _).size_derivative_le_iterate hH (line_restriction_trivial_size_le hH hSizeBound44 t η)))
        (by norm_num))
  obtain ⟨U, D, hU, hDDegree, hdvd, hD⟩ := (trivialSize _).exists_coordinate_denominator2 hH (c := t.lineOffset η) hn (s.line_degree_pos η)
    (t.equation_monic_of_degree _) (t.restrict_to_line_monic_of_degree η) hρ (hH.up (hSizeBound44.model.plane_degree_le_iterate hH) (by norm_num))
    (hH.up (hSizeBound44.lineDegree_le_iterate hH η) (by norm_num)) (hH.up (equation_trivial_size_le hH hSizeBound44 t _) (by norm_num)) hE
    (hH.up (line_restriction_trivial_size_le hH hSizeBound44 t η) (by norm_num)) (trivialSize_le _) (trivialSize_le _) (trivialSize_le _)
  exact ⟨U, D, fun o => hD _ _ (V.value2 o) _ _ (by rw [hMapEq66]; exact ((V.C o).localCharts _).plane_model) (hAevalEta o), hdvd,
    hU, (trivialSize_poly_eq_natDegree D).symm.trans_le hDDegree⟩

end BoundedDatumFamily

theorem ReducedBasisFamily.exists_bounded_chart_branch_data (hG : Good G) (hs : s.Admissible5) (hb : s.PolynomialSizeBound b)
    (V : ReducedBasisFamily hT s d Ω) {U invU q scale33 : V.coefficientRing} (hU : U * invU = 1) (hq : q * scale33 = 1) :
    ∃ t : ChartBranchData s V.coefficientRing, t.U = U ∧ t.invU = invU ∧ t.q = q ∧ t.scale33 = scale33 ∧
      (∀ o, (V.C o).CompatibleBranchData (V.f o) (t.filtrationRingMap (V.value2 o))) ∧
      ∀ o, (t.filtrationRingMap (V.value2 o)).PolynomialSizeBound (trivialSize _) (jump2^[2] G b) := by
  classical
  have hH : Good (jump2 G) := hG.jump_iterate_step_bounded 1
  have hSizeBound44 : s.PolynomialSizeBound ((jump2 G)^[0] b) := hb
  obtain ⟨x, y, hGaloisLift, w, W, hKey, hSecondAux, hLAux, hMapEq66, hπ, hSignBit, hw0, hFrame, hValid, hOutsideRange⟩ := V.exists_common_chart_branch_parameters hs
  let t₀ : ChartBranchData s V.coefficientRing := ⟨x, y, hGaloisLift, U, invU, q, scale33, 0, 0, 0, 0⟩
  choose Uc D hD hUc hEta8 hDs using BoundedDatumFamily.exists_bounded_derivative_multiplier hG hb V.toBoundedDatumFamily t₀ hMapEq66 hπ hSecondAux
  choose l hl hln using fun η => heightControlledRing.exists_mulCoeffOne_companion (D η) (hD η)
  have key : ∀ η, t₀.equation2 (s.lineChart η) ∣
      (Polynomial.C (Polynomial.C (t₀.lineScale η)) * t₀.auxiliaryNumerator2 η * Uc η) *
        (derivative (t₀.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * Polynomial.C (derivative (t₀.linePolynomial2 η))) -
      Polynomial.C (Polynomial.C (t₀.lineScale η)) * t₀.auxiliaryNumerator2 η * Polynomial.C ((D η).comp (t₀.coordPoly3 η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.lineScale η)) * t₀.auxiliaryNumerator2 η)
    convert this using 1
    ring
  let t : ChartBranchData s V.coefficientRing := ⟨x, y, hGaloisLift, U, invU, q, scale33,
    fun η => Polynomial.C (Polynomial.C (t₀.lineScale η)) * t₀.auxiliaryNumerator2 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have hDataValid : t.Valid2 := ⟨hKey, hSecondAux, hLAux, hU, hq, hl, key⟩
  have hSizeBound : ∀ η, (trivialSize V.coefficientRing).bivariatePolySize.size (t.numer3 η) ≤ (jump2 G)^[66] b := fun η =>
    (trivialSize _).bivariatePolySize.val_prod_le_add hH
      ((trivialSize _).bivariatePolySize.val_prod_le_add hH ((trivialSize _).doubleCoverPoly.polySize_C_le_iterate hH ((trivialSize _).polySize_C_le_iterate hH (trivialSize_le _)))
        (hH.up (auxiliary_numerator_trivial_size_le hH hSizeBound44 t₀ η) (by norm_num)))
      (hH.up (hEta8 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (jump2 G)^[66] b → n ≤ jump2^[2] G b := fun h => hG.le_next_jump_of_billion_iterates (k := 1) (by norm_num) h
  have hDegBound : ∀ η, (D η).natDegree ≤ (jump2 G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨hDataValid.map (V.value2 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => trivialSize_le _, fun _ => trivialSize_le _,
      fun _ _ _ => trivialSize_le _, trivialSize_le _, trivialSize_le _, trivialSize_le _, trivialSize_le _,
      fun η => hj ((trivialSize_bivariate_map_le (trivialSize V.coefficientRing) _ _).trans (hSizeBound η)),
      fun η => hj ((trivialSize_poly_map_le (trivialSize V.coefficientRing) _ _).trans ((trivialSize_poly_eq_natDegree _).trans_le (hDegBound η))),
      fun η => hj ((trivialSize_poly_map_le (trivialSize V.coefficientRing) _ _).trans
        ((trivialSize_poly_eq_natDegree _).trans_le ((hln η).trans (hDegBound η)))),
      fun η => hj (hDegBound η)⟩⟩
  · exact (ChartBranchData.equation_map _ _ c).trans (hMapEq66 c o)
  · exact (BranchSetup.branchPolynomial_map _ _).trans (hπ o)
  · exact funext fun i => hSignBit o i
  · have h := hOutsideRange o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.basisWeight, hFrame] at h
    rw [ChartBranchData.coordinate_numerator_map]
    exact h
  · have h := hOutsideRange o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.remove_basic_tensor.ne c' j l hl
    rw [s.σ.sectionWeight, hValid] at h
    rw [ChartBranchData.coordinate_numerator_map]
    exact h

end ArithmeticCore.FrobeniusProjectiveFiltration
