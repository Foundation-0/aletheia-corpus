/- Reading edition
Homogenizes polynomial coefficients to prescribed weighted degrees, proves
dehomogenization recovers suitably bounded inputs and establishes compatibility with
coefficient maps and house bounds.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.D.DehomogenizationOfBinaryForms
import P.Arithmetic.F.FactorizationDetectionMatrices
import P.Arithmetic.B.BivariateHouseNormEstimates

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial

theorem RectangleRepresentation.coeff_degree_eq_one {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace LevelPolynomial
variable {R : Type} [CommRing R]

def tripleForm (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def homogenizedFrame (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (tripleForm (a * (N - i)) (H.coeff i))

theorem coeff_homogenize_frame (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (homogenizedFrame a N H).coeff i = if i ≤ N then tripleForm (a * (N - i)) (H.coeff i) else 0 := by
  simp only [homogenizedFrame, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem is_homogeneous_homogenize3 (d : ℕ) (c : R[X]) : (tripleForm d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.degree_fin_two]; simp at hj ⊢; omega

theorem coeff_homogenize_eq_zero_or_coeff (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (tripleForm d c).coeff m = 0 ∨ (tripleForm d c).coeff m = c.coeff (m 1) := by
  have h : (tripleForm d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [tripleForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem aeval_one_X_monomial2 (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem aeval_one_X_homogenize {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (tripleForm d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (tripleForm d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [tripleForm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_one_X_monomial2]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem homogenized_coeff_isHomogeneous (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((homogenizedFrame a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [coeff_homogenize_frame]
  split_ifs
  · exact is_homogeneous_homogenize3 _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem homogenized_coeff_zero_or_eq (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((homogenizedFrame a N H).coeff i).coeff m = 0 ∨ ((homogenizedFrame a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [coeff_homogenize_frame]
  split_ifs
  · exact coeff_homogenize_eq_zero_or_coeff _ _ _
  · exact Or.inl (by simp)

theorem homogenized_natDegree_le (a N : ℕ) (H : R[X][X]) : (homogenizedFrame a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_homogenize_frame, ite_eq_right (by omega)]

theorem dehomogenize_homogenized {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.dehomogenizeCoefficients (homogenizedFrame a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.dehomogenizeCoefficients, Polynomial.coeff_map, coeff_homogenize_frame]
  split_ifs with hi
  · exact aeval_one_X_homogenize (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem map_homogenize4 {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (tripleForm d c) = tripleForm d (c.map f) := by
  simp [tripleForm, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem map_homogenize_frame {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (homogenizedFrame a N H).map (MvPolynomial.map f) = homogenizedFrame a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, coeff_homogenize_frame, coeff_homogenize_frame, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact map_homogenize4 f _ _
  · exact map_zero _

theorem homogenized_is_homogeneous_monic [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) : D.HomogeneousMonicForm a N (homogenizedFrame a N G) := by
  have h1 : (homogenizedFrame a N G).coeff N = 1 := by
    rw [coeff_homogenize_frame, ite_eq_left le_rfl, hG.coeff_degree_eq_one, Nat.sub_self, Nat.mul_zero]
    simp [tripleForm]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (homogenized_natDegree_le a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (homogenized_natDegree_le a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => homogenized_coeff_isHomogeneous a N G i⟩

theorem coeff_aeval_one_X_of_homogeneous2 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [aeval_one_X_monomial2, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm hmNe
    rw [ite_eq_right]
    intro hj
    apply hmNe
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [ArithmeticCore.D.weight_one_fin_two2] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end LevelPolynomial

theorem RectangleRepresentation.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : RectangleRepresentation a N G) : RectangleRepresentation a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem Control.nonneg2 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : Control K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold HeightElimination.logHouse at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem Control.of_le_const_level {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : Control K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((LevelPolynomial.homogenizedFrame a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases LevelPolynomial.homogenized_coeff_zero_or_eq a N K i m with h | h
  · rw [h, ArithmeticCore.D.house_integral_zero]
    simpa using hK.nonneg2
  · rw [h]
    exact hK i (m 1)

end ArithmeticCore.EffectiveDiophantineBounds
