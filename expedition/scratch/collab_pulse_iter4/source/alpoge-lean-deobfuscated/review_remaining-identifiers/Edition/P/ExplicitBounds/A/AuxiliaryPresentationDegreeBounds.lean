/- Reading edition
Bounds the degrees of row polynomials, signed minors, products and defining relations,
then combines these estimates with explicit bounds on parameter and index sizes.
-/

import P.ExplicitBounds.A.AuxiliaryRelationsAndNullConditions
import P.ExplicitBounds.P.PolynomialRelationSystemDegreeBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem row_presentation_total_degree_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (matrixRowLinearForm (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact totalDegree_X_le _)

theorem signed_minor_total_degree_le (j : Fin N) :
    (signedMaximalMinor2 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (PresentationVariable N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_intCast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le _
    _ = N - 1 := by simp

theorem prod_row_powers_total_degree_le (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, poweredRowProduct (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (poweredRowProduct (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (totalDegree_X_le _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem relation_polynomial_total_degree_le (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (e G shift11 r : ℕ) (x : PresentationEquation N q d) :
    (presentationEquationPolynomial R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ e G shift11 r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : PresentationVariable N q d, (X l : MvPolynomial (PresentationVariable N q d) R).totalDegree ≤ 1 :=
    totalDegree_X_le
  have hXXDegreeLeTwo : ∀ l l' : PresentationVariable N q d, (X l * X l' : MvPolynomial (PresentationVariable N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (PresentationVariable N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hConstPowDegreeZero : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (PresentationVariable N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (signedMaximalMinor2 (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    signed_minor_total_degree_le
  have hP := prod_row_powers_total_degree_le (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (PresentationVariable.scalarMultiplierVar ρ); have := row_presentation_total_degree_le (d := d) B (matrixIndex ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hXXDegreeLeTwo _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (PresentationVariable.scalarMultiplierVar ρ) : MvPolynomial (PresentationVariable N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (PresentationVariable.scalarMultiplierVar ρ) : MvPolynomial (PresentationVariable N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX PresentationVariable.firstSingleton
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX PresentationVariable.energy
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hConstPowDegreeZero (M : R) r
      have := row_presentation_total_degree_le (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (PresentationVariable.u g i) : MvPolynomial (PresentationVariable N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (PresentationVariable.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hConstPowDegreeZero]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (PresentationVariable.A g)
      have hw : (poweredProductExcept (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hXXDegreeLeTwo _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((hXXDegreeLeTwo _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((hXXDegreeLeTwo _ _).trans (by omega))
          ((hXXDegreeLeTwo _ _).trans (by omega)))

end

theorem auxiliary_level_exponent_monotone (N q d t u : ℕ) : Monotone (stageCost2 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [stageCost2]
  · show stageCost2 N q d t u (j + 1) ≤ stageCost2 N q d t u (j + 1) + stageIncrement N q d t +
      (d - 1) * (4 * (stageCost2 N q d t u (j + 1) + stageIncrement N q d t) + 2 + stageOverhead N q d t u)
    omega

theorem exists_dominating_eighth_power_base (N q d t u : ℕ) : ∃ S : ℕ, complexityBound N q d t u = S ^ 8 ∧
    10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    wittOrder N q t ≤ S ∧ substitutionPower N q t ≤ S ∧ initialExponent N q d t ≤ S ∧ weightDenominator N q d t ≤ S ∧ scalarExponent N q t ≤ S ∧
    typeCount N q t ≤ S ∧ stageExponent3 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem auxiliary_presentation_bounds : AuxiliaryComplexityBounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_dominating_eighth_power_base N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hdMulPairsLeCube : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have hqNPredLeCube : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (PresentationVariable N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      typeCount N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [PresentationVariable, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, typeCount]
    ring
  have hR : Fintype.card (PresentationEquation N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [PresentationEquation, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨le_eighth_power_of_le_nine_cubes hS ?_, le_eighth_power_of_le_nine_cubes hS ?_, le_eighth_power_of_le_nine_cubes hS (by omega),
    le_eighth_power_of_le_nine_cubes hS (by omega), fun j hj => le_eighth_power_of_le_nine_cubes hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [nullExponent]; omega
    · have hj' : stageCost2 N q d t u (j + 1) ≤ stageCost2 N q d t u d := auxiliary_level_exponent_monotone N q d t u (by omega)
      have : nullExponent N q d t u (j + 1) ≤ stageExponent3 N q d t u (d + 1) := by
        simp only [nullExponent, stageExponent3, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x
    refine (relation_polynomial_total_degree_le B matrixIndex M M₀ shiftCoeff2 j₁ j₂ _ _ _ _ x).trans
      (le_eighth_power_of_le_nine_cubes hS ?_)
    have hProductLeCube : q * N * complementProductExponent N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((uProductExponent_le_scalarExponent q t (by omega)).trans hG)).trans h2
    omega

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
