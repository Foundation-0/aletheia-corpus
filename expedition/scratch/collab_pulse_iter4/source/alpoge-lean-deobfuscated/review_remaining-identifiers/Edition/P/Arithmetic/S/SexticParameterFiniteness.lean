/- Reading edition
Applies a finiteness hypothesis to points with coordinates 1 and t on the rational
function model satisfying the valuation condition on t⁶ − 1.
-/

import P.Arithmetic.A.AuxiliaryParameterEstimateAssemblyPart5
import P.Arithmetic.R.RegularQuadraticSexticDifferentials

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ImportedLogarithmicSpecialAck

namespace ArithmeticCore.DiagonalCubicParameters.SexticParameterModel

def restrict2 (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem aeval_one_eq_aeval_dehomogenize2 {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (restrict2 G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [restrict2, MvPolynomial.comp_aeval_apply, h]

theorem restrict_eq_zero_of_aeval_eq_zero {G : MvPolynomial (Fin 2) ℚ} (h : aeval joinedRays.x G = 0) : restrict2 G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← aeval_one_eq_aeval_dehomogenize2]; exact h)

theorem is_point_of_one_parameter {F : Type} [Field F] [CharZero F] (t : F) : IsPointOf2 joinedRays (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (aeval_one_eq_aeval_dehomogenize2 G t).trans (by rw [restrict_eq_zero_of_aeval_eq_zero hG, map_zero])

theorem sextic_condition_of_square_bound {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    sexticDivisorData.IsValuativelyIntegral ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) homogeneousSextic / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) homogeneousSextic / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have hValSix : O.valuation 6 = 1 := valuation_eq_one_of_mul_eq_one3 O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) homogeneousSextic = t ^ 6 - 1 := by simp [homogeneousSextic]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, hXiLe⟩ := ht O hValSix hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans hXiLe⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have htNeZero : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 htNeZero))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have hValLt : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ hValLt, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 htNeZero)]

theorem bounded_plane_model_exists (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = sexticDenominator * coeff i := by
  fin_cases i <;> simp [coeff, sextic_denominator_ne_zero, mul_div_cancel₀ _ sextic_denominator_ne_zero]

theorem finite_square_bound_parameters (h : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage) : FiniteSquareBoundParameters := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) joinedRays sexticDivisorData 1 2 1 base_proof coeff (fun i => X i) sexticDenominator
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    sextic_quadratic_forms_regular sextic_denominator_ne_zero (fun i => ⟨isHomogeneous_X ℚ i, bounded_plane_model_exists i⟩)
  have hP : restrict2 G ≠ 0 := fun h0 => hG ((aeval_one_eq_aeval_dehomogenize2 G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (aeval_one_eq_aeval_dehomogenize2 G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], is_point_of_one_parameter t, h0, sextic_condition_of_square_bound t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end ArithmeticCore.DiagonalCubicParameters.SexticParameterModel

namespace ArithmeticCore.DiagonalCubicParameters

theorem parameter_finiteness_of_height_input : ParameterFinitenessOfHeightInput :=
  SexticParameterModel.finite_square_bound_parameters

end ArithmeticCore.DiagonalCubicParameters
