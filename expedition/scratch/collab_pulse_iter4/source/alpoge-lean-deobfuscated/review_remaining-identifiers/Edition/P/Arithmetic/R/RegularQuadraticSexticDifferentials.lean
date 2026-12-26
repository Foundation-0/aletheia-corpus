/- Reading edition
Verifies regularity of two quadratic differentials on the rational function model by
changing differential coordinates and checking the resulting valuation inequalities.
-/

import P.Arithmetic.R.RationalFunctionSexticModel
import P.Arithmetic.W.WedgeIndependenceAndDeterminantEvaluation
import P.Arithmetic.D.DerivationsFromTranscendenceBases

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ImportedLogarithmicSpecialAck

namespace ArithmeticCore.DiagonalCubicParameters.SexticParameterModel

theorem quadratic_power_change_coordinate (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    power2 ℚ 2 base_proof f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => wedgeD2 ℚ 1 fun _ : Fin 1 => w :
        PluriForm2 ℚ (RatFunc ℚ) 1 2) := by
  have h1 : wedgeD2 ℚ 1 (fun _ : Fin 1 => w) = g • wedgeD2 ℚ 1 base_proof := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [wedgeD2, base_proof, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => wedgeD2 ℚ 1 base_proof)
  rw [h1, power2, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem valuation_eq_one_of_mul_eq_one3 {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem sextic_equation_of_X_mem (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    sexticDivisorData.IsLocalEquationValue O (0 : Fin 1) sexticDenominator := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [joinedRays]
    · simpa [joinedRays] using hX
  · show O.valuation sexticDenominator = O.valuation (aeval joinedRays.x homogeneousSextic / joinedRays.x 0 ^ 6)
    rw [aeval_homogeneous_sextic, joinedRays.x_zero, one_pow, div_one]

theorem regular_power_of_valuation_bound (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => sexticDivisorData.IsLocalEquationValue O j w)
    (hWitness : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 sexticDivisorData.weight) :
    sexticDivisorData.HasLocalRepresentation O (power2 ℚ 2 base_proof f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => hWitness, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact quadratic_power_change_coordinate f w g hw hg hD

theorem coeff_satisfies_valuation_condition (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    sexticDivisorData.HasLocalRepresentation O (power2 ℚ 2 base_proof (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation sexticDenominator ≠ 0 := (Valuation.ne_zero_iff _).2 sextic_denominator_ne_zero
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have hValSix2 : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine valuation_eq_one_of_mul_eq_one3 O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine regular_power_of_valuation_bound O _ sexticDenominator (6 * RatFunc.X ^ 5) (some 0) sextic_denominator_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (sextic_equation_of_X_mem O hX) ?_
      · rw [sexticDenominator, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, sexticDivisorData, map_mul, map_div₀, map_pow, hX1, hValSix2]
        rw [sq (O.valuation sexticDenominator), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine regular_power_of_valuation_bound O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have hValSix2 : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation sexticDenominator = 1 := by
        rw [sexticDenominator, Valuation.map_sub_eq_of_lt_right _ hValSix2, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine regular_power_of_valuation_bound O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have hValSix2 : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have hValPow : O.valuation sexticDenominator = O.valuation RatFunc.X ^ 6 := by
      rw [sexticDenominator, Valuation.map_sub_eq_of_lt_left _ hValSix2, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, hValPow]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem sextic_quadratic_forms_regular : sexticDivisorData.HasIndependentRegularPowers 2 base_proof coeff := by
  have hind : AlgebraicIndependent ℚ base_proof :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := MaximalJacobianDerivation.exists_dual_derivations4 base_proof hind
  refine ⟨one_pos, ⟨fun h => ?_, base_proof, hind, fun i => ?_⟩, fun i O hO => coeff_satisfies_valuation_condition i O hO⟩
  · have := congrArg (WedgeEvaluation.evalPluriForm 2 D) h
    simp [power2, WedgeEvaluation.pluriform_evaluation_tprod, WedgeEvaluation.wedge_evaluation_wedgeD, hD, coeff, sextic_denominator_ne_zero] at this
  · fin_cases i
    simp [power2, coeff, base_proof, smul_smul, div_eq_mul_inv]

end ArithmeticCore.DiagonalCubicParameters.SexticParameterModel
