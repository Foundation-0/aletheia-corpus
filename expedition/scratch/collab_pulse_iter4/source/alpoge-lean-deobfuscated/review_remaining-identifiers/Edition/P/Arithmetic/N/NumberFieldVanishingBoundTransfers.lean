/- Reading edition
Derives a uniform number field estimate from a length bound and transfers it through two
further reductions using logarithmic height and prime size estimates.
-/

import P.NumberFields.C.ConstraintSubspacesAndDimensionGain
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.S.StageSubmoduleDefinition
import P.NumberFields.P.PolynomialPullbackGridInterpolation
import P.NumberFields.W.WeightFiltrationTransferLemmas
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas
import P.NumberFields.P.PairedWittSubstitutionFiltrations
import P.Arithmetic.W.WeightFiltrationProductBounds
import P.Arithmetic.N.NullStageRecursionLemmas
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.Arithmetic.W.WittStageVanishingAndTupleValuation
import P.NumberFields.E.ExplicitAbcParametersAndBoundPredicates
import P.Arithmetic.C.CoordinateVanishingEstimateStatements
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights
import P.Arithmetic.R.RoundedTupleAndStageProductEstimates
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.Arithmetic.C.CoordinateRuleSystemWellFormedness
import P.Arithmetic.T.TupleCoordinateWeightUpperBound
import P.Arithmetic.W.WittMultiplicationDimensionEstimate
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.PolynomialCriteria.A.AmplifiedSizeAndGridEstimates
import P.NumberFields.L.LiftedPolynomialEstimateAssembly
import P.Arithmetic.L.LiftedCardinalitiesAndTowerPowers
import P.NumberFields.F.FactorExtensionDataAndTransferLaws
import P.NumberFields.B.BalancedFactorsAndWittReindexing
import P.NumberFields.F.FactorExtensionHeightAndVanishing
import P.NumberFields.L.LatticeReductionAndIdealApproximation

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
  ArithmeticCore.NumberFields.ExplicitAbc HeightElimination

private theorem log_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem total_degree_map_le18 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem uniform_bound_of_length_bound {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : lengthBoundHolds e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => denominatorWittVanishing F ι κ) e₀ n a (amplifiedCoefficient n B a) := by
  intro F _ _ ι κ _ _ s k J hSPos5 hKPos15 hsa hak hIndexJ pl w g τ γ M hτ hLiftedConstraints hMNonneg5 hLeJ
  letI := AbcCriteria.amplificationSize2 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : ScaleBounds3 ι κ Unit n s k := AbcCriteria.scale_bounds_of_power_size hSPos5 hKPos15 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (PolynomialElimination.gridBound (Fintype.card ι) n (depthScaleCeiling k s))
        (dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s)))
  have card : Fintype.card (AuxiliaryBounds ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hSPos5]
  have hι := hSPos5.trans hak
  have hκ := hKPos15.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hOneLeK15 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hOneLeK15
  obtain ⟨hk, hwf⟩ := tuple_rule_systems_well_formed ι κ Unit n s k hι hκ hU hn hnk hL
  have hOneLeSz : 1 ≤ Size2.sz k := le_trans hOneLeK15 hk.le
  have hCoeffLeJ : ((amplifiedCoefficient n B a k : ℕ) : ℝ) ≤ J := le_trans ((imported_projective_level_bound_properties e₀ F).2.2.1 _) hIndexJ
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < amplifiedCoefficient n B a k from Nat.mul_pos (Nat.succ_pos _) hOneLeSz)) hCoeffLeJ
  obtain ⟨x, hA, hG, -⟩ := weight_selection_statement_holds ι Unit s k hι hU hOneLeK15 hs (fun j _ => g j) τ γ
      (fun j _ => logNorm2 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hLiftedConstraints j hj).1, div_nonneg
        (log_norm_nonneg _) hJPos.le, by rw [div_le_iff₀ hJPos]; linarith [(hLiftedConstraints j hj).2.2.1]⟩,
      (hLiftedConstraints j hj).2.2.2.1, by simpa using (hLiftedConstraints j hj).2.2.2.2⟩)
  have hBLeAmp : B (5 * a ^ 2) (Size2.sz k) ≤ amplifiedCoefficient n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeSz)
  have hJNonneg : fieldErrorTerm e₀ (B (5 * a ^ 2) (Auxiliary4 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((imported_projective_level_bound_properties e₀ F).2.1 _ _ hBLeAmp) hIndexJ
  have hM' : logNorm2 M ≤ ((Auxiliary4 ι κ Unit n s k x).k : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  obtain ⟨q, hq, hQBound4, imported_bound_spec⟩ := hM F _ J (hwf x) (tuple_rules_have_at_most_one_piece ι κ n s k x)
      (tuple_weights_at_most_one ι κ Unit n s k x hOneLeK15) rfl card hJNonneg M hMNonneg5 hM'
  refine ⟨q, hq, hQBound4, ?_⟩
  intro y e ρ hySpec hρ hRhoAux
  obtain ⟨p, hp, σ, N, hpq, hSigmaLeM, hkp, hkLe, hNCubeLe, hPrimeSpec⟩ := imported_bound_spec _ _
    (number_field_tuple_valuation log_house_eval_bound_holds F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (Size2.sz k)) J pl w g τ γ M q y e ρ x hCoeffLeJ hτ
      (fun j hj => ⟨(hLiftedConstraints j hj).1, (hLiftedConstraints j hj).2.1, (hLiftedConstraints j hj).2.2.1⟩) hySpec
          (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, σ, hpq, hSigmaLeM, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, hValue⟩ := scaled_lift_compatibility_holds F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact vanishing_of_membership_and_lengths normalized_gain_properties_hold gain_lower_bound_holds translated_above_mono_holds grid_interpolation_min_bound
    (null_membership_of_aux_estimates translated_above_mono_holds weighted_rule_statement_holds copy_index_weight_bounds_hold substituted_monomial_membership copied_coordinate_power_membership copy_expansion_remainder_membership) stage_length_bound_of_grid_span ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm2 (integralInputTuple (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm2 (w i) / J)
    (fun c => ⟨(total_degree_map_le18 σ (ρ c)).trans (hρ c).1.1, hValue c⟩) hkp hkLe hNCubeLe
    (fun i => by show logNorm2 (y (pl i)) / J = logNorm2 (w i) / J; rw [hRhoAux i i.2]) hG
        (hPrimeSpec _ hrep) hA

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)
open ArithmeticCore.E.PositivelyHomogeneous (smallSlack)
open Module PositivelyHomogeneous
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open PrimeLogBounds in
theorem prime_log_and_offset_bounds : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J ∧ Real.log q ≤
      smallSlack k * J ∧
    Q' * Real.log q ≤ weightDenominator k * J ∧ Q' * Real.log (3 + rootDiscriminantScale F) ≤ weightDenominator k * J := by
  intro F _ _ k Q' q J hk hIndexJ hq hQBound4
  obtain ⟨boundFunction, -, hB, hBc, -⟩ := imported_projective_level_bound_properties e₀ F
  have hOneLeK15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKPowEight : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hOneLeK15
  have hQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hCastSqEq : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have hScaledQLeA : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hASqLeJ : a ^ 2 ≤ J := hCastSqEq ▸ (hB _).trans hIndexJ
  have hJNonneg : 0 < J := by nlinarith
  have hScaled8 : ((weightDenominator k : ℕ) : ℝ) = 4 * k := by simp [weightDenominator]
  have hCardBoundCast : ((hSecondCoord k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [hSecondCoord]
  have hDenominatorMulJ : (weightDenominator k : ℝ) * J = 4 * k * J := by rw [hScaled8]
  have hJLeDenominatorMulJ : J ≤ (weightDenominator k : ℝ) * J := by rw [hDenominatorMulJ]; nlinarith
  have hFourASqLeScaledJ : 4 * a ^ 2 ≤ (weightDenominator k : ℝ) * J := by rw [hDenominatorMulJ]; nlinarith
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hScaledEstimate := div_ten_mul_log_prime_le a ((weightDenominator k : ℝ) * J) q (by nlinarith) hFourASqLeScaledJ hq hQBound4
  have hCardMulEqDivTen : (hSecondCoord k : ℝ) * (Q' + 1) = a / 10 := by rw [hCardBoundCast, ha]; ring
  refine ⟨hJNonneg, hLogQPos, by rw [hCardMulEqDivTen]; exact hScaledEstimate, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hLogQPos.le
        _ ≤ (weightDenominator k : ℝ) * J := hScaledEstimate
        _ = 4 * k * J := hDenominatorMulJ
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [smallSlack, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hLogQPos.le
      _ ≤ (weightDenominator k : ℝ) * J := hScaledEstimate
  · have hr := log_three_add_offset_le F boundFunction
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [hCastSqEq, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hLogFinrankNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hProdUnit : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
        (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by nlinarith
    have hFourQLeASq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDiscriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + rootDiscriminantScale F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
          mul_le_mul_of_nonneg_left hr hQNonneg
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
          mul_le_mul hFourQLeASq hProdUnit hS (by positivity)
      _ ≤ fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hIndexJ
      _ ≤ (weightDenominator k : ℝ) * J := hJLeDenominatorMulJ

omit he in
private theorem nonneg_of_log_house_le_mul {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hIndexJ : 0 < J)
    (h : logHouse x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hIndexJ
  linarith

theorem hSelect : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rootDiscriminantScale F * w (z (u j) : F)) →
  (∀ l : ExtendedIndex2 ι Unit s, extendedDenominatorExponent n k q J τ z u l * Real.log q ≤ extendedVariableWeights n k τ u l * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator n k q J z u c l) - extendedDenominatorExponent n k q J τ z u l * Real.log q) ≤ weightDenominator k * J) ∧
  (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hIndexJ hz hUCondition hq hHundredKLe hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJNonneg, -, hScaledBound, hImage, hQq, hQReal⟩ := prime_log_and_offset_bounds he F k Q' q J hk hIndexJ hq hHundredKLe
  have hz' : ∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_of_log_house_le_mul hJNonneg (hz l).1, (hz l).2⟩
  have hLevelEstimate := base_and_homogenizing_coord_bounds F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hz'
  have hLevelAux := factor_slot_coordinate_bounds house_and_log_norm_laws F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hz'
      (fun j => (hUCondition j j.2).1)
  have hLevelEstimate2 := bezout_slot_coordinate_bounds house_and_log_norm_laws F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hQReal hz'
      (fun j => hUCondition j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hScaledBound⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hLevelEstimate.1 l
  · exact hLevelEstimate.2
  · fin_cases a
    · exact hLevelAux j 0 (Or.inl rfl)
    · exact hLevelAux j 1 (Or.inr rfl)
    · exact hLevelEstimate2 j 2 (Or.inl rfl)
    · exact hLevelEstimate2 j 3 (Or.inr rfl)

theorem balanced_vanishing_of_remainder (hR : boundedIntegralRemainder) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : projectiveBoundHolds (fun F _ _ ι κ _ _ => denominatorWittVanishing F ι κ) e₀ n (6 * a ^ 2) B) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => balancedWittVanishing F ι κ) e₀ n a (E.importedConstantH B) := by
  intro F _ _ ι κ _ _ s k J hSPos5 hKPos15 hsa hak hIndexJ z ρ u g τ γ M hz hρ hu hMNonneg5 hLeJ
  have hι := hSPos5.trans hak
  have hκ := hKPos15.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hUnitAux⟩ := TowerConstants2.card_indices_le (φ := Unit) hSPos5 hKPos15
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hB2, -, -⟩ := imported_projective_level_bound_properties e₀ F
  obtain ⟨-, -, -, -, -, hIndexBound, hOneLeK15⟩ :=
    ArithmeticCore.E.PositivelyHomogeneous.cardinality_bounds ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBLeAmp : B (hSecondCoord k) + 1 ≤ E.importedConstantH B k := by
    unfold E.importedConstantH hSecondCoord
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBLeAmp) ((hB2 _).trans hIndexJ)
  have hScaled8 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
  have hJ' : fieldErrorTerm e₀ (B (hSecondCoord k)) F ≤ weightDenominator k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBLeAmp)).trans hIndexJ).trans (le_mul_of_one_le_left hJPos.le hScaled8)
  obtain ⟨hTauNonneg, hτ', hLiftedConstraints, hMNonzero, hTailBound10⟩ := hProdWeight2 F ι n s k hι hn hnk hs J z u g τ γ M hJPos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hMNonneg5 hLeJ
  obtain ⟨q, hq, hHundredKLe, imported_bound_spec⟩ := hA F (ExtendedIndex2 ι Unit s) (RelationIndex κ Unit s) s (hSecondCoord k)
      (weightDenominator k * J) hι' hκ' hs' hUnitAux hJ'
    (unitSlotIndex s) (fun j => z (u j)) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) (large_level s z u M) hτ'
    (fun j hj => ⟨(hLiftedConstraints j hj).1, (hLiftedConstraints j hj).2.2.1, (hLiftedConstraints j hj).2.2.2.1, (hLiftedConstraints j hj).2.2.2.2.1,
        (hLiftedConstraints j hj).2.2.2.2.2.1⟩)
    hMNonzero hTailBound10
  have hDiv := infinite_place_remainder_of_bound hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rootDiscriminantScale F * w (z (u j) : F) := by
    intro j hj w
    have h := (hLiftedConstraints j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hBoundLeJ : fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (B (hSecondCoord k) + 1)) ^ 2) F ≤ J := hIndexJ
  obtain ⟨hadm, -⟩ := hSelect he F ι n s k hι hn hnk hs (B (hSecondCoord k)) J z u τ q c hBoundLeJ hz
    (fun j hj => ⟨(hLiftedConstraints j hj).2.1, (hu j hj).2.1⟩) hq hHundredKLe hc
  have hTauInterval : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨hTauNonneg l, (hz l).2⟩
  obtain ⟨hrel, hRelAux⟩ := hHeightEstimates F ι κ n s k hι hκ hn hnk hs (E.importedConstantH B k)
      (B (hSecondCoord k)) J z ρ u τ q c hJPos hBLeAmp hTauInterval hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hPrimeProps⟩ := imported_bound_spec (extendedNumerator n k q J z u c) (extendedDenominatorExponent n k q J τ z u)
    (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u) hadm hrel hRelAux
  obtain ⟨hCoprimeFst, hCoprimeSnd⟩ := coprime_nat_is_witt_unit p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p := fun l =>
      (↑hCoprimeFst⁻¹ : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * σ (extendedNumerator n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * z' l = σ (extendedNumerator n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hCoprimeSnd, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hSigmaMap := extended_relations_map_and_bounds F ι κ n s k τ ρ u (ResidueClosureWittVectors p) σ hTauInterval (fun i => (hρ i).1.1)
  have hK2 : vanishesOnWittNullSpace p n s (hSecondCoord k) z' (extendedRelationPolys n k τ (relationWeightSup n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (unitSlotIndex s) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) := by
    have e : (fun i => MvPolynomial.map σ (extendedRelationPolys (s := s) n k τ (relationWeightSup n k τ ρ) ρ u i)) =
        extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hSigmaMap.1
    rw [← e]
    exact hPrimeProps z' hz'
  have hmt : ((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J * z' pairGradingTwist = 1 := (hz' pairGradingTwist).trans (map_one σ)
  have hMappedRho := assemble_lifted_polynomial_estimate ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (relationWeightSup n k τ ρ) hTauInterval
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hLiftedConstraints j hj).2.2.2.2.2.2⟩) hSigmaMap.2 _ z' hmt hK2
  have hScaledLeftEq : (fun l => (((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J) ^ ackermannBound2 n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hScaledLeftEq] at hMappedRho
  refine ⟨p, hp, σ, ?_, hIndexBound.trans hkp, hMappedRho⟩
  have e : σ (large_level s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [large_level, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end ArithmeticCore.NumberFields.ExplicitAbc

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory MvPolynomial NumberField HeightElimination Module PositivelyHomogeneous.FactorExtension

private theorem map_augmented_coordinates {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (extendedPoint4 z U V l)) =
        extendedPoint4 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_augmented_constraints {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extendedRelations4 ρ u m i)) =
        extendedRelations4 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extendedRelations4, map_rename]
  · simp [extendedRelations4]

private theorem is_unit_factor_of_is_unit_prod {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open PositivelyHomogeneous.FactorExtension.Reduction30 in
theorem rescaled_projective_threshold_bounds :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    fieldErrorTerm e₀ (rescaledRuleBound B k) F ≤ J →
    2 ≤ balanceConstant F ∧ 0 < J ∧ fieldErrorTerm e₀ (B (extendedDegreeBound2 k)) F ≤ 2 * J ∧
    (B (extendedDegreeBound2 k) : ℝ) * Real.log (9 * balanceConstant F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * balanceConstant F ^ 2) ≤ J ∧ Real.log (9 * balanceConstant F) ≤ J / 4 := by
  intro F _ _ B k J hk hIndexJ
  obtain ⟨hb, hmono, -, hBoundProp, -⟩ := imported_projective_level_bound_properties e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hOneLeK15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (extendedDegreeBound2 k) := Nat.cast_nonneg _
  have hq : (rescaledRuleBound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (extendedDegreeBound2 k) + 1) := by
    simp only [rescaledRuleBound, extendedDegreeBound2]
    push_cast
    ring
  have hLogQPos : 100 * ((B (extendedDegreeBound2 k) : ℝ) + 1) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (extendedDegreeBound2 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hHundredKLe : 100 * (k : ℝ) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hRuleBound := hBoundProp (rescaledRuleBound B k) 1 he
  rw [pow_one] at hRuleBound
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
      (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    nlinarith
  have hQMulFieldTermLeJ : (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤ J := by
    linarith
  have hScaledFieldTermLe : 100 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
      (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJNonneg : 0 < J := by linarith
  have hμ := balance_constant_pos F
  have hFieldBound := log_balance_constant_eq F
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogNineLeEight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * balanceConstant F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hLogProductBound : Real.log (9 * balanceConstant F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJNonneg, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hb
    unfold balanceConstant
    nlinarith
  · have hle : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
      have : (B (extendedDegreeBound2 k) : ℝ) ≤ rescaledRuleBound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (extendedDegreeBound2 k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem nonzero_vanishing_of_balanced (hE : fractionalIdealPlaceBounds) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : projectiveBoundHolds (fun F _ _ ι κ _ _ => balancedWittVanishing F ι κ) e₀ n (3 * a) B) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) e₀ n a (rescaledRuleBound B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hIndexJ
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hLeJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJNonneg, hBoundLeJ, hB', hKLe2, hDerived⟩ := rescaled_projective_threshold_bounds he F B k J hk hIndexJ
  have hFactorization : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 (z (u j)) ≤ logNorm2 U ∧
      logHouse U ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧ logHouse V ≤
          logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse m ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 m ≤ Real.log (9 * balanceConstant F ^ 2) :=
    fun j => bounded_factorization_of_balancing (balanced_multiple_of_ideal_approx hE) balanced_element_bounds F (z (u j)) (hu j j.2).2.1
  choose U V m hBlockProps using hFactorization
  have hKLeDegBound : k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hThreeKLe : 3 * k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hVarCard : Fintype.card (ExtendedVariable ι s) ≤ 3 * a := by
    simp only [ExtendedVariable, Fintype.card_sum, Fintype.card_fin]
    omega
  have hRelCard : Fintype.card (ExtendedRelation κ s) ≤ 3 * a := by
    simp only [ExtendedRelation, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
    unfold rescaledRuleBound extendedDegreeBound2
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hPairInput := extended_point_height_bounds F ι s J z u τ U V hJNonneg hDerived hz fun j =>
      ⟨(hBlockProps j).2.2.2.2.1, (hBlockProps j).2.2.2.2.2.1⟩
  have hReduction := extended_relation_bounds F ι κ s k (rescaledRuleBound B k)
      (B (extendedDegreeBound2 k)) J z ρ u U V m hk hQ hJNonneg hρ fun j =>
    ⟨(hBlockProps j).1, (mul_le_mul_of_nonneg_left (hBlockProps j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hTailBound10⟩ := extended_stage_and_norm_bounds F ι s k J z u g γ M U V m hk hs hJNonneg hKLe2
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hLeJ
    fun j => ⟨(hBlockProps j).2.1, (hBlockProps j).2.2.1, (hBlockProps j).2.2.2.1, (hBlockProps j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hPrimeProps⟩ :=
      hB F (ExtendedVariable ι s) (ExtendedRelation κ s) s (extendedDegreeBound2 k) (2 * J) hVarCard hRelCard
    (by omega) (by omega) hBoundLeJ (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hPairInput hReduction hst hM' hTailBound10
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKLeDegBound hkp, ?_⟩
  rw [map_augmented_coordinates, map_augmented_constraints] at hPrimeProps
  refine descend_factor_extension_vanishing null_space_map_of_stage_bounds reindex_weight_bounds
      (reindex_relation_space_le reindex_weight_bounds ev_reindex_witt_coordinates) transfer_frobenius_power_mod_relation ev_reindex_witt_coordinates reindex_frobenius_lift_X
    eval_witt_variables_rename p ι κ n s k (extendedDegreeBound2 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hThreeKLe ?_ (fun j hj => (hu j hj).1) hPrimeProps
  have hProdUnit : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_factor_of_is_unit_prod _ hProdUnit

end ArithmeticCore.NumberFields.ExplicitAbc

end

end
