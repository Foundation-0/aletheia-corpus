/- Reading edition
Combines prime logarithm estimates and bounded integral remainders to transfer a
projective vanishing bound to the balanced Witt setting.
-/

import P.NumberFields.W.WittDescentFinalAssemblyPart2
import P.NumberFields.E.ExplicitAbcParametersAndBoundsPart2
import P.Arithmetic.L.LiftedTowerEstimateAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)
open ArithmeticCore.E.PositivelyHomogeneous (smallSlack)
open Module PositivelyHomogeneous
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open PrimeLogBounds in
theorem prime_log_and_offset_bounds : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J ∧ Real.log q ≤ smallSlack k * J ∧
    Q' * Real.log q ≤ weightDenominator k * J ∧ Q' * Real.log (3 + rootDiscriminantScale F) ≤ weightDenominator k * J := by
  intro F _ _ k Q' q J hk hIndexJ hq hTwoLe
  obtain ⟨boundFunction, -, hB, hBc, -⟩ := imported_projective_level_bound_properties e₀ F
  have hOneLeK18 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKPowEight : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hOneLeK18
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
  have hScaledEstimate := div_ten_mul_log_prime_le a ((weightDenominator k : ℝ) * J) q (by nlinarith) hFourASqLeScaledJ hq hTwoLe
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
    have hFieldSumLeSelf : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
        (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by nlinarith
    have hFourQLeASq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDiscriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + rootDiscriminantScale F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
          mul_le_mul_of_nonneg_left hr hQNonneg
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
          mul_le_mul hFourQLeASq hFieldSumLeSelf hS (by positivity)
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
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (z (u j) : F)) →
  (∀ l : ExtendedIndex2 ι Unit s, extendedDenominatorExponent n k q J τ z u l * Real.log q ≤ extendedVariableWeights n k τ u l * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator n k q J z u c l) - extendedDenominatorExponent n k q J τ z u l * Real.log q) ≤ weightDenominator k * J) ∧
  (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hIndexJ hz hUCondition hq hTwoLeQ2 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJNonneg, -, hScaledBound, hImage, hQq, hQReal⟩ := prime_log_and_offset_bounds he F k Q' q J hk hIndexJ hq hTwoLeQ2
  have hz' : ∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_of_log_house_le_mul hJNonneg (hz l).1, (hz l).2⟩
  have hLevelEstimate := base_and_homogenizing_coord_bounds F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hz'
  have hLabelEstimate := factor_slot_coordinate_bounds house_and_log_norm_laws F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hz' (fun j => (hUCondition j j.2).1)
  have hStageEstimate := bezout_slot_coordinate_bounds house_and_log_norm_laws F ι n s k hn hnk Q' J z u τ q c hJNonneg hq hImage hQq hQReal hz' (fun j => hUCondition j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hScaledBound⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hLevelEstimate.1 l
  · exact hLevelEstimate.2
  · fin_cases a
    · exact hLabelEstimate j 0 (Or.inl rfl)
    · exact hLabelEstimate j 1 (Or.inr rfl)
    · exact hStageEstimate j 2 (Or.inl rfl)
    · exact hStageEstimate j 3 (Or.inr rfl)

theorem balanced_vanishing_of_remainder (hR : boundedIntegralRemainder) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : projectiveBoundHolds (fun F _ _ ι κ _ _ => denominatorWittVanishing F ι κ) e₀ n (6 * a ^ 2) B) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => balancedWittVanishing F ι κ) e₀ n a (E.constantH2 B) := by
  intro F _ _ ι κ _ _ s k J hIotaA hKappaA hsa hak hIndexJ z ρ u g τ γ M hz hρ hu hMBound hLeJ
  have hι := hIotaA.trans hak
  have hκ := hKappaA.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hCardBound⟩ := TowerConstants2.extended_index_and_relation_card_bounds (φ := Unit) hIotaA hKappaA (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hB2, -, -⟩ := imported_projective_level_bound_properties e₀ F
  obtain ⟨-, -, -, -, -, hIndexBound, hOneLeK18⟩ :=
    ArithmeticCore.E.PositivelyHomogeneous.cardinality_bounds ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBSuccLe : B (hSecondCoord k) + 1 ≤ E.constantH2 B k := by
    unfold E.constantH2 hSecondCoord
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBSuccLe) ((hB2 _).trans hIndexJ)
  have hScaled8 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
  have hJ' : fieldErrorTerm e₀ (B (hSecondCoord k)) F ≤ weightDenominator k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBSuccLe)).trans hIndexJ).trans (le_mul_of_one_le_left hJPos.le hScaled8)
  obtain ⟨hTauNonneg, hτ', hLabelBound, hMNonzero, hStageBound⟩ := height_transfer_bounds F ι n s k hι hn hnk hs J z u g τ γ M hJPos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hMBound hLeJ
  obtain ⟨q, hq, hTwoLeQ2, hqSpec⟩ := hA F (ExtendedIndex2 ι Unit s) (RelationIndex κ Unit s) s (hSecondCoord k) (weightDenominator k * J) hι' hκ' hs' hCardBound hJ'
    (unitSlotIndex s) (fun j => z (u j)) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) (large_level s z u M) hτ'
    (fun j hj => ⟨(hLabelBound j hj).1, (hLabelBound j hj).2.2.1, (hLabelBound j hj).2.2.2.1, (hLabelBound j hj).2.2.2.2.1, (hLabelBound j hj).2.2.2.2.2.1⟩)
    hMNonzero hStageBound
  have hDiv := infinite_place_remainder_of_bound hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (z (u j) : F) := by
    intro j hj w
    have h := (hLabelBound j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hReductionBoundLeJ : fieldErrorTerm e₀ ((10 ^ 4 * k ^ 8 * (B (hSecondCoord k) + 1)) ^ 2) F ≤ J := hIndexJ
  obtain ⟨hadm, -⟩ := hSelect he F ι n s k hι hn hnk hs (B (hSecondCoord k)) J z u τ q c hReductionBoundLeJ hz
    (fun j hj => ⟨(hLabelBound j hj).2.1, (hu j hj).2.1⟩) hq hTwoLeQ2 hc
  have hTauInterval : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨hTauNonneg l, (hz l).2⟩
  obtain ⟨hrel, hRelSpec⟩ := hHeightEstimates F ι κ n s k hι hκ hn hnk hs (E.constantH2 B k) (B (hSecondCoord k)) J z ρ u τ q c hJPos hBSuccLe hTauInterval hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hSigmaSpec⟩ := hqSpec (extendedNumerator n k q J z u c) (extendedDenominatorExponent n k q J τ z u)
    (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u) hadm hrel hRelSpec
  obtain ⟨hCoprimeFst, hCoprimeSnd⟩ := coprime_nat_is_witt_unit p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p := fun l => (↑hCoprimeFst⁻¹ : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * σ (extendedNumerator n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : ResidueClosureWittVectors p) ^ extendedDenominatorExponent n k q J τ z u l * z' l = σ (extendedNumerator n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hCoprimeSnd, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hSigmaMap := extended_relations_map_and_bounds F ι κ n s k τ ρ u (ResidueClosureWittVectors p) σ hTauInterval (fun i => (hρ i).1.1)
  have hK2 : vanishesOnWittNullSpace p n s (hSecondCoord k) z' (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (unitSlotIndex s) g (extendedVariableWeights n k τ u) (levelWeight3 k γ) := by
    have e : (fun i => MvPolynomial.map σ (extendedRelationPolys (s := s) n k τ (relationWeightSup n k τ ρ) ρ u i)) =
        extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hSigmaMap.1
    rw [← e]
    exact hSigmaSpec z' hz'
  have hmt : ((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J * z' pairGradingTwist = 1 := (hz' pairGradingTwist).trans (map_one σ)
  have hMapBound := assemble_lifted_polynomial_estimate ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (relationWeightSup n k τ ρ) hTauInterval
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hLabelBound j hj).2.2.2.2.2.2⟩) hSigmaMap.2 _ z' hmt hK2
  have hScaledEq : (fun l => (((q : ℕ) : ResidueClosureWittVectors p) ^ hQIndep n k q J) ^ ackermannBound2 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hScaledEq] at hMapBound
  refine ⟨p, hp, σ, ?_, hIndexBound.trans hkp, hMapBound⟩
  have e : σ (large_level s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [large_level, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end ArithmeticCore.NumberFields.ExplicitAbc
