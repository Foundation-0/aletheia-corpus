/- Reading edition
Expands the recursive exponent formulas and combines them with a lower bound on the
normalized height to prove the positive index inequality.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2

theorem exponent_multiplier_succ (N q d t u j : ℕ) :
    nullExponent N q d t u (j + 1) = 4 * (stageCost2 N q d t u (j + 1) + stageIncrement N q d t) + 2 + stageOverhead N q d t u := rfl

theorem exponent_offset_succ_succ (N q d t u j : ℕ) :
    stageCost2 N q d t u (j + 2) = stageCost2 N q d t u (j + 1) + stageIncrement N q d t + (d - 1) * nullExponent N q d t u
            (j + 1) := rfl

theorem cast_exponent_constant_eq (N q d t u : ℕ) (hd : 1 ≤ d) :
    (stageOverhead N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (initialExponent N q d t * ((2 * importedKappa11 N q d t +
      1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t) + stageIncrement N q d t * N)) := by
  have he : 0 < weightDenominator N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hNeZero : (weightDenominator N q d t : ℝ) ≠ 0 := by positivity
  simp only [stageOverhead]; push_cast; field_simp; ring

theorem exponent_threshold_succ (N q d t u j : ℕ) (h' : ℝ) :
    nullWeightThreshold N q d t u h' (j + 1) = (d : ℝ) * (initialExponent N q d t * ((2 * importedKappa11 N q d t +
        1 / (2 * weightDenominator N q d t)) *
      weightDenominator N q d t + 2 * importedKappa11 N q d t) + stageIncrement N q d t * N) + (1 + 1 / (4 * d)) * h' * stageCost2 N q d t u
          (j + 2) :=
  rfl

theorem auxiliary_height_expression_nonneg (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem succ_u_mul_dim_le_weight_budget (N q d t u : ℕ) : (u + 1) * N ≤ complexityBound N q d t u := by
  unfold complexityBound
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem height_error_le_growth_mul_bound {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (hGammaNonneg6 : 0 ≤ γ) (hErrorSumNonneg : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hOneLe28 : 1 ≤ N * (u + 1) * h') (hInvLe8 : 1 / K ≤ h')
    (hHeightPos6 : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hGNonneg : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have hGammaLeMul : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hGammaNonneg6 hOneLe28
  have hFactorLeTwo : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hTermNonneg : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have hGMulLe : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hGNonneg
  rw [e1]
  nlinarith [e2, hGammaLeMul, hFactorLeTwo, hTermNonneg, hGMulLe, hInvLe8]

theorem positive_stage_estimate_bounds : PositiveIndexExponentInequality := by
  intro N q d t u h' x J hN hd hParamBound hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hHeightPos6 : 0 < h' := by nlinarith
  have hOneLe28 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ complexityBound N q d t u := by exact_mod_cast succ_u_mul_dim_le_weight_budget N q d t u
  have hPos : (0 : ℝ) < complexityBound N q d t u := by nlinarith
  have hInvLe8 : 1 / (complexityBound N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hPos]; nlinarith [mul_le_mul_of_nonneg_left hK hHeightPos6.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hParamBound]; exact hx
  have hRecStep : (stageCost2 N q d t u (j + 2) : ℝ) =
      stageCost2 N q d t u (j + 1) + stageIncrement N q d t + ((d : ℝ) - 1) * nullExponent N q d t u (j + 1) := by
    rw [exponent_offset_succ_succ]; push_cast [Nat.cast_sub hd]; ring
  have hRecDef : (nullExponent N q d t u (j + 1) : ℝ) =
      4 * ((stageCost2 N q d t u (j + 1) : ℝ) + stageIncrement N q d t) + 2 + stageOverhead N q d t u := by
    rw [exponent_multiplier_succ]; push_cast; ring
  rw [cast_exponent_constant_eq N q d t u hd] at hRecDef
  refine ⟨?_, ?_⟩
  · rw [exponent_threshold_succ]
    exact add_nonneg (auxiliary_height_expression_nonneg _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) hHeightPos6.le) (Nat.cast_nonneg _))
  · rw [exponent_threshold_succ, hRecStep]
    exact height_error_le_growth_mul_bound hd' (auxiliary_height_expression_nonneg _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hRecDef.trans (by ring)) hOneLe28 hInvLe8 hHeightPos6 hxJ

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
