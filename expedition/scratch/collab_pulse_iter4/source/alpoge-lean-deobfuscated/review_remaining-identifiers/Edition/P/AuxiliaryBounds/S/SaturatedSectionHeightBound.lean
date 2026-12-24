/- Reading edition
Combines logarithmic and polynomial estimates in the radius and coefficient bound to prove
the normalized height of each saturated section is bounded below by an explicit negative
quantity.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.S.SupportReductionHeightEstimate
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace SaturatedHeightBound

theorem log_two_le_log_height_mul_radius_succ (H degree2 : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((degree2 : ℝ) + 1)) := by
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusNonneg : (0 : ℝ) ≤ degree2 := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem le_div_log_two_mul_log (H degree2 : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((degree2 : ℝ) + 1)) := by
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_two_le_log_height_mul_radius_succ H degree2 hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ hScaleAux24.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((degree2 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx hScaleAux24.le)

theorem log_height_power_bound (H degree2 e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * degree2) {supportedSet : ℝ} (hOneLeScale12 : 1 ≤ supportedSet) :
    ((2 * degree2 : ℕ) : ℝ) * Real.log (supportedSet * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log supportedSet / Real.log 2) * (((degree2 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((degree2 : ℝ) + 1))) +
        4 * (((degree2 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((degree2 : ℝ) + 1))) := by
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusNonneg : (0 : ℝ) ≤ degree2 := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((degree2 : ℝ) + 1)) with hℓ
  have hEllNonneg : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_height_mul_radius_succ H degree2 hH)
  have hLogNonneg52 : 0 ≤ Real.log supportedSet := Real.log_nonneg hOneLeScale12
  have hLogAux := le_div_log_two_mul_log H degree2 hH hLogNonneg52
  rw [← hℓ] at hLogAux
  have hLogMulPowEq : Real.log (supportedSet * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log supportedSet + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * degree2 := by exact_mod_cast he
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hLogTwoHLeEll : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hMulLogTwoHLe : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * degree2) * ℓ :=
    mul_le_mul he1 hLogTwoHLeEll hLogTwoHNonneg (by positivity)
  have hMulRadiusLe := mul_le_mul_of_nonneg_left hMulLogTwoHLe (by positivity : (0 : ℝ) ≤ 2 * degree2)
  have hMulRadiusAuxLe := mul_le_mul_of_nonneg_left hLogAux (by positivity : (0 : ℝ) ≤ 2 * degree2)
  have hNormNonneg5 : 0 ≤ Real.log supportedSet / Real.log 2 := div_nonneg hLogNonneg52 (Real.log_pos (by norm_num)).le
  have hRadiusMulLogLe : (degree2 : ℝ) * (Real.log supportedSet / Real.log 2 * ℓ) ≤ ((degree2 : ℝ) + 1) ^ 2 * (Real.log supportedSet / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hRadiusSqMulEllLe : (degree2 : ℝ) * degree2 * ℓ ≤ ((degree2 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hEllNonneg
  rw [hLogMulPowEq]; push_cast
  linarith only [hMulRadiusAuxLe, hMulRadiusLe, hRadiusMulLogLe, hRadiusSqMulEllLe]

theorem tower_error_le (H degree2 e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (heLeTwiceRadius : e ≤ 2 * degree2) :
    3 * sizeLogCost (e + 2 * (2 * degree2)) ≤ 72 * (((degree2 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((degree2 : ℝ) + 1))) := by
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusNonneg : (0 : ℝ) ≤ degree2 := Nat.cast_nonneg _
  have hRadiusAux := log_two_le_log_height_mul_radius_succ H degree2 hH
  set ℓ := Real.log (2 * H * ((degree2 : ℝ) + 1)) with hℓ
  have hEllNonneg : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) hRadiusAux
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * degree2) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have hSumLe36 : (e : ℝ) + 2 * (2 * degree2) ≤ 6 * ((degree2 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * degree2 := by exact_mod_cast heLeTwiceRadius
    linarith
  have hLogEightMulEq : Real.log (8 * (2 * H * ((degree2 : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * degree2))) ≤ Real.log (8 * (2 * H * ((degree2 : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hLogLinearLeFourEll : Real.log (2 * ((e : ℝ) + 2 * (2 * degree2))) ≤ 4 * ℓ := by linarith
  have hLogLinearNonneg : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * degree2))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * degree2)) * Real.log (2 * ((e : ℝ) + 2 * (2 * degree2))) ≤
      (6 * ((degree2 : ℝ) + 1)) * (4 * ℓ) := mul_le_mul hSumLe36 hLogLinearLeFourEll hLogLinearNonneg (by linarith)
  have hnl : ((degree2 : ℝ) + 1) * ℓ ≤ ((degree2 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hEllNonneg
  simp only [sizeLogCost]; push_cast
  linarith only [hmul, hnl]

theorem linear_term_le_log_bound (H degree2 e : ℕ) (hH : 1 ≤ H) (heLeTwiceRadius : e ≤ 2 * degree2) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * degree2)) * x ≤
      18 * (x / Real.log 2) * (((degree2 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((degree2 : ℝ) + 1))) := by
  have hRadiusNonneg : (0 : ℝ) ≤ degree2 := Nat.cast_nonneg _
  have hxB := le_div_log_two_mul_log H degree2 hH hx
  set ℓ := Real.log (2 * H * ((degree2 : ℝ) + 1)) with hℓ
  have hEllNonneg : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_height_mul_radius_succ H degree2 hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have hSumLe36 : (e : ℝ) + 2 * (2 * degree2) ≤ 6 * ((degree2 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * degree2 := by exact_mod_cast heLeTwiceRadius
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * degree2)) * x ≤ (6 * ((degree2 : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul hSumLe36 hxB hx (by linarith)
  have r2 : ((degree2 : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((degree2 : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end SaturatedHeightBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_neg_saturated_height_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.degree2 →
    -h.normalizedDegreeScore (E.sectionSubmodule e) ≤ expansionHeightBound h c E := by
  obtain ⟨supportedSet, hOneLeScale12, hnorm⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogNonneg52 : 0 ≤ Real.log supportedSet := Real.log_nonneg hOneLeScale12
  have hNormNonneg5 : 0 ≤ Real.log supportedSet / Real.log 2 := div_nonneg hLogNonneg52 hScaleAux24.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg hLogCardNonneg hScaleAux24.le
  refine ⟨2 * (Real.log supportedSet / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 heLeTwiceRadius
  obtain ⟨hw, hEProp⟩ := SupportReductionHeight.generated_and_neg_le_sum_heights h E
  have hSectionEq : E.sectionSubmodule e =
      (SupportReduction.lam E.z E.R).comap2 ((jetSymPowMatrix E.mappedLift E.R e).map (algebraMap (𝓞 L) L)) :=
    product_le_sections_eq_comap (algebraMap (𝓞 L) L) E.toData2 E.mappedLift E.cast E.one e
  have hOneLeH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hOneLeTwoHPow : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ supportedSet * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le hOneLeScale12 hOneLeTwoHPow
  have hnt : entriesBoundedBy (reg2 h.b (toF (jetSymPowMatrix E.mappedLift E.R e))) (supportedSet * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => house_jetSymPowMatrix_le E.mappedLift E.bound E.R e i j)
  have key := Ext.score_comap_lower_bound h.toExt _ hw (jetSymPowMatrix E.mappedLift E.R e) hN hnt
  have hG : h.normalizedDegreeScore ((SupportReduction.lam E.z E.R).comap2 (toF (jetSymPowMatrix E.mappedLift E.R e))) = h.normalizedDegreeScore (E.sectionSubmodule e) := by
    rw [hSectionEq]
  have hCardEqTwoRadius : Fintype.card (SupportReduction.JetIndex E.R) = 2 * E.degree2 := SupportReduction.card_jetIndex E.R
  rw [hG, hCardEqTwoRadius, Fintype.card_fin] at key
  have l1 := SaturatedHeightBound.log_height_power_bound E.H E.degree2 e E.one_le (by omega) hOneLeScale12
  have hRadiusBound := SaturatedHeightBound.tower_error_le E.H E.degree2 e E.one_le he1 heLeTwiceRadius
  have hRadiusBoundAux := SaturatedHeightBound.linear_term_le_log_bound E.H E.degree2 e E.one_le heLeTwiceRadius hLogCardNonneg
  unfold expansionHeightBound
  push_cast at key l1
  linarith only [key, hEProp, l1, hRadiusBound, hRadiusBoundAux]

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
