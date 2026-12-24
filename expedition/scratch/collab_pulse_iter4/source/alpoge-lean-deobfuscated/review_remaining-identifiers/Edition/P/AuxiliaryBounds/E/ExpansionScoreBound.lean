/- Reading edition
Gives a constant c such that the Frobenius score of the expansion at twice the total
radius dominates minus the summed vertex scores, up to a quadratic logarithmic error.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.S.SupportReductionHeightEstimate
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace ExpansionScoreBound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem score_expansion_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k),
    -∑ v, h.negativeDegreeIntegral (E.z v) - c * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * (E.degree2 + 1)) ≤ h.normalizedDegreeScore (E.sectionSubmodule (2 * E.degree2)) := by
  obtain ⟨normConstant, hNormConstantLarge, hnorm⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  set K0 : ℝ := 2 * Real.log normConstant + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have hLogConstNonneg : 0 ≤ Real.log normConstant := Real.log_nonneg hNormConstantLarge
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogTwelveNonneg : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hKZeroNonneg : 0 ≤ K0 := by rw [hK0]; linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg hKZeroNonneg hLogTwoPos.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.degree2 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.degree2 + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have hXNonneg : 0 ≤ X := le_trans hLogTwoPos.le hX2
  obtain ⟨hSupportLeft, hSupportRight⟩ := SupportReductionHeight.generated_and_neg_le_sum_heights h E
  have hProductEqComap : E.sectionSubmodule (2 * E.degree2) = (SupportReduction.lam E.z E.R).comap2 (toF (jetSymPowMatrix E.mappedLift E.R (2 * E.degree2))) :=
    product_le_sections_eq_comap (algebraMap (𝓞 L) L) E.toData2 E.mappedLift (fun v => E.cast v) E.one (2 * E.degree2)
  have hEntryHouseLe : ∀ i j, NumberField.house ((jetSymPowMatrix E.mappedLift E.R (2 * E.degree2) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.degree2 - 1) :=
    fun i j => house_jetSymPowMatrix_le E.mappedLift (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.degree2) i j
  have hN1 : (1 : ℝ) ≤ normConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2 - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.degree2 - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.score_comap_lower_bound h.toExt (SupportReduction.lam E.z E.R) hSupportLeft (jetSymPowMatrix E.mappedLift E.R (2 * E.degree2)) hN1
    (hnorm (jetSymPowMatrix E.mappedLift E.R (2 * E.degree2)) _ hEntryHouseLe)
  have hcard : Fintype.card (SupportReduction.JetIndex E.R) = 2 * E.degree2 := SupportReduction.card_jetIndex _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [hProductEqComap]
  have hLogHeightPowLe : Real.log (normConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2 - 1)) ≤ Real.log normConstant + 2 * (E.degree2 : ℝ) * X := by
    have hTwoHPos : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ hTwoHPos.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log hTwoHPos (by nlinarith)
    have hLogTwoHNonneg : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.degree2 - 1 : ℕ) : ℝ) ≤ 2 * (E.degree2 : ℝ) := by
      have : 2 * E.degree2 - 1 ≤ 2 * E.degree2 := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.degree2 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hSixRadiusBound : sizeLogCost (2 * E.degree2 + 2 * (2 * E.degree2)) ≤ 6 * (E.degree2 : ℝ) * (Real.log 12 + X) := by
    unfold sizeLogCost
    have he : ((2 * E.degree2 + 2 * (2 * E.degree2) : ℕ) : ℝ) = 6 * (E.degree2 : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.degree2 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.degree2 : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have hRadiusLogProductBound : 2 * (E.degree2 : ℝ) * Real.log (normConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2 - 1)) ≤
      2 * (E.degree2 : ℝ) * (Real.log normConstant + 2 * (E.degree2 : ℝ) * X) :=
    mul_le_mul_of_nonneg_left hLogHeightPowLe (by positivity)
  have hRadiusLeSq : (E.degree2 : ℝ) ≤ (E.degree2 : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.degree2 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast h0
      nlinarith
  have hKZeroLeScaled : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ hLogTwoPos.ne'] at this
  have hRadiusKZeroBound : (E.degree2 : ℝ) * K0 ≤ (E.degree2 : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right hRadiusLeSq hKZeroNonneg) (mul_le_mul_of_nonneg_left hKZeroLeScaled (by positivity))
  have G2 : (E.degree2 : ℝ) * X ≤ (E.degree2 : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right hRadiusLeSq hXNonneg
  have hRadiusLogSumBound : (E.degree2 : ℝ) * Real.log 12 * 18 + (E.degree2 : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.degree2 : ℝ) * Real.log normConstant * 2 = (E.degree2 : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [hRadiusLogProductBound, hSixRadiusBound, hRadiusKZeroBound, G2, hRadiusLogSumBound, hSupportRight, hcomap]

end ExpansionScoreBound
end ZeroEstimates.Field
