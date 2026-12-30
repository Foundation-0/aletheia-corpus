import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.FieldStatement

open NumberField Module
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance

namespace Threshold

theorem log_placeRadius (F : Type) [Field F] [NumberField F] :
    Real.log (placeRadius F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDisc F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold placeRadius
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem placeRadius_pos (F : Type) [Field F] [NumberField F] : 0 < placeRadius F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold placeRadius
  positivity

end Threshold

open Threshold in
theorem thresholdNumbers (h : ThresholdLaws) : ThresholdNumbers := by
  intro F _ _ B k J hk hJ
  obtain ⟨hb, hmono, -, hlow, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (balancedDegreeBound k) := Nat.cast_nonneg _
  have hq : (balanceBound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (balancedDegreeBound k) + 1) := by
    simp only [balanceBound, balancedDegreeBound]
    push_cast
    ring
  have hq1 : 100 * ((B (balancedDegreeBound k) : ℝ) + 1) ≤ balanceBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (balancedDegreeBound k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2 : 100 * (k : ℝ) ≤ balanceBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hQ1 : 1 ≤ balanceBound B k := by
    have : (1 : ℝ) ≤ balanceBound B k := by linarith
    exact_mod_cast this
  have hlowQ := hlow (balanceBound B k) 1 hQ1
  rw [pow_one] at hlowQ
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDisc F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDisc F ≤ (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    nlinarith
  have hqP : (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤ J := by
    linarith
  have hPq : 100 * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
      (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0 : 0 < J := by linarith
  have hμ := placeRadius_pos F
  have hlogμ := log_placeRadius F
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * placeRadius F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1 : Real.log (9 * placeRadius F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDisc F) := Real.one_le_exp hb
    unfold placeRadius
    nlinarith
  · have hle : B (balancedDegreeBound k) ≤ balanceBound B k := by
      have : (B (balancedDegreeBound k) : ℝ) ≤ balanceBound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (balancedDegreeBound k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
        (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
        (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end AbcNumberFields.DegreeFree.Homog.Balance
