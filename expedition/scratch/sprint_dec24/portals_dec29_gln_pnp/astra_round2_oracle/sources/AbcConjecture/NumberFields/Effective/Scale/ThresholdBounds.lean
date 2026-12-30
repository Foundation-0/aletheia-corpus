import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.NumberFields.Effective.ScaleStructure.ThresholdBound

namespace AbcNumberFields.E.Scale
open AbcNumberFields.E

theorem hundred_mul_cube_le_two_pow (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem hundred_mul_cube_pow_le_two_pow (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hundred_mul_cube_le_two_pow m) k

theorem two_mul_hundred_mul_cube_pow_le (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (hundred_mul_cube_pow_le_two_pow m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_preF_eq (m : ℕ) : Real.log (preF m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [preF, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem threshold_condition_stage : ThresholdCondition := by
  intro n m J hnm hJ
  have hP : (0 : ℝ) < (preF m : ℝ) := by
    have : 0 < preF m := by unfold preF; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (AbcNumberFields.E.ScaleData.fWLePreF n m hnm)).trans hJ, ?_, ?_⟩
  · have hlog : Real.log (preF m : ℝ) ≤ Real.log J := Real.log_le_log hP hJ
    rw [log_preF_eq] at hlog
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast two_mul_hundred_mul_cube_pow_le m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have hX0 : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR hA0 hlog
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR hX0 ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl hA0
      _ ≤ Real.log J := hlog
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold preF
    exact (hundred_mul_cube_pow_le_two_pow m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem thresholdConditionReduction_holds : ThresholdConditionReduction := fun _ => threshold_condition_stage

end AbcNumberFields.E.Scale
