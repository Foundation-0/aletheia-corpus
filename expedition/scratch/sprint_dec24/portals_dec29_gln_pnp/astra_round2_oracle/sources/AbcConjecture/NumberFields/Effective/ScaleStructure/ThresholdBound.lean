import AbcConjecture.NumberFields.Effective.ScaleStructure.ThresholdStatement

namespace AbcNumberFields.E.ScaleData
open AbcNumberFields.E

theorem threshold_exponent_le (n : ℕ) : ScaleNatParameter 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : mW 2000 n ≤ 2001 * A := by
    unfold mW
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have h1755 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have a11 : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have b11 : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at a11
  rw [pow_zero] at b11
  have hb : bW 2000 n ≤ 2023 * A ^ 11 := by
    unfold bW
    omega
  have hc : cW n = 1729 * A := by unfold cW; rw [hA]
  have hbc : bW 2000 n * cW n ≤ 3497767 * A ^ 12 := by
    calc bW 2000 n * cW n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have a12 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have c12 : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have b12 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at a12
  rw [pow_zero] at b12
  have hC : ScaleConstant₂ 2000 n ≤ 3497767 * A ^ 12 := by
    unfold ScaleConstant₂
    exact max_le hbc (by omega)
  have hK : ExponentBound₂ 2000 n ≤ 7016064 * A ^ 12 := by
    unfold ExponentBound₂
    omega
  have hK2 : ExponentBound₂ 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc ExponentBound₂ 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : mW 2000 n + 1 ≤ 2002 * A := by omega
  have hm3 : (mW 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (mW 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have a24 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have d24 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have e24 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have b24 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at a24
  rw [pow_zero] at b24
  unfold ScaleNatParameter
  norm_num at hK2 hm3 ⊢
  omega

theorem fWLePreF : ScaleThresholdLe := by
  intro n m hnm
  unfold AuxiliaryScaleConstant preF
  have h2 : 2 * ScaleNatParameter 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := threshold_exponent_le n
    calc 2 * ScaleNatParameter 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ ScaleNatParameter 2000 n ≤ 4 ^ ScaleNatParameter 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * ScaleNatParameter 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2

end AbcNumberFields.E.ScaleData
