/- Reading edition
Bounds the scaled logarithmic size by an exponential and the resulting size by a double
exponential using explicit polynomial and power estimates.
-/

import P.Arithmetic.E.ExplicitTowerGrowthConstantsPart2
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstantsPart2

namespace ArithmeticCore.TowerConstants2
open E HeightElimination E.TowerArith

def ScaledLogSizeBounds : Prop := ∀ d t : ℕ, 1 ≤ rectangleParameter d t ∧ rectangleParameter d t ≤ 2 ^ (HeightElimination.certificateScaleIndex E.LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * rectangleParameter d t)

theorem imported_below_pow_of_le_two_pow {y c a b j : ℕ} (ha : ImportedBelow 0 y c a) (hb : b ≤ 2 ^ j) : ImportedBelow 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem base_power_four_add_one_bounds (l : ℕ) : l ≤ LocalCertificateExistence.basePowerFourBound l + 1 ∧ LocalCertificateExistence.basePowerFourBound l + 1 ≤ 2 ^ (l + 7) := by
  have e : LocalCertificateExistence.basePowerFourBound l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [LocalCertificateExistence.basePowerFourBound, LocalCertificateExistence.powerFourBound, LocalCertificateExistence.baseOffset, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem quadratic_mul_degree_le_two_pow {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem growth_bound_below_triple_scale {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : LocalCertificateExistence.basePowerFourBound l + 1 = S) :
    ImportedBelow 0 (S + 2 * S) 40 (requiredDegree d r LocalCertificateExistence.mul_integer_log_height_zero_le2 l (LocalCertificateExistence.basePowerFourBound l) (LocalCertificateExistence.auxiliaryDegreeBound l)) := by
  have hLLeS : l ≤ S := hS ▸ (base_power_four_add_one_bounds l).1
  have small : ∀ {y a : ℕ}, a ≤ y → ImportedBelow 0 y 0 a := fun h => tower_bound_of_le_two_pow (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 S (by omega)
  have n := @tower_bound_of_le_two_pow_twenty 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small hLLeS).add (n₀ (LocalCertificateExistence.growthBound5 + 2) (by decide))))).add (n₀ 1)
  have κ : ImportedBelow 0 (S + 2 * S) 20 (LocalCertificateExistence.auxiliaryDegreeBound l + 1) :=
    ((imported_below_pow_of_le_two_pow N (Nat.pow_le_pow_right two_pos (show 2 * LocalCertificateExistence.basePowerFourBound l ≤ 2 * S by omega))).of_le2
      (iterated_quadratic_step_add_one_le_pow _ _)).mono (by decide)
  have P : ImportedBelow 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    imported_below_pow_of_le_two_pow ((n₀ 8).mul (small (hd.trans hLLeS)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : ImportedBelow 0 (S + 2 * S) 0 d := small (by omega)
  have R : ImportedBelow 0 (S + 2 * S) 0 r := small (by omega)
  have L : ImportedBelow 0 (S + 2 * S) 0 l := small (by omega)
  have M : ImportedBelow 0 (S + 2 * S) 0 (LocalCertificateExistence.basePowerFourBound l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n LocalCertificateExistence.mul_integer_log_height_zero_le2 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem number_field_reduction_bound_pos (k : ℕ) : 0 < importedBlockSize k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem scaled_log_size_bounds : ScaledLogSizeBounds := by
  intro d t
  have e : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = 100 * exponentR d t := by rw [certificateScaleIndex, exponentR, LocalCertificateExistence.extendedOffset_eq_fifty_four]; ring
  have h1 := two_le_deg_param d t
  have h2 := eight_mul_degree_le_exponent d t
  rw [rectangleParameter, size, encodedLevelBound]
  generalize certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = l at e ⊢
  generalize exponentR d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := base_power_four_add_one_bounds l
  have K := growth_bound_below_triple_scale (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (block_size_tower_bound (by omega) K.absorb_shift).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ quadratic_mul_degree_le_two_pow (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), number_field_reduction_bound_pos _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end ArithmeticCore.TowerConstants2
