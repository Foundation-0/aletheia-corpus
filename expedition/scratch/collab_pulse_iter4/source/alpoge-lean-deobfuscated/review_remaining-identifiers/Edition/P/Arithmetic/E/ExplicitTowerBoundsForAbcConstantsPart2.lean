/- Reading edition
Combines tower estimates for intermediate constants to derive ninefold and tenfold tower
bounds from the corresponding height and natural number inequalities.
-/

import P.AdditionalResults.E.ExplicitAbcTowerBounds
import P.Arithmetic.C.ConditionalEffectiveAbcConstructionPart2

namespace ArithmeticCore.E
open HeightElimination StatementData

namespace TowerArith

theorem tower_add_le_tower_add_input (h y c : ℕ) : expTower h y + c ≤ expTower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ expTower h y := Nat.two_pow_pos _
    rw [expTower, pow_add]
    nlinarith

theorem tower_mono10 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : expTower h y ≤ expTower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le_tower_add_input h y c)

theorem le_tower (h y : ℕ) : y ≤ expTower h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_le_tower_add_input h 0 y)

def ImportedBelow (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ expTower h (y + c)

variable {h y c c' a b : ℕ}

theorem ImportedBelow.mono (ha : ImportedBelow h y c a) (hc : c ≤ c') : ImportedBelow h y c' a :=
  ha.trans (tower_mono10 (h + 2) (Nat.add_le_add_left hc y))
theorem ImportedBelow.of_le2 (ha : ImportedBelow h y c a) (hb : b ≤ a) : ImportedBelow h y c b := hb.trans ha
theorem tower_bound_of_le_two_pow (ha : a ≤ 2 ^ (y + c)) : ImportedBelow h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower (h + 1) _))
theorem tower_bound_of_le_two_pow_twenty (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : ImportedBelow h y 0 a :=
  tower_bound_of_le_two_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem ImportedBelow.pow (ha : ImportedBelow h y c a) (e : ℕ) : ImportedBelow h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_add_le_tower_add_input h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem ImportedBelow.mul (ha : ImportedBelow h y c a) (hb : ImportedBelow h y c' b) : ImportedBelow h y (max c c' + 2) (a * b) :=
  (ImportedBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem ImportedBelow.add (ha : ImportedBelow h y c a) (hb : ImportedBelow h y c' b) : ImportedBelow h y (max c c' + 2) (a + b) := by
  refine (ImportedBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem ImportedBelow.exp (ha : ImportedBelow h y c a) : ImportedBelow (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem ImportedBelow.up (ha : ImportedBelow h y c a) : ImportedBelow (h + 1) y c a := ha.exp.of_le2 Nat.lt_two_pow_self.le
theorem ImportedBelow.pow_of_lower_tower_bound (ha : ImportedBelow (h + 1) y c a) (hb : ImportedBelow h y c' b) : ImportedBelow (h + 1) y (max c c' + 2) (a ^ b) :=
  (ImportedBelow.mul (a := 2 ^ 2 ^ expTower h (y + c)) le_rfl hb).exp.of_le2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem ImportedBelow.absorb_shift (ha : ImportedBelow h y c a) : ImportedBelow h (y + c) 0 a := ha
theorem ImportedBelow.restore_shift (ha : ImportedBelow h (y + c) c' a) : ImportedBelow h y (c + c') a := by
  rwa [ImportedBelow, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : ImportedBelow h y 0 k)
include hy hk

theorem block_size_tower_bound : ImportedBelow h y 30 (importedBlockSize k) := by
  have n := @tower_bound_of_le_two_pow_twenty h y hy
  have hkAddOne := hk.add (n 1)
  have hkAddTwo := hk.add (n 2)
  exact (((n 32).mul (hkAddOne.pow 2)).mul (((((n 128).mul (hkAddTwo.pow 2)).mul (hkAddTwo.pow 5)).add ((n 16).mul (hkAddTwo.pow 5))).add
    ((n 16).mul (hkAddOne.pow 3)))).mono (by decide)

theorem diagonal_comparison_tower_bound : ImportedBelow (h + 1) y 80 (UniformDimensionBounds.importedComparisonConstantDiagonal k) := by
  have n₀ := @tower_bound_of_le_two_pow_twenty h y hy
  have n := @tower_bound_of_le_two_pow_twenty (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).pow_of_lower_tower_bound b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).pow_of_lower_tower_bound ((n₀ 25).add b₀)).mul (E.pow_of_lower_tower_bound (b₀.add (n₀ 2)))).pow_of_lower_tower_bound ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.pow_of_lower_tower_bound ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem rule_threshold_tower_bound : ImportedBelow (h + 3) y 100 (importedConstantM UniformDimensionBounds.importedComparisonConstantDiagonal importedAuxiliaryConstant k) := by
  have n := @tower_bound_of_le_two_pow_twenty (h + 1) y hy
  have D := (diagonal_comparison_tower_bound (le_add_right hy) ((tower_bound_of_le_two_pow_twenty hy 20).mul (hk.pow 4)).absorb_shift).restore_shift
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem integer_vanishing_tower_bound : ImportedBelow (h + 6) y 130 (importedConstantZero k) := by
  have n := @tower_bound_of_le_two_pow_twenty (h + 6) y hy
  have S : ImportedBelow (h + 3) y 12 (ConstantTuple2.importedConstantSizeC (1000 * k ^ 8)) :=
    (((tower_bound_of_le_two_pow_twenty hy 1000).mul (hk.pow 8)).add (tower_bound_of_le_two_pow_twenty hy 4)).exp.exp.exp.mono (by decide)
  have M := (rule_threshold_tower_bound (le_add_right hy) S.absorb_shift).restore_shift
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem iterated_quadratic_step_add_one_le_pow (S N : ℕ) : LocalCertificateExistence.iteratedQuadraticStep S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [LocalCertificateExistence.iteratedQuadraticStep]
  | succ S ih =>
    rw [LocalCertificateExistence.iteratedQuadraticStep, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [LocalCertificateExistence.quadraticStep, LocalCertificateExistence.iteratedQuadraticStep]
    nlinarith

theorem height_constant_shifted_tower_bound (d t : ℕ) : ImportedBelow 7 (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t) 300 (explicitTotalBound d t) := by
  have e : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = 100 * exponentR d t := by rw [certificateScaleIndex, exponentR, LocalCertificateExistence.extendedOffset_eq_fifty_four]; ring
  have h1 := two_le_deg_param d t
  have h2 := eight_mul_degree_le_exponent d t
  rw [explicitTotalBound, totalBound, encodedLevelBound, auxiliaryBound4]
  generalize certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = l at e ⊢
  generalize exponentR d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 l hy
  have n := @tower_bound_of_le_two_pow_twenty 1 l hy
  have L : ImportedBelow 0 l 0 l := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have R : ImportedBelow 0 l 0 r := L.of_le2 (by omega)
  have D : ImportedBelow 0 l 0 d := L.of_le2 (by omega)
  have m0 : 2 * LocalCertificateExistence.basePowerFourBound l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [LocalCertificateExistence.basePowerFourBound, LocalCertificateExistence.powerFourBound, LocalCertificateExistence.baseOffset, pow_succ]
    omega
  have M : ImportedBelow 0 l 8 (LocalCertificateExistence.basePowerFourBound l) := tower_bound_of_le_two_pow (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : ImportedBelow 0 l 8 (2 ^ (2 * LocalCertificateExistence.basePowerFourBound l)) := Nat.pow_le_pow_right two_pos m0
  have κ : ImportedBelow 1 l 30 (LocalCertificateExistence.auxiliaryDegreeBound l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (LocalCertificateExistence.growthBound5 + 2) (by decide))))).add (n₀ 1)).up.pow_of_lower_tower_bound S).of_le2 (iterated_quadratic_step_add_one_le_pow _ _)).mono
      (by decide)
  have K : ImportedBelow 1 l 40 (requiredDegree d r LocalCertificateExistence.mul_integer_log_height_zero_le2 l (LocalCertificateExistence.basePowerFourBound l) (LocalCertificateExistence.auxiliaryDegreeBound l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ LocalCertificateExistence.mul_integer_log_height_zero_le2 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).pow_of_lower_tower_bound (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (block_size_tower_bound (le_add_right hy) K.absorb_shift).restore_shift
  have B := (integer_vanishing_tower_bound (le_add_right hy) O.absorb_shift).restore_shift
  have C : ImportedBelow 0 l 20 (r * F.auxParamThreshold d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @tower_bound_of_le_two_pow_twenty 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem extended_offset_add_le (d t : ℕ) : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = 8800 * (2 ^ d * (t + 2)) := by rw [certificateScaleIndex, LocalCertificateExistence.extendedOffset_eq_fifty_four]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end TowerArith
open TowerArith

theorem height_constant_le_ninefold_tower (d n : ℕ) : explicitTotalBound d n ≤ expTower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (height_constant_shifted_tower_bound d n) (tower_mono10 9 ((Nat.add_le_add_left (by decide) _).trans (extended_offset_add_le d n)))

theorem abc_constant_le_tenfold_tower (n : ℕ) : baseKernel n ≤ expTower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : ImportedBelow 8 (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 1 n) 2 3 := tower_bound_of_le_two_pow (by rw [pow_add]; have := Nat.two_pow_pos (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 1 n); omega)
  exact le_trans ((h3.pow_of_lower_tower_bound (height_constant_shifted_tower_bound 1 n)).mono (c' := 302) (by decide)) (tower_mono10 10 (extended_offset_add_le 1 n))

theorem uniform_ninefold_of_height_bounds (h : ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (explicitTotalBound d n)) : FieldAbcWithNineLevels := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (height_constant_le_ninefold_tower d n)) (zero_le_one.trans (one_le_lD2 F))))

theorem abc_tenfold_of_natural_bounds (h : ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (baseKernel n)) : AbcWithTenLevels := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (abc_constant_le_tenfold_tower n)) (by positivity))

end ArithmeticCore.E
