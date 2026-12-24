/- Reading edition
Uses monotonicity and primitive recursiveness of iterated power towers to derive explicit
abc-type inequalities and height–conductor bounds with tower-shaped constants, including
computable effective versions.
-/

import P.Arithmetic.E.ExplicitAbcAndPrimeSelectionBoundsPart2
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import P.AdditionalResults.Q.QuadrupleAbcAndTripleHeightTowers
import P.AdditionalResults.M.MillionScaleAbcAndHeightBounds
import P.AdditionalResults.A.AbcTripleTowerAndLogGap

namespace ArithmeticCore.PolyBounds2
open StatementData

theorem tower_le_tower_of_le {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : expTower h x ≤ expTower h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.TowerArith.tower_mono10 h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem tower_primrec2 (h : ℕ) : Primrec (expTower h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem height_conductor_bound_mono {d : ℕ} {ε A A' : ℝ} (h : FieldInequalityAt d ε A) (hA : A ≤ A') : FieldInequalityAt d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (HeightElimination.one_le_lD2 F))))

theorem abc_tower_of_linear_input {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : AbcInequalityAt (1 / (n + 1)) (expTower h x : ℕ) :=
  fun a b c ha hb hab e => (rational_abc n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (tower_le_tower_of_le hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem height_conductor_bound_tower {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : FieldInequalityAt d (1 / (t + 1)) (expTower h (c * 2 ^ d * (t + 2)) : ℕ) :=
  height_conductor_bound_mono (explicit_number_field_abc d t) (Nat.cast_le.2 (tower_le_tower_of_le hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem abc_triple_tower_thirty_six : AbcTripleTowerThirtySix := fun n => abc_tower_of_linear_input n le_rfl (by omega)
theorem abc_triple_tower_million : AbcTripleTowerMillion := fun n => abc_tower_of_linear_input n le_rfl (by omega)
theorem abc_quadruple_tower : AbcQuadrupleTower := fun n => abc_tower_of_linear_input n (by norm_num) (by omega)
theorem abc_tenfold_tower : AbcWithTenLevels := fun n => abc_tower_of_linear_input n (by norm_num) (by omega)
theorem effective_abc : EffectiveAbc :=
  ⟨fun n => expTower 3 (12 * n + 90), ((tower_primrec2 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, rational_abc⟩
theorem abc_triple_log_gap_thirty_six : AbcTripleLogGapThirtySix := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (logarithmic_gap a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem height_double_tower_half_million : HeightDoubleTowerHalfMillion := fun d t => height_conductor_bound_tower d t le_rfl (by norm_num)
theorem height_conductor_triple_tower : HeightConductorTripleTower := fun d t => height_conductor_bound_tower d t (by norm_num) (by norm_num)
theorem uniform_ninefold_tower : FieldAbcWithNineLevels := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact height_conductor_bound_tower d t (by norm_num) (by norm_num)
theorem effective_uniform_abc : EffectiveUniformAbc := by
  have pow : Primrec fun d : ℕ => 2 ^ d := tower_primrec2 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => expTower 2 (c * 2 ^ d * (t + 2)) :=
    (tower_primrec2 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, explicit_number_field_abc⟩
theorem weak_effective_uniform_abc : WeakEffectiveUniformAbc :=
  let ⟨A, hA, h⟩ := effective_uniform_abc
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem uniform_number_field_abc : Uniform3 := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (explicit_number_field_abc d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logarithmic_radical_nonneg x)) le_rfl)⟩

end ArithmeticCore.PolyBounds2
