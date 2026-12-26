/- Reading edition
Elementary natural-number estimates on iterated powers of two show that a doubled log plus
doubled bound at a tower of a genus polynomial is dominated by the bound at a larger
tower.
-/

import P.Arithmetic.M.MinorBoundQuotientStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (expTower)

private theorem tower_succ (h x : ℕ) : expTower (h + 1) x = 2 ^ expTower h x := rfl

private theorem tower_monotone3 : ∀ h : ℕ, Monotone (expTower h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [tower_succ, tower_succ]
    exact Nat.pow_le_pow_right (by norm_num) (tower_monotone3 h hab)

private theorem le_tower : ∀ h x : ℕ, x ≤ expTower h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [tower_succ]
    exact (le_tower h x).trans (Nat.lt_two_pow_self).le

private theorem four_mul_tower_three_succ_le {x : ℕ} (hx : 1 ≤ x) : 4 * (expTower 3 x + 1) ≤ expTower 3 (x + 1) := by
  have h3 : expTower 3 (x + 1) = 2 ^ (expTower 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : expTower 3 x = 2 ^ expTower 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ expTower 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : expTower 2 x + 3 ≤ expTower 2 x ^ 2 := by nlinarith
  have hPowAddThreeLePowSquare : 2 ^ (expTower 2 x + 3) ≤ 2 ^ expTower 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ expTower 2 x := Nat.one_le_two_pow
  rw [pow_add] at hPowAddThreeLePowSquare
  rw [h3, h2]
  norm_num at hPowAddThreeLePowSquare
  linarith

private theorem cube_succ_le_of_le_five_mul {u v : ℕ} (h : u ≤ 5 * v) (hWitness : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ hWitness
  nlinarith

private theorem scaled_succ_le_of_le_pow_five_mul {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem genus_poly_succ_le_pow_thirty (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have hWitness : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := cube_succ_le_of_le_five_mul ha hWitness
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact scaled_succ_le_of_le_pow_five_mul hc (Nat.one_le_pow _ _ (by omega))

private theorem le_genus_poly_bound (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem four_mul_tower_genus_bound_le (g : ℕ) :
    4 * (expTower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ expTower 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (four_mul_tower_three_succ_le hx).trans (tower_monotone3 3 (genus_poly_succ_le_pow_thirty g))

private theorem bound_le_mono_and_four_mul (hS : heightScaleProperties) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ parameterBound4 B F) ∧ (∀ B B' : ℕ, B ≤ B' → parameterBound4 B F ≤ parameterBound4 B' F) ∧
      ∀ B : ℕ, 4 * parameterBound4 B F ≤ parameterBound4 (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem log_add_two_bound_le_of_four_mul (hS : heightScaleProperties) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * parameterBound4 c F ≤ parameterBound4 C F := by
  obtain ⟨hInitialBound, hmono, hmul⟩ := bound_le_mono_and_four_mul hS F
  have hLogLeSucc : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := hInitialBound c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem log_add_two_bound_tower_le (hS : heightScaleProperties) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * parameterBound4 (expTower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      parameterBound4 (expTower 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  log_add_two_bound_le_of_four_mul hS (Nat.add_le_add_right (hn.trans ((le_genus_poly_bound g).trans (le_tower 3 _))) 1)
    (four_mul_tower_genus_bound_le g) F

end ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
