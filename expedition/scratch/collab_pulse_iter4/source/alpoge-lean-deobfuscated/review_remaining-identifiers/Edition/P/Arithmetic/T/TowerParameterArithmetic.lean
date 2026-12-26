/- Reading edition
Proves closure of power-of-tower bounds under sums, products and powers. Bounds transfer
costs, prime choices and growth parameters by explicit iterated exponential towers in a
base quantity quadratic in g.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.E.ExponentialTowerArithmetic

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveTranscendence.TowerBounds4

namespace TowerParameterBounds

variable {P a b u v k g x : ℕ}

theorem add_le_pow_add (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (hWitness : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem mul_le_pow_add2 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem pow_le_pow_mul (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem le_pow_tower (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ expTower h y) : a ≤ P ^ expTower h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem two_pow_le_pow_tower (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ expTower h y) : 2 ^ a ≤ P ^ expTower h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem one_le_tower_succ (h y : ℕ) : 1 ≤ expTower (h + 1) y := by
  change 1 ≤ 2 ^ expTower h y
  exact Nat.one_le_two_pow

theorem add_le_pow_tower_succ (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ expTower (h + 1) y)
    (hb : b ≤ P ^ expTower (h + 1) y') (hyz : y + 1 ≤ z) (hSuccLe8 : y' + 1 ≤ z) : a + b ≤ P ^ expTower (h + 1) z :=
  (add_le_pow_add hP ha hb (one_le_tower_succ h y) (one_le_tower_succ h y')).trans
    (Nat.pow_le_pow_right (by omega) (add_le_tower le_rfl le_rfl hyz hSuccLe8))

theorem mul_le_pow_tower_succ (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ expTower (h + 1) y)
    (hb : b ≤ P ^ expTower (h + 1) y') (hyz : y + 1 ≤ z) (hSuccLe8 : y' + 1 ≤ z) : a * b ≤ P ^ expTower (h + 1) z :=
  (mul_le_pow_add2 ha hb).trans (Nat.pow_le_pow_right (by omega) (add_le_tower le_rfl le_rfl hyz hSuccLe8))

theorem pow_le_pow_tower (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ expTower (h + 2) y) (hk : k ≤ expTower (h + 2) y')
    (hyz : y + 1 ≤ z) (hSuccLe8 : y' + 1 ≤ z) : a ^ k ≤ P ^ expTower (h + 2) z :=
  (pow_le_pow_mul ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (mul_le_tower le_rfl le_rfl hyz hSuccLe8)))

theorem tower_add_le (h a b : ℕ) : expTower (h + 1) a + expTower (h + 1) b ≤ expTower (h + 1) (a + b + 1) :=
  add_le_tower le_rfl le_rfl (by omega) (by omega)

theorem log_two_le_of_le_pow {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem transferCost_coe (N : ℕ+) (S : ℕ) : ((transferCost N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [transferCost, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem degree_factor_le_exp_log_sq {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((transferCost N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [transferCost_coe, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem pnat_combo_le_two_pow {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem base_eq_quadratic (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, importedProjectiveLevelBound, endpointCutWeight]
  ring

theorem adjustedLevel_bounds (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := base_eq_quadratic hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem tower_two_lower_bounds (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) :
    10 ^ 15 ≤ expTower 2 x ∧ (0 + 11) ^ (2 * 9) ≤ expTower 2 x := by
  have h := (adjustedLevel_bounds hX).1
  have hPowLeTower : 2 ^ 64 ≤ expTower 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨le_tower_of_height_and_base_le (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans hPowLeTower) (by norm_num) le_rfl,
    le_tower_of_height_and_base_le (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans hPowLeTower) (by norm_num) le_rfl⟩

theorem shifted_weight_le_tower_one (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : g + 1 + endpointCutWeight (g + 1) 5 ≤ expTower 1 x := by
  have e := base_eq_quadratic hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem size_le_tower_three (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : size (g + 1 + endpointCutWeight (g + 1) 5) ≤ expTower 3 x :=
  (tower_mono 2 (shifted_weight_le_tower_one hX)).trans_eq (tower_tower_eq_tower_add 1 x 2)

theorem level_eq_tower_two (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : projectiveSizeBound g = expTower 2 x := by
  rw [projectiveSizeBound, hX]
  rfl

theorem basisBound_le_tower (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : expProjectiveSizeBound g ≤ expTower 3 (x + 1) := by
  rw [expProjectiveSizeBound, level_eq_tower_two hX]
  exact two_pow_le_tower_succ (succ_le_tower_of_succ_le le_rfl le_rfl)

theorem size_cut_le_tower_five (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) (hk : k ≤ 5) :
    size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) k) ≤ expTower 5 (x + 7) := by
  have hR := basisBound_le_tower hX
  have h6 := (adjustedLevel_bounds hX).1
  generalize expProjectiveSizeBound g = R at hR ⊢
  rw [endpointCutWeight]
  have hR1 : R + 1 ≤ expTower 3 (x + 2) := succ_le_tower_of_succ_le hR le_rfl
  have hThousandLe : 1000 ≤ expTower 3 x := le_tower_of_le (by omega)
  have hm : 1000 * (R + 1) ≤ expTower 3 (x + 3) := mul_le_tower hThousandLe hR1 (by omega) (by omega)
  have hMulStep := mul_le_tower hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have hMulStepNext := mul_le_tower hMulStep hMulStep (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have hPow5LeTower : (1000 * (R + 1)) ^ 5 ≤ expTower 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ expTower 3 (x + 6) := mul_le_tower hMulStepNext hm (by omega) (by omega)
  have hPowKLeTower : (1000 * (R + 1)) ^ k ≤ expTower 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans hPow5LeTower
  have hs : R + (1000 * (R + 1)) ^ k ≤ expTower 3 (x + 7) := add_le_tower hR hPowKLeTower (by omega) (by omega)
  exact (tower_mono 2 hs).trans_eq (tower_tower_eq_tower_add 3 (x + 7) 2)

theorem prime_bound_le_tower_four (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : ((initialTransferCost g : ℕ+) : ℕ) ≤ 2 ^ expTower 4 (x + 2) := by
  rw [initialTransferCost]
  refine (degree_factor_le_exp_log_sq (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := size_le_tower_three hX
  generalize size (g + 1 + endpointCutWeight (g + 1) 5) = S at hS ⊢
  have hTowerFour : S ≤ expTower 4 x := le_tower_of_height_and_base_le hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ expTower 4 x := two_pow_le_tower_succ hS
  rw [Nat.zero_add]
  exact mul_le_tower (mul_le_tower (z := x + 1) hTowerFour h2 (by omega) (by omega)) hTowerFour (by omega) (by omega)

theorem transfer_exponent_le_tower {e S y : ℕ} (he : e ≤ expTower 6 y) (hS : S ≤ expTower 5 y) : (e + S * 2 ^ S) * S ≤ expTower 6 (y + 3) := by
  have hSLeTower : S ≤ expTower 6 y := le_tower_of_height_and_base_le hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ expTower 6 y := two_pow_le_tower_succ hS
  have h3 : S * 2 ^ S ≤ expTower 6 (y + 1) := mul_le_tower hSLeTower h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ expTower 6 (y + 2) := add_le_tower he h3 (by omega) (by omega)
  exact mul_le_tower h4 hSLeTower (by omega) (by omega)

theorem log_cost_le_tower_six (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) : Nat.log 2 (combinedTransferCost g : ℕ) ≤ expTower 6 (x + 13) := by
  have hC := prime_bound_le_tower_four hX
  have hg := (adjustedLevel_bounds hX).2.1
  have hTowerFour := size_cut_le_tower_five hX (k := 4) (by norm_num)
  have hSizeBound := size_cut_le_tower_five hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + endpointCutWeight (g + 1) 5) ≤ expTower 5 (x + 7) :=
    le_tower_of_height_and_base_le (size_le_tower_three hX) (by norm_num) (by omega)
  have hTowerMono : expTower 4 (x + 2) ≤ expTower 6 (x + 7) := le_tower_of_height_and_base_le le_rfl (by norm_num) (by omega)
  apply log_two_le_of_le_pow
  rw [combinedTransferCost]
  refine (pnat_combo_le_two_pow (g + 1) (degree_factor_le_exp_log_sq hC _) hC (degree_factor_le_exp_log_sq hC _) (degree_factor_le_exp_log_sq hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have hTransferA := transfer_exponent_le_tower hTowerMono hTowerFour
  have hTransferS5 := transfer_exponent_le_tower hTowerMono hSizeBound
  have e0 := transfer_exponent_le_tower hTowerMono hS0
  have hTowerMulLe : expTower 4 (x + 2) * (g + 1) ≤ expTower 6 (x + 8) :=
    mul_le_tower hTowerMono (le_tower_of_le (y := x) (by omega)) (by omega) (by omega)
  exact add_le_tower (add_le_tower (z := x + 12) hTransferA (add_le_tower (z := x + 11) hTowerMulLe hTransferS5 (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem size_le_tower_six (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) :
    size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3) + 2 * Nat.log 2 (combinedTransferCost g : ℕ) + 4 ≤ expTower 6 (x + 16) := by
  have h6 := (adjustedLevel_bounds hX).1
  have h1 : size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3) ≤ expTower 6 (x + 7) :=
    le_tower_of_height_and_base_le (size_cut_le_tower_five hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (combinedTransferCost g : ℕ) ≤ expTower 6 (x + 14) :=
    mul_le_tower (le_tower_of_le (y := x) (by omega)) (log_cost_le_tower_six hX) (by omega) (by omega)
  have h3 := add_le_tower h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact add_le_tower h3 (le_tower_of_le (by omega) : 4 ≤ expTower 6 x) (by omega) (by omega)

theorem two_pow_level_le_tower (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) (n : ℕ) :
    2 ^ (adjustedLevel g n + 1) ≤ (n + 2) ^ expTower 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hLogPowLe : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (adjustedLevel_bounds hX).1; omega
  rw [adjustedLevel, level_eq_tower_two hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (two_pow_le_pow_tower h2 le_rfl) hLogPowLe).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (add_le_tower (h := 1) le_rfl (le_tower_of_le hx) le_rfl le_rfl)

theorem growth_power_le_tower (hF : FourPointHypotheses.GrowthIterationProperties) (hX : importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] g (adjustedLevel g n) + 1) ^ 5 ≤ (n + 2) ^ expTower 2 (x + 10) := by
  obtain ⟨h6, hg, -⟩ := adjustedLevel_bounds hX
  obtain ⟨bound, hE⟩ := tower_two_lower_bounds hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ adjustedLevel g n ≤ (n + 2) ^ expTower 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (two_pow_level_le_tower hX n)
  have hG := (hF 0).2.1 9 (2 ^ adjustedLevel g n)
  rw [powerDegreeBound]
  generalize 2 ^ adjustedLevel g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (FourPointHypotheses.baseGrowth 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ expTower 2 x := fun h => le_pow_tower hP (le_tower_of_le h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ expTower 2 (x + 2) := by
    rw [Nat.zero_add]
    exact add_le_pow_tower_succ (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ expTower 2 (x + 3) := hG.trans (pow_le_pow_tower (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ expTower 2 (x + 4) := mul_le_pow_tower_succ (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ expTower 2 (x + 5) :=
    add_le_pow_tower_succ (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ expTower 2 (x + 6) := mul_le_pow_tower_succ (h := 1) hP hβ h4 (by omega) (by omega)
  have hSumLePow : g + B * (1 + B * F) ≤ (n + 2) ^ expTower 2 (x + 7) :=
    add_le_pow_tower_succ (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ expTower 2 (x + 8) :=
    add_le_pow_tower_succ (h := 1) hP hSumLePow (hT (by omega)) (by omega) (by omega)
  have hSumPowLe : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ expTower 2 (x + 9) :=
    pow_le_pow_tower (h := 0) hP h7 (le_tower_of_le (by omega) : 5 ≤ expTower 2 x) (by omega) (by omega)
  exact mul_le_pow_tower_succ (h := 1) hP (le_pow_tower hP bound) hSumPowLe (by omega) (by omega)

theorem cube_le_tower_one {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ expTower 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end TowerParameterBounds

open TowerParameterBounds in
theorem tower_parameter_bounds : ExplicitTowerBounds.TowerParameterBounds := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ expTower 6 (x + 16) := size_le_tower_six hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨h6, -, hXSpec⟩ := adjustedLevel_bounds hX
  have hOnePowX : 1 ≤ (n + 2) ^ expTower 2 x := le_pow_tower hP (one_le_tower_succ 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := growth_power_le_tower hF hX n
    have hr := hXSpec g le_rfl
    rw [finalTowerBound, atlasTowerBound]
    generalize 10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] g (adjustedLevel g n) + 1) ^ 5 = A at hA ⊢
    have hB : expTower 3 (x + 16) ≤ (n + 2) ^ expTower 2 (x + 16) := two_pow_le_pow_tower hP le_rfl
    have hc3 : c ≤ expTower 3 (expTower 3 (x + 16)) := hc.trans_eq (tower_tower_eq_tower_add 3 (x + 16) 3).symm
    have hs : A + expTower 3 (x + 16) + 1 ≤ (n + 2) ^ expTower 2 (x + 18) :=
      add_le_pow_tower_succ (h := 1) hP (add_le_pow_tower_succ (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) hOnePowX
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc expTower 3 A + c ≤ expTower 3 A + expTower 3 (expTower 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ expTower 3 (A + expTower 3 (x + 16) + 1) := tower_add_le 2 _ _
      _ ≤ _ := tower_mono 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_mono 2 hx)))
  · have hr := hXSpec (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ expTower 2 y := two_pow_le_tower_succ (cube_le_tower_one (by omega))
    have hβ : 2 ^ (adjustedLevel g n + 1) ≤ (n + 2) ^ expTower 2 (y + 1) :=
      (two_pow_level_le_tower hX n).trans (Nat.pow_le_pow_right (by omega) (tower_mono 2 (by omega)))
    have hdc : (d + 1) * c ≤ expTower 6 (y + 17) :=
      mul_le_tower (le_tower_of_le (y := y) (by omega)) (hc.trans (tower_mono 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : expTower 3 (y + 17) ≤ (n + 2) ^ expTower 2 (y + 17) := two_pow_le_pow_tower hP le_rfl
    have hOnePowY : 1 ≤ (n + 2) ^ expTower 2 y := le_pow_tower hP (one_le_tower_succ 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [tangentMinorTowerBound, atlasTowerBound]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize adjustedLevel g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ expTower 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact pow_le_pow_tower (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + expTower 3 (y + 17) + 1 ≤ (n + 2) ^ expTower 2 (y + 19) :=
      add_le_pow_tower_succ (h := 1) hP (add_le_pow_tower_succ (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) hOnePowY
        (by omega) (by omega)
    have e : expTower 4 (2 ^ u * (β + 1)) = expTower 3 (2 ^ (2 ^ u * (β + 1))) := (tower_tower_eq_tower_add 1 _ 3).symm
    calc expTower 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ expTower 3 (2 ^ (2 ^ u * (β + 1))) + expTower 3 (expTower 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (tower_tower_eq_tower_add 3 (y + 17) 3).symm)
      _ ≤ expTower 3 (2 ^ (2 ^ u * (β + 1)) + expTower 3 (y + 17) + 1) := tower_add_le 2 _ _
      _ ≤ _ := tower_mono 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_mono 2 hy)))
  · rw [atlasTowerBound, uniformTowerBound]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ expTower 2 (10 ^ 11 * s) := le_tower_of_le (by linarith)
    have hm : (g + 1) * expTower 2 (10 ^ 11 * s) ≤ expTower 2 (10 ^ 11 * s + 1) :=
      mul_le_tower (h := 0) hY le_rfl le_rfl le_rfl
    have hSLe : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ expTower 2 (10 ^ 11 * s) ≤ expTower 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ expTower 2 (10 ^ 12 * s)
      calc (g + 2) ^ expTower 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ expTower 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * expTower 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ expTower 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (tower_mono 2 hSLe))
    exact (tower_mono 3 h3).trans_eq (tower_tower_eq_tower_add 3 _ 3)

end ArithmeticCore.ExplicitTowerBounds
