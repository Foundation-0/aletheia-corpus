import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.StabiliserLargeOrbit

noncomputable section

def kk (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem kk_nonneg_of_nonneg (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ kk A B m := by
  unfold kk
  positivity

theorem Kc_mul_le_mul_pow (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (IsogenyEstimate.IsogenyBoundConstant A B (m * d) : ℝ) ≤ kk A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDp : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold IsogenyEstimate.IsogenyBoundConstant kk
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def kap (B : ℕ) : ℕ := (B + 4) * (IsogenyEstimate.k1 + 2) * 360

def c1 (A : ℝ) (B : ℕ) : ℝ := 6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 * (360 * kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360

def c2 (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * kk A B 72 ^ IsogenyEstimate.k1 + C) ^ 4

theorem x1_gen (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * kk A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := Kc_mul_le_mul_pow A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have hkk := kk_nonneg_of_nonneg A hA B 6
  have s1 : (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2) ≤
      kk A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2) ≤ (kk A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * kk A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (kk A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have h6 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * kk A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 h6
    _ = _ := (mul_assoc _ _ _).symm

theorem x1_le (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    X1 A B d ≤ c1 A B * (d : ℝ) ^ kap B := by
  unfold X1 c1 kap
  have e : (2 * IsogenyEstimate.kIE) = ((360 : ℕ) : ℝ) := by norm_num [IsogenyEstimate.kIE]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact x1_gen A hA B d hd IsogenyEstimate.k1 IsogenyEstimate.isogenyEstimateConstant

theorem x2_gen (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * kk A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := Kc_mul_le_mul_pow A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have hkk := kk_nonneg_of_nonneg A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have hDP : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k ≤
      kk A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k ≤ (kk A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ kk A B 72 ^ k := pow_nonneg hkk _
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k + C ≤
      (576 * kk A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (kk A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC hDP
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * kk A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * kk A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem x2_le (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    X2 A B d C ≤ c2 A B C * (d : ℝ) ^ kap B := by
  unfold X2 c2 kap
  exact x2_gen A hA B d hd C hC IsogenyEstimate.k1

theorem c1_nonneg (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ c1 A B := by
  unfold c1
  have := kk_nonneg_of_nonneg A hA B 6
  have : 0 ≤ 360 * kk A B 6 ^ (IsogenyEstimate.k1 + 2) := by positivity
  positivity

theorem c2_nonneg (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ c2 A B C := by
  unfold c2
  positivity

theorem lo_main : ZilberPinkModularCurves.G.LargeOrbitImplication := by
  intro hG3 hG4
  obtain ⟨C, hC0, hC⟩ := hG4
  intro B
  have hk0 : 0 < kap B := by
    unfold kap
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(kap B : ℝ), by exact_mod_cast hk0, fun A hA hU => ?_⟩
  have hA0 : 0 ≤ A := by linarith
  have h1 := c1_nonneg A hA0 B
  have h2 := c2_nonneg A B C
  refine ⟨1 + c1 A B + c2 A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hDk : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ kap B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy hcm hr => ?_, fun x hx hcm => ?_⟩
  · have := hG3 A B hA hU F hF x y N hx hy hcm hr
    have := x1_le A hA0 B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx hcm
    refine ⟨N, hN2, ?_, hr⟩
    have := x2_le A hA0 B _ hd C hC0
    nlinarith

end

end ZilberPinkModularCurves.G.StabiliserLargeOrbit

namespace ZilberPinkModularCurves.G

theorem largeOrbitImplication_holds : ZilberPinkModularCurves.G.LargeOrbitImplication := ZilberPinkModularCurves.G.StabiliserLargeOrbit.lo_main

end ZilberPinkModularCurves.G
