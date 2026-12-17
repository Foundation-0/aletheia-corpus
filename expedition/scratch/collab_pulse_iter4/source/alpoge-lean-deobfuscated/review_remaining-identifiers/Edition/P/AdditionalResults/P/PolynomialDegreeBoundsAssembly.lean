/- Reading edition
Bounds the auxiliary isogeny constants by explicit constants times polynomial powers of
the field degree and combines the isogeny degree and self-isogeny bounds into the main
finiteness statement.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.PolynomialBounds10

noncomputable section

def levelStepCount (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem stepConstant_nonneg (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ levelStepCount A B m := by
  unfold levelStepCount
  positivity

theorem bound_mul_le_step_pow (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (CyclicIsogenyBounds.isogenyBoundFactor A B (m * d) : ℝ) ≤ levelStepCount A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hOneLePow : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold CyclicIsogenyBounds.isogenyBoundFactor levelStepCount
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def ackermannBound2 (B : ℕ) : ℕ := (B + 4) * (CyclicIsogenyBounds.k1_2 + 2) * 360

def boundConstantCoeff (A : ℝ) (B : ℕ) : ℝ := 6 * CyclicIsogenyBounds.isogenyHeightConstant ^ 2 * (360 * levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ 360

def finiteness_statement_holds (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * levelStepCount A B 72 ^ CyclicIsogenyBounds.k1_2 + C) ^ 4

theorem orderBound_scale_le (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * levelStepCount A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := bound_mul_le_step_pow A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have hBoundStep := stepConstant_nonneg A hA B 6
  have s1 : (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2) ≤
      levelStepCount A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2) ≤ (levelStepCount A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * levelStepCount A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (levelStepCount A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have hCoeffNonneg : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * levelStepCount A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 hCoeffNonneg
    _ = _ := (mul_assoc _ _ _).symm

theorem orderBound_le_poly (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    boundConstant A B d ≤ boundConstantCoeff A B * (d : ℝ) ^ ackermannBound2 B := by
  unfold boundConstant boundConstantCoeff ackermannBound2
  have e : (2 * CyclicIsogenyBounds.isogenyHeightExponent) = ((360 : ℕ) : ℝ) := by norm_num [CyclicIsogenyBounds.isogenyHeightExponent]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact orderBound_scale_le A hA B d hd CyclicIsogenyBounds.k1_2 CyclicIsogenyBounds.isogenyHeightConstant

theorem selfBound_scale_le (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * levelStepCount A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := bound_mul_le_step_pow A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have hBoundStep := stepConstant_nonneg A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have hOneLeDPow : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k ≤
      levelStepCount A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k ≤ (levelStepCount A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ levelStepCount A B 72 ^ k := pow_nonneg hBoundStep _
  have hDNonneg : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k + C ≤
      (576 * levelStepCount A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (levelStepCount A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC hOneLeDPow
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * levelStepCount A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * levelStepCount A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem selfBound_le_poly (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    hTwoLeX2 A B d C ≤ finiteness_statement_holds A B C * (d : ℝ) ^ ackermannBound2 B := by
  unfold hTwoLeX2 finiteness_statement_holds ackermannBound2
  exact selfBound_scale_le A hA B d hd C hC CyclicIsogenyBounds.k1_2

theorem orderConstant_nonneg (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ boundConstantCoeff A B := by
  unfold boundConstantCoeff
  have := stepConstant_nonneg A hA B 6
  have : 0 ≤ 360 * levelStepCount A B 6 ^ (CyclicIsogenyBounds.k1_2 + 2) := by positivity
  positivity

theorem selfConstant_nonneg (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ finiteness_statement_holds A B C := by
  unfold finiteness_statement_holds
  positivity

theorem main_of_isogeny_bounds : ModularUnlikelyIntersections.G.UniformBoundAssembly2 := by
  intro hGThird hGFourth
  obtain ⟨C, hCNonneg, hC⟩ := hGFourth
  intro B
  have hAckPos : 0 < ackermannBound2 B := by
    unfold ackermannBound2
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(ackermannBound2 B : ℝ), by exact_mod_cast hAckPos, fun A hA hU => ?_⟩
  have hANonneg : 0 ≤ A := by linarith
  have h1 := orderConstant_nonneg A hANonneg B
  have h2 := selfConstant_nonneg A B C
  refine ⟨1 + boundConstantCoeff A B + finiteness_statement_holds A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hRankPowNonneg : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ ackermannBound2 B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy map6 hr => ?_, fun x hx map6 => ?_⟩
  · have := hGThird A B hA hU F hF x y N hx hy map6 hr
    have := orderBound_le_poly A hANonneg B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx map6
    refine ⟨N, hN2, ?_, hr⟩
    have := selfBound_le_poly A hANonneg B _ hd C hCNonneg
    nlinarith

end

end ModularUnlikelyIntersections.G.PolynomialBounds10

namespace ModularUnlikelyIntersections.G

theorem main_statement_holds : ModularUnlikelyIntersections.G.UniformBoundAssembly2 := ModularUnlikelyIntersections.G.PolynomialBounds10.main_of_isogeny_bounds

end ModularUnlikelyIntersections.G
