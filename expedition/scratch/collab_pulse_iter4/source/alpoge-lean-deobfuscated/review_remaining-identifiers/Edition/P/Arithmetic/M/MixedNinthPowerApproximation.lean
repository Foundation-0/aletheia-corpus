/- Reading edition
Derives compatible quadratic forms for two bounded elements and factors the errors in
approximating two mixed ninth powers by expressions of the form T⁷y + y′.
-/

import P.Arithmetic.O.OcticValueContextsAndReductions

namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

namespace CharTwoValuedField
variable {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t : κ}

theorem eq_const_mul_fourth_pow_add_const {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, X = n1 * t ^ 4 + nu_two2 := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.encoding_of_combined_input.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := cancel_mul_bound (n := 3) (j := 0) (hAdjoinTop5 3) g1 hy' e1
  have hDoubleXCancel : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := cancel_mul_bound (n := 4) (j := 0) (hAdjoinTop5 4) hy ((hX.add h0).mono (by norm_num)) hDoubleXCancel
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem quadratic_pair_of_shifted_split {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (hSecondPair3 : G.H t 2 r2) (hMuMem11 : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ nu_two2 ∈ G.C, r1 = j * t ^ 2 + nu_two2 ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have hCombinedSumMemH : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.constant_mem hMuMem11).mul (H.encoding_of_combined_input.pow 2)).add hr1).add ((H.encoding_of_combined_input.pow 2).mul hSecondPair3)).mono (by norm_num)
  obtain ⟨n1, d1, nu_two2, d2, hFractionSpec⟩ := eq_const_mul_fourth_pow_add_const hCombinedSumMemH hy hy' e
  have e1 : r1 + nu_two2 = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination hFractionSpec + (nu_two2 - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.constant_mem d1).mul (H.encoding_of_combined_input.pow 2)).add hSecondPair3).add (H.constant_mem hMuMem11)).mono (by norm_num)
  have hj := (cancel_mul_bound (n := 2) (j := 0) (hAdjoinTop5 2) g2 ((hr1.add (H.constant_mem d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, nu_two2, d2, by linear_combination e1 - nu_two2 * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end CharTwoValuedField

theorem twoPowNeg_mul (p q : ℝ) : twoPowNeg p * twoPowNeg q = twoPowNeg (p + q) := by
  unfold twoPowNeg; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

namespace CurveData
variable (C : CurveData K t)
include C

theorem exists_x_mul_z_pow_nine_error_factor {k₀ k k' : A} (c0 : IsConstant k₀) (hKCancels : IsConstant k) (hKPrimeCancels2 : IsConstant k') :
    ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  have gp := C.gp
  have hPsi2_2 := C.hPsi2_2
  have hzPrime4 := C.hzPrime4
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.octicDifference

theorem exists_x_pow_nine_mul_z_error_factor {k₀ k k' : A} (c0 : IsConstant k₀) (hKCancels : IsConstant k) (hKPrimeCancels2 : IsConstant k') :
    ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  have gp := C.gp
  have hPsi2_2 := C.hPsi2_2
  have hzPrime4 := C.hzPrime4
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.octicDifference + k₀ * C.x * C.z * C.eq

theorem nu_neg_mul_errors_le (k₀ k k' : A) (h1 : unitBallNu (C.z ^ 8 - k * T ^ 8 - k') ≤ twoPowNeg (7 / 4)) (h2 : unitBallNu (C.p - k₀ * C.x * C.z) ≤ twoPowNeg (3 / 2)) :
    unitBallNu (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ twoPowNeg (13 / 4) := by
  rw [val_neg4]
  calc _ ≤ _ := size_mul3 _ _
    _ ≤ twoPowNeg (7 / 4) * twoPowNeg (3 / 2) := mul_le_mul h1 h2 (val_nonneg2 _) (twoPowNeg_pos _).le
    _ = twoPowNeg (13 / 4) := by rw [twoPowNeg_mul]; norm_num

theorem exists_cubic_approx_mixed_ninth_powers {k₀ k k' : A} (c0 : IsConstant k₀) (hKCancels : IsConstant k) (hKPrimeCancels2 : IsConstant k')
    (h1 : unitBallNu (C.z ^ 8 - k * T ^ 8 - k') ≤ twoPowNeg (7 / 4)) (h2 : unitBallNu (C.p - k₀ * C.x * C.z) ≤ twoPowNeg (3 / 2)) :
    (∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ unitBallNu (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ twoPowNeg (13 / 4)) ∧
    ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ unitBallNu (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ twoPowNeg (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.exists_x_mul_z_pow_nine_error_factor c0 hKCancels hKPrimeCancels2
  obtain ⟨u, u', f, f', e'⟩ := C.exists_x_pow_nine_mul_z_error_factor c0 hKCancels hKPrimeCancels2
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.nu_neg_mul_errors_le k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.nu_neg_mul_errors_le k₀ k k' h1 h2⟩
end CurveData

end ArithmeticCore.GaussNorm
