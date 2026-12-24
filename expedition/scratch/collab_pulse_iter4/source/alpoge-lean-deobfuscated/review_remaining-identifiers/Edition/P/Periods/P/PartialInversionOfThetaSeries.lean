/- Reading edition
Splits off one lattice coordinate to express a theta series through Jacobi theta functions
and derive its partial inversion formula.
-/

import P.Periods.T.ThetaJetAnalyticityAndDerivatives
import P.Periods.P.PartialInversionOfSiegelMatrices

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def splitIntegerCoordinate (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem theta_exponent_add_single (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_mulVec_symm h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem dotProduct_partialInversion_mulVec (h : CellAssignment W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ partialInversionLinearMap i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diag_ne_zero h i
  have e : partialInversionLinearMap i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [partialInversionLinearMap_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_mulVec_symm h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem thetaFunction_eq_tsum_jacobiTheta (h : CellAssignment W) (i : ν) (z : ν → ℂ) : doubleLowerThreshold W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := exists_posDef_l1_lower_bound h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_exp_neg_abs.mul_left _) fun l => norm_thetaTerm_le (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [doubleLowerThreshold, ← (splitIntegerCoordinate i).tsum_eq]
  refine ((splitIntegerCoordinate i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((splitIntegerCoordinate i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [splitIntegerCoordinate, m.2]
    · simp [splitIntegerCoordinate, hj]
  simp only [Function.comp_apply, e]
  rw [theta_exponent_add_single h.1, ex_add2, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem theta_partialInversion_transform (h : CellAssignment W) (i : ν) (z : ν → ℂ) : doubleLowerThreshold W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * doubleLowerThreshold (partialInversion i W) (partialInversionLinearMap i W *ᵥ z) := by
  have h0 := diag_ne_zero h i
  rw [thetaFunction_eq_tsum_jacobiTheta h i, thetaFunction_eq_tsum_jacobiTheta (siegel_partialInversion h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : partialInversion i W *ᵥ x = partialInversionLinearMap i W *ᵥ W *ᵥ x := by
    have e := partialInversionMatrix_mulVec_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, partialInversionLinearMap_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : partialInversion i W i i = -1 / W i i := by simp [partialInversion]
  have hCoordEq19 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have hCompleteSquare : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ partialInversionLinearMap i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [dotProduct_partialInversion_mulVec h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, hCoordEq19, ← mulVec_smul, ← mulVec_add, partialInversionLinearMap_mulVec, partialInversionLinearMap_mulVec,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have hExEq := congrArg ex hCompleteSquare
  rw [ex_add2, ex_add2] at hExEq
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * hExEq

theorem isThetaTransformation_partialInversion (h : CellAssignment W) (i : ν) :
    (partialInversionCorrespondence i).IsThetaTransformation W (partialInversion i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diag_ne_zero h i
  refine ⟨one_div_ne_zero ?_, ⟨partialInversionLinearMap i W, ?_, period_map_partial_inversion h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_partialInversionLinearMap, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : scaledShiftPoint 2 (partialInversionCorrespondence i).cellsFromWires = 0 := by
      rw [show (partialInversionCorrespondence i).cellsFromWires = 0 from rfl]
      ext j <;> simp [scaledShiftPoint, localShiftPoint]
    have e1 : hcLe2 ((partialInversionCorrespondence i).map a).1 = hcLe2 a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((partialInversionCorrespondence i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hcLe2]
      · simp [hcLe2, hj]
    have e2 : hcLe2 a.1 ⬝ᵥ remaining_condition W a + -(remaining_condition W a i ^ 2 / W i i) =
        hcLe2 ((partialInversionCorrespondence i).map a).1 ⬝ᵥ partialInversionLinearMap i W *ᵥ remaining_condition W a := by
      have hCoordEq19 : remaining_condition W a i = (W *ᵥ hcLe2 a.1) i + a.2 i := rfl
      rw [dotProduct_partialInversion_mulVec h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, hCoordEq19, hcLe2, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, translateWitt, add_zero, thetaChar, thetaChar, period_map_partial_inversion h, theta_partialInversion_transform h i, ← e2, ex_add2]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, ex_zero2]
    ring

end PeriodLatticeRealization
