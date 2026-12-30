import AbelianVarieties.EffectiveTheta.Theta.Derivatives
import AbelianVarieties.EffectiveTheta.ModularAction.InversionMatrix

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def splitLattice (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem form_add_single (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_mulVec_comm_of_isSymm₂ h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem dot_invertCover (h : InSiegelHalfSpace₂ W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ invertCover i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diag_ne_zero h i
  have e : invertCover i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [invertCover_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_mulVec_comm_of_isSymm₂ h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_eq_tsum_jacobi (h : InSiegelHalfSpace₂ W) (i : ν) (z : ν → ℂ) : theta W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := exists_mul_sq_sum_abs_le_of_posDef₂ h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_exp_neg_sum_abs₂.mul_left _) fun l => norm_theta_term_le_gaussian (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [theta, ← (splitLattice i).tsum_eq]
  refine ((splitLattice i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((splitLattice i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [splitLattice, m.2]
    · simp [splitLattice, hj]
  simp only [Function.comp_apply, e]
  rw [form_add_single h.1, ex_add₂, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem theta_partialInversion (h : InSiegelHalfSpace₂ W) (i : ν) (z : ν → ℂ) : theta W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * theta (partialInversion i W) (invertCover i W *ᵥ z) := by
  have h0 := diag_ne_zero h i
  rw [theta_eq_tsum_jacobi h i, theta_eq_tsum_jacobi (siegel_partialInversion h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : partialInversion i W *ᵥ x = invertCover i W *ᵥ W *ᵥ x := by
    have e := partialInversion_mulVec W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, invertCover_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : partialInversion i W i i = -1 / W i i := by simp [partialInversion]
  have e3 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have e4 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ invertCover i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [dot_invertCover h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, e3, ← mulVec_smul, ← mulVec_add, invertCover_mulVec, invertCover_mulVec,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have e5 := congrArg ex e4
  rw [ex_add₂, ex_add₂] at e5
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * e5

theorem governs_invert (h : InSiegelHalfSpace₂ W) (i : ν) :
    (invertChange i).Governs W (partialInversion i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diag_ne_zero h i
  refine ⟨one_div_ne_zero ?_, ⟨invertCover i W, ?_, per_partialInversion h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_invertCover, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : torsion 2 (invertChange i).half = 0 := by
      rw [show (invertChange i).half = 0 from rfl]
      ext j <;> simp [torsion, lat]
    have e1 : cx ((invertChange i).map a).1 = cx a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((invertChange i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [cx]
      · simp [cx, hj]
    have e2 : cx a.1 ⬝ᵥ per W a + -(per W a i ^ 2 / W i i) =
        cx ((invertChange i).map a).1 ⬝ᵥ invertCover i W *ᵥ per W a := by
      have e3 : per W a i = (W *ᵥ cx a.1) i + a.2 i := rfl
      rw [dot_invertCover h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, e3, cx, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, tr, add_zero, ThetaSeriesValue, ThetaSeriesValue, per_partialInversion h, theta_partialInversion h i, ← e2, ex_add₂]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, ex_zero₂]
    ring

end ThetaBound
