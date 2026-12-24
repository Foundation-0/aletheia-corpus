/- Reading edition
Verify the algebraic period condition by rescaling rational characteristics. At every positive level,
the theta coordinates at each rational period point are algebraic up to a common complex scalar.
-/

import P.AbelianHeights.T.TorsionKernelModelFromThetaValues

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 Jacobian2 diagonalEqualizer Matrix PeriodLatticeRealization BalancedUniformizationExists

theorem term_model_algebraic : TermModelAlgebraic := by
  intro _ g Ω c ε θ hData
  refine ⟨hData.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : RatCharSpace (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := exists_common_theta_series_factor (M := M) hData.sg (withTensor a)
  have val (b) : scaledTranslatedThetaChar M Ω (withTensor ((M : ℚ)⁻¹ • a)) b = c * algebraMap AlgebraicNumbers3 ℂ (levelThetaCoord M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← LevelFourTheta.rational_theta_coords_eq_complex, Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, hData.ex, hData.exceptionRateNNReal, mul_left_comm]
  have sc : (M : ℝ) • withTensor ((M : ℚ)⁻¹ • a) = withTensor a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [withTensor] <;> field_simp
  choose r hr using fun b : LayeredIndex (Fin g) M => phase_eq_pow b
  refine ⟨fun b => ε (r b) * levelThetaCoord M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have hTensorScale : trivialAbelianVariety M Ω (withTensor a) b = scaledTranslatedThetaChar M Ω (withTensor ((M : ℚ)⁻¹ • a)) b := by
    rw [theta_const_eq_translate hData.sg, ← sc]
    rfl
  rw [← period_map_with_tensor_eq_sum_elim, hκ, hTensorScale, val, hr, ← hData.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end ArithmeticCore.AbelianHeights2.Dual
