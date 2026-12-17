/- Reading edition
Verifies a numerical inequality and establishes a theta reduction domain with explicit
computable level and radius for every dimension.
-/

import P.Periods.T.ThetaNormBoundsAndSiegelReduction
import P.Periods.S.ShiftedThetaWronskianLowerBound
import P.Periods.T.ThetaDerivativeRigidityOnFiniteGrids
import P.Periods.R.ReducedThetaJetAndQuarterPointBounds
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

theorem theta_level_error_lt_factorial_bound (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (reductionConstant g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (reductionConstant g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [reductionConstant, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have hgNonneg : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem theta_reduction_domain_explicit (g : ℕ) : ThetaReductionDomain (reductionConstant g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | IsSiegelReduced3 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = imaginaryTrace2 Ω := by simp [trace, imaginaryTrace2]
  refine ⟨fun Ω h => h.siegelProof, fun Ω h => exists_reduced_reachable h, fun Ω h x => ?_, fun r =>
    ⟨_, isCompact_reduced_bounded_trace g r, fun Ω h => h.1.siegelProof, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_char_theta_norm_ge_half le_rfl, ⟨1 / (2 * (reductionConstant g : ℝ) ^ g), _, _, _, ?_,
      theta_level_error_lt_factorial_bound g, fun Ω h => ⟨fun a => ?_, scaledShiftPoint 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.theta_norm_le_of_quarter_class ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z hZ k => h.eq_zero_of_product_deriv_proportional le_rfl hZ k⟩
  · have := h.four_point_height_bound x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [imaginaryQuadForm, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold reductionConstant
    positivity
  · refine (h.jetDeterminant_lower_bound le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold reductionConstant; positivity)]

theorem exists_computable_reduction_domain : ExistsComputableReductionDomain :=
  ⟨reductionConstant, fun g => 4 * (g + 1).factorial, by unfold reductionConstant; fun_prop, by fun_prop, fun g =>
    ⟨by unfold reductionConstant; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, theta_reduction_domain_explicit g⟩⟩

end PeriodLatticeRealization
