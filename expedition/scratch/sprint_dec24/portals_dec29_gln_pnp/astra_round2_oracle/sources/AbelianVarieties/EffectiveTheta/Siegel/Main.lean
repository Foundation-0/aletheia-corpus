import AbelianVarieties.EffectiveTheta.Siegel.Reduction
import AbelianVarieties.EffectiveTheta.Siegel.TangentLowerBound
import AbelianVarieties.EffectiveTheta.Siegel.ThetaConstants
import AbelianVarieties.EffectiveTheta.Siegel.Decay
import ForMathlib.Computability.ComputablePredicates

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

theorem rate_lt (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (siegelLevel g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (siegelLevel g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [siegelLevel, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have g0 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem estimates (g : ℕ) : Estimates (siegelLevel g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | Reduced Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = imTrace Ω := by simp [trace, imTrace]
  refine ⟨fun Ω h => h.siegel, fun Ω h => exists_reduced h, fun Ω h x => ?_, fun r =>
    ⟨_, isCompact_reduced g r, fun Ω h => h.1.siegel, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_half_le le_rfl, ⟨1 / (2 * (siegelLevel g : ℝ) ^ g), _, _, _, ?_,
      rate_lt g, fun Ω h => ⟨fun a => ?_, torsion 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.norm_Th_le ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z hZ k => h.eq_zero_of_hasDerivAt le_rfl hZ k⟩
  · have := h.above x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [imForm, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold siegelLevel
    positivity
  · refine (h.le_norm_wronskian le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold siegelLevel; positivity)]

theorem reduction : Reduction :=
  ⟨siegelLevel, fun g => 4 * (g + 1).factorial, by unfold siegelLevel; fun_prop, by fun_prop, fun g =>
    ⟨by unfold siegelLevel; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, estimates g⟩⟩

end ThetaBound
