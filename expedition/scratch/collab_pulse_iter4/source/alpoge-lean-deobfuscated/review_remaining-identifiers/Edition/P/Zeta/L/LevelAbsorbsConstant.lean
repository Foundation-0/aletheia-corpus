/- Reading edition
Proves that for any constant K and sufficiently large exponent constants, the window
parameter is at least T and K times the fifth level is at most the sixth.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift.ZeroDensity

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_levels_absorb_constant (K : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ) (C : ℕ), FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    sc.T ≤ ϖ ∧ (K : ℝ) * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  refine ⟨729 * K + 2, fun c hc sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps C hC => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hC.theta_ge_hundred
  have hTwoPowLeT : (2 : ℝ) ^ c ≤ sc.T := le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) c) hC.baseLe2
  have hTwoLeC : 2 ≤ c := by omega
  have hFourLeT : (4 : ℝ) ≤ sc.T := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hTwoLeC
    norm_num at h
    linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  constructor
  · obtain ⟨-, -, -, hβ, -⟩ := hE.width_params_exist
    have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hTwoLeC
    have hsq : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
    have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
    have hb := mul_le_mul_of_nonneg_left hOneLeExpIndexEta g.betaPos.le
    rw [hC.varpiEq]
    linarith
  · unfold PrimePowerApproximation.lowDigitSum
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ ((2 : ℝ) / 729) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_add hTPos]
      norm_num
    rw [hsplit]
    have h1 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) ≤ sc.T ^ ((2 : ℝ) / 729) :=
      Real.rpow_le_rpow (by positivity) hTwoPowLeT (by norm_num)
    have h2 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) = (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((729 * K + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
      push_cast at h
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    have h4 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hTPos.le _)

end ZetaTheory.Filter.SmallModulusShift.ZeroDensity
