/- Reading edition
Proves monotonicity and elementary bound lemmas for filter environments, parameter
bundles, power products involving T and Θ, and scaled error terms.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem ScaleBounds7.mono {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScaleBounds7 c sc g) (hc : c' ≤ c) : ScaleBounds7 c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.width_params_exist.2.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.threshold_le_half
  exact ⟨ScaleConditions2.mono hc h.width_params_exist, le_trans (pow_le_pow_right₀ hOneLeBetaT hc) h.hundred_le_lam,
    le_trans (pow_le_pow_right₀ hG hc) h.lambdaLe, h.prime_power_scale_of_bounds⟩

theorem div_eps_pow_mul_T_pow_mono {C C' c c' r : ℕ} {ε : ℝ} (sc : InfiniteDepthScaling) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hDivEpsLe : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 hDivEpsLe r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans hDivEpsLe) r)

theorem nnreal_mul_pow_mono (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem mul_T_pow_mono (sc : InfiniteDepthScaling) {radius9 : ℝ} (hR : 0 ≤ radius9) {a b : ℕ} (hab : a ≤ b) :
    radius9 * sc.T ^ a ≤ radius9 * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_T]) hab) hR

theorem FilterParameterBounds.mono {C c C' c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl logTwoSteps : ℕ} (h : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hC : C' ≤ C) (hc : c' ≤ c) :
    FilterParameterBounds C' c' sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.theta_ge_hundred]
  refine { h with cBound := ?_, baseLe2 := ?_, alphaSizeBound := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.cBound
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.baseLe2
  · exact le_trans (div_eps_pow_mul_T_pow_mono sc h.ε_pos hC hc) h.alphaSizeBound

theorem errNonneg (sc : InfiniteDepthScaling) (k : ℕ) : 0 ≤ PrimePowerApproximation.lowDigitSum sc k :=
  Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _

theorem scaled_error_le_one (sc : InfiniteDepthScaling) (k : ℕ) : PrimePowerApproximation.lowDigitSum sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.hundred_le_T]) (by linarith)

theorem low_digit_sum_le_succ (sc : InfiniteDepthScaling) (k : ℕ) : PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc (k + 1) := by
  unfold PrimePowerApproximation.lowDigitSum
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_T])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : ZeroEstimates.Setup2} in
theorem Le.of_le2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X hX => (h.2 A X hX).trans hδ⟩

theorem ScaleBounds7.one_le_beta_mul_T {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScaleBounds7 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.width_params_exist.2.2.2.1) hT

theorem isModuliDominated.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : isModuliDominated K Q) (hK : K' ≤ K) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem mul_T_pow_le_of_le (sc : InfiniteDepthScaling) {radius9 q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : radius9 * sc.T ^ b ≤ q) : radius9 * sc.T ^ a ≤ q := by
  rcases le_total 0 radius9 with hR | hR
  · exact le_trans (mul_T_pow_mono sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.hundred_le_T]) a
    nlinarith

end ZetaTheory.Filter
