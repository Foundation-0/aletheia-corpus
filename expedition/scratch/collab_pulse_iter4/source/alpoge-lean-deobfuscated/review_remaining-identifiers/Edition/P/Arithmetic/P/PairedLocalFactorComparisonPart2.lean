/- Reading edition
Derives a comparison for two sets of local factor parameters from a common family and the
assumed step estimates.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependenciesPart2
import P.Arithmetic.V.ValueContextPowerAndErrorArithmeticPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem congruenceStep_holds : CongruenceStepReduction := by
  intro hPrimary hSecondary A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hParam, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNSpec, hNM, -, -, hMSpec, -, -⟩ :=
    hPrimary.rep
  have hL := hSecondary K hK
  have hπ := hK.piBound2.1
  have hμ := hK.mu_nonneg
  have hKSpec := hK.levelBounds3.2.1
  have hKLower9 := hK.levelBounds3.1
  have hCMuNonneg : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have hMuMulNonneg : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have hSqrtNonneg : 0 ≤ K.S.translateWitt := Real.sqrt_nonneg _
  have hQBound := hK.translate_witt_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_mul_q_pow_le_of_lt_real (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_lam_pow 59
    push_cast at h₁
    linarith
  have hCardGt : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.levelBounds3 < K.S.W.card := by
    refine hK.lt_card_of_le_q_pow_mul_mu ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.levelBounds3 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hcCardGt : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hCardGt
    linarith
  have hcPrimeCardGt : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hCardGt
    linarith
  have hOneLeQ : 1 ≤ K.Q := le_trans (by norm_num) hK.Q_lower_bound
  have hcLeQPow : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ hOneLeQ (by norm_num)))
  have hcPrimeLe2 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ hOneLeQ (by norm_num)))
  have hLowC := hL.low c y hy.1 hcLeQPow
  have hLowCPrime := hL.low c' y' hy'.1 hcPrimeLe2
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : IsWittRepresentation K.S Z a y e (10 * K.π) (c * K.μ) :=
    hParam K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : IsWittRepresentation K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    hParam K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := hNSpec K.S Z a b y y' e e' _ _ _ _ r r' hLowC hLowCPrime hF hCardGt
  have hN := hNM K.S Z a y e _ _ _ r hF hcCardGt
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF hcPrimeCardGt
  have hI := hMSpec K.S Z a b y y' e e' _ _ _ _ r r' hLowC hLowCPrime hF hCardGt
  have heNonneg : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : norm2 y ≤ hRelation3 K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * norm2 y ≤ e' * (hRelation3 K.S a 0 + e) := mul_le_mul_of_nonneg_left hny heNonneg
    have h₂ : K.S.translateWitt ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [hRelation3, blockMinGramForm]

end ArithmeticCore.E.InfiniteDepthScaling
