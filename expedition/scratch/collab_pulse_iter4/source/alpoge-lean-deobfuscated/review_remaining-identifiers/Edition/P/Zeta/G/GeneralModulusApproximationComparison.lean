/- Reading edition
Compares m-scaled stacked band approximants at a general modulus Q with log Q bounded by U
against the truncated base family under admissible local data and bounded injective sets.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.S.ShiftComparisonAssembled
public import P.Zeta.S.ShiftComparisonAndReweighting
public import P.Zeta.S.ShiftComparisonParameterArithmetic
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

theorem le_base_family_of_general_modulus (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ cSize2 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet cSize2 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (CoordIndex2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q ((bandBlockWeight η m α.2).toBoundedStep h η),
          Le (addLiftMod 𝓔 N Q) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
            (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
          Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) e₁) →
      AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) S Λ e → HasUniformPathApproximation (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) R' D o →
      PrimePowerApproximation.UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le liftAdd (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.stack fun α => (ζ α).toStructuralData) (e₁ + PrimePowerApproximation.lowDigitSum sc 9)) ∧
        AsympMonotone (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) S (Λ + 2) (e + PrimePowerApproximation.lowDigitSum sc 9) ∧
        HasUniformPathApproximation (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := ShiftComparison.shift_comparison_assembled hH
  obtain ⟨u₀, hU⟩ := ShiftComparison.shifted_box_le_truncated_span hH
  obtain ⟨r₀, hRZeroSpec⟩ := ShiftComparison.shift_comparison_main hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce cSize2 cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) cSize2 cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) cSize2 cs
  obtain ⟨C₃, c₃, h₃⟩ := hRZeroSpec ce (le_of_max_le_right (le_of_max_le_right hce)) cSize2 cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 hFinalCond hFinalAux hFinalAssumption hFinalPremise hFinalConstraint hFinalRequirement RatioFieldDescent ModelGenericPoints NumberFieldCoefficientLemmas BaseChangeOfModels
    ValuationDenominatorClearing CoefficientNormBounds hDenomBound4 hApplyDyadic qModulus hQDyadic hQLowerBound
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.hTwoLeN2.trans hS.scale9.scaled_linear_term_le_fourth_pow)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.prime_power_scale_of_bounds.1
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.scale9.hPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.theta_ge_hundred
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 := by positivity
  have hMaxExponentBound : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeHT hc') hpre) H1
  have hDyadicQ : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q ((bandBlockWeight η m α.2).toBoundedStep h η),
        Le (addLiftMod 𝓔 N Q) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
          (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
    intro c' Q _ hk _ hlo hQCondition2 J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine hApplyDyadic Q hk (le_trans H1 ?_) hlo hQCondition2 J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have hSMono := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl logTwoSteps N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxExponentBound c₁ (le_max_left _ _)) H2 hFinalCond hFinalAux hFinalAssumption hFinalPremise hFinalConstraint hFinalRequirement RatioFieldDescent ModelGenericPoints NumberFieldCoefficientLemmas BaseChangeOfModels ValuationDenominatorClearing CoefficientNormBounds hDenomBound4 (hDyadicQ c₁) qModulus hQDyadic hQLowerBound
  have Upper := h₂ B x w sc h η ε Θ m κ kl logTwoSteps N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxExponentBound c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 hFinalCond hFinalAux hFinalAssumption hFinalPremise hFinalConstraint hFinalRequirement RatioFieldDescent ModelGenericPoints NumberFieldCoefficientLemmas BaseChangeOfModels ValuationDenominatorClearing CoefficientNormBounds hDenomBound4
    (hDyadicQ c₂) qModulus hQDyadic hQLowerBound
  have hThirdApplied := h₃ B x w sc h η ε Θ m κ kl logTwoSteps N R hSMono 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxExponentBound c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 hFinalCond hFinalAux hFinalAssumption hFinalPremise hFinalConstraint hFinalRequirement RatioFieldDescent ModelGenericPoints NumberFieldCoefficientLemmas BaseChangeOfModels ValuationDenominatorClearing CoefficientNormBounds hDenomBound4
    (hDyadicQ c₃) qModulus hQDyadic hQLowerBound
  refine ⟨?_, Upper, hThirdApplied.1, ?_⟩
  · intro Q _ hQ hQCondition J
    refine le_mono_error2 (A Q hQ hQCondition J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC BaseChangeOfModels
    gcongr
  · refine pathApprox_mono hThirdApplied.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end ZetaTheory.Base
