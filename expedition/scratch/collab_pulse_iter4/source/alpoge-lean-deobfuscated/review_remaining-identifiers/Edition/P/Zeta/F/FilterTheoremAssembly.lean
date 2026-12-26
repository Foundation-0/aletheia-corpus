/- Reading edition
Combines integer family construction, modular transfer, and perturbation distance
estimates with band approximant existence to prove the main filter theorem, then
discharges the perturbation hypothesis via shear derivation.
-/

module

public import P.Zeta.F.FilterMainStatement
public import P.Zeta.F.FilterModularShiftDomination
public import P.Zeta.I.IteratedLevelLiftingLemmas
public import P.Zeta.P.PushForwardNormEstimate
public import P.Zeta.G.GramLowerBoundFromEntropy
public import P.Zeta.S.ScaledApproximationTransfer
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.F.FilterBoundedFamilyConstruction
public import P.Zeta.C.CommonModulusSelection
public import P.Zeta.F.FilterUnselectedFactorNonnegativity
public import P.Zeta.F.FilterErrorBudgetBound
public import P.ZeroEstimates.G.GridStepFunctionLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem filter_estimate_of_band_and_perturbation (hH : BandApproximantExists) (hR : PerturbationDistanceBound) : FilterStatement := by
  obtain ⟨entropyConst, hBoundAux⟩ := exists_bounded_entropy_family
  obtain ⟨C1, c1, h1⟩ := residualShiftAct_le
  obtain ⟨mainConstant, mainExponent, h4⟩ := iterated_level_lift hH hR
  obtain ⟨widthConstant, widthFactor, h5⟩ := pushForward_norm_close hH
  obtain ⟨lowerConstant, lowerFactor, h7⟩ := gram_lower_bound_entropy hH
  obtain ⟨normConstant, cn, hn⟩ := truncatedSimplexFamily_norm_bounds
  obtain ⟨Cb, hb⟩ := filter_error_budget_le
  obtain ⟨qConstant, qExponent, hq⟩ := exists_common_modulus_box_approx hH (widthFactor + lowerFactor)
  refine ⟨entropyConst + C1 + mainConstant + widthConstant + lowerConstant + normConstant + Cb + qConstant + 1, c1 + mainExponent + widthFactor + lowerFactor + cn + qExponent, ?_⟩
  generalize hCEq : entropyConst + C1 + mainConstant + widthConstant + lowerConstant + normConstant + Cb + qConstant + 1 = C
  generalize hcEq : c1 + mainExponent + widthFactor + lowerFactor + cn + qExponent = c
  intro w sc g hApply hPowLe hΛ hLambdaAux ε Θ r κ hε hEpsBound hη hκ hrn hRAux hKappaLe2 hInvEpsLe hScaleBound hHundredLeTheta hThetaBound hThetaPow ϖ i₀ kl kTwo
    hkLeLam hIndexSumLeK hϖ hKTwoEq2 hKlEq2 N hNPos7 hN hLogNLe4 m hm1 hMLeR
  have hE : ScaleBounds7 c sc g := ⟨hApply, hPowLe, hΛ, hLambdaAux⟩
  have hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl kTwo :=
    ⟨hε, hEpsBound, hη, hκ, hrn, hm1, hMLeR, hRAux, hKappaLe2, hInvEpsLe, hScaleBound, hHundredLeTheta, hThetaBound, hThetaPow, hkLeLam, hIndexSumLeK, hϖ, hKTwoEq2, hKlEq2, hN,
      hLogNLe4⟩
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeKappa : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hMLeR) hRAux
  obtain ⟨E, hENonempty, hinj, hEstimateAux, hEProperty, hOneLeBase, hLogBound, hreg⟩ :=
    hBoundAux C (by omega) Θ κ m N hOneLeKappa hm1 hHundredLeTheta hThetaBound hKappaLe2 hMLeTheta hLogNLe4
  refine ⟨uncurryFinset E, hENonempty, hinj, hEProperty, fun R hR1 hRUpper => ?_⟩
  have hVarpiThetaPowLeR : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (nnreal_mul_pow_mono ϖ hOneLeTheta ha) hR1
  have hCastFiveMulM : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have hRegularEstimate := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo (hS.mono (by omega) (by omega)) E hreg
    hEstimateAux hinj _ hEProperty hLogBound R (hVarpiThetaPowLeR (by omega)) hRUpper
  rw [hCastFiveMulM] at hRegularEstimate
  refine ⟨hRegularEstimate.1, ?_⟩
  intro N₁ hNOneAux hN₁ hN₁' hFEstimate ζ hζ
  obtain ⟨Q, hQNonneg, hQLower, hQBound, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo
    (hS.mono (by omega) (by omega)) hFEstimate _ hOneLeBase hLogBound
  have hNProductNonneg : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have hWidthBound2 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ widthFactor ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (mul_T_pow_mono sc hNProductNonneg (by omega)) hQLower
  have hWidthBoundAlt : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ lowerFactor ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (mul_T_pow_mono sc hNProductNonneg (by omega)) hQLower
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => hQBound
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo (hS.mono (by omega) (by omega))
    (uncurryFinset E) hinj _ hEProperty hLogBound R (hVarpiThetaPowLeR (by omega)) hRUpper N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo
    (hS.mono (by omega) (by omega)) (uncurryFinset E) hinj _ hEProperty hLogBound (fun _ => Q) hWidthBound2 hQl J
  have hEstimateAtN := d2 N₁ hN₁ (le_trans (div_eps_pow_mul_T_pow_mono sc hε (by omega) (by omega)) hN₁') hFEstimate ζ hζ
  have hGramLowerBound := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo (hS.mono (by omega) (by omega))
    (uncurryFinset E) hinj _ hEProperty hLogBound hNProductNonneg (fun _ => Q) hWidthBoundAlt hQl J hFEstimate R (hVarpiThetaPowLeR (by omega)) hRUpper
  obtain ⟨hNormLower, hNormUpper⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl kTwo
    (hS.mono (by omega) (by omega)) (uncurryFinset E) hinj _ hEProperty hLogBound R (hVarpiThetaPowLeR (by omega)) hRUpper
  have hScaleAtFive := low_digit_sum_le_succ sc 5
  have hFirstEstimate := d1
  have hPushForwardEstimate := Le.of_le2 hEstimateAtN hScaleAtFive
  have hTransBound := d3.trans hScaleAtFive
  have hsup := le_smul_of_le_const_of_gram_bound (residualShiftAct (𝓔 := uncurryFinset E) (N₁ := N₁)) (truncatedSimplexFamily (w := w) (uncurryFinset E) N ϖ R)
    (pushForward (N := N) (Q := fun _ => Q) (uncurryFinset E) fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (ζ α).toStructuralData)
    (5 * m : ℝ≥0)
    (errorTerm9 := 5 * κ * (tetrahedralNumber m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * PrimePowerApproximation.lowDigitSum sc 6) hFirstEstimate hPushForwardEstimate hTransBound (fun X hX => by
      have a := hRegularEstimate.2 X hX
      have b := hGramLowerBound X hX
      ring_nf at a b hScaleAtFive ⊢
      linarith)
  have hCombinedBound := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (PrimePowerApproximation.lowDigitSum sc 6)
    (TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) (uncurryFinset E) N ϖ R)) hε hEpsBound hκ hm1 hMLeR (by norm_num) (errNonneg sc 6)
    (scaled_error_le_one sc 6) hNormLower (by rw [mul_comm]; exact hNormUpper)
  exact ⟨hsup.1, fun A X hAX => (hsup.2 A X hAX).trans hCombinedBound⟩

theorem filter' (hH : BandApproximantExists) : FilterStatement :=
  filter_estimate_of_band_and_perturbation hH (derived_from_shear hH)

end ZetaTheory.Filter
