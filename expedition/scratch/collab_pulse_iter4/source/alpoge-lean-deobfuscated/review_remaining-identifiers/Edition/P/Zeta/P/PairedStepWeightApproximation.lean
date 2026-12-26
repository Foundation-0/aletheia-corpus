/- Reading edition
Evaluates modified upper and lower step weights and bounds their discrepancy from rescaled
profile transfers by η/4, with differences confined to specified layers and arguments.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.I.InterlacedDigitProfileInterpolation
public import P.ZeroEstimates.U.UniformProfileInterpolationTransfer
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.I.IntegerFibreInterpolationEstimate
public import P.ZeroEstimates.L.LogDistanceFromUniformIntervalError
public import P.ZeroEstimates.S.ShearInvarianceAndModelGramEstimates
public import P.ZeroEstimates.F.FrameAtPrimeNondegeneracy
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.T.TransferredIndicatorWeightBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.LayeredProfileEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem step_base_weights_of_pos (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    boundedStepFamily h η (scaledIndicatorWeights A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [boundedStepFamily, WeightSystem.toBoundedStep, hμ, ↓reduceIte, scaledIndicatorWeights, scaleWeights2, WeightSystem.indicatorBelow]

theorem step_weights_of_nonpos (P : σ → WeightSystem) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : boundedStepFamily h η P α j μ = 0 := by
  simp [boundedStepFamily, WeightSystem.toBoundedStep, not_lt.2 hμ]

theorem step_modified_weights_up (e : PairDecomposition Pl Rest σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ - PairDecomposition.squareInterp h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ := by
  simp only [boundedStepFamily, WeightSystem.toBoundedStep, hμ, ↓reduceIte, transferredIndicatorWeights, PairDecomposition.transferPairedWeights, PairDecomposition.up, Equiv.symm_apply_apply]

theorem step_modified_weights_lo (e : PairDecomposition Pl Rest σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ + PairDecomposition.squareInterp h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ := by
  simp only [boundedStepFamily, WeightSystem.toBoundedStep, hμ, ↓reduceIte, transferredIndicatorWeights, PairDecomposition.transferPairedWeights, PairDecomposition.lo, Equiv.symm_apply_apply]
  rfl


theorem exp_ceil_log_interval {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have hMuDivHPos : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log hMuDivHPos] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log hMuDivHPos, div_le_iff₀ hh] at this
    linarith

theorem sub_div_mem_zero_to_quarter_eta {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (hHLower2 : H * Real.exp (-η) < μ) (hMuLeH : μ ≤ H)
    (hJBound5 : H ≤ 1.9 * h) (hLamLowerBound : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have hLamPos : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hExpNegEtaLtOne : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hHNonneg : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) hLamPos.le
  · rw [div_le_iff₀ hLamPos]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem active_transfer_layer_window {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have hTPosReal : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hh : 0 < h := lt_of_lt_of_le hTPosReal hH.heightBound7
  have hη := hH.etaPos
  obtain ⟨hb1, hb2⟩ := exp_ceil_log_interval hh hη hμ
  rw [← hκ] at hb1 hb2
  have hNormNonneg5 : A ≠ 0 := by
    intro h0
    have := hH.hHalfLeA
    rw [h0] at this
    norm_num at this
  have hNonzero : scaledIndicatorWeights A f (e.up π) j κ ≠ 0 := by
    simp only [scaledIndicatorWeights, scaleWeights2, WeightSystem.indicatorBelow, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact hNormNonneg5
  obtain ⟨hCardNe2, hKappaUpper⟩ := (hH.ok (e.up π)).2.2.2 j κ hNonzero
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.stage_identity _ _)
  have hKappaNonneg : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.kZeroNonneg hCardNe2
  have hKappaAddOneLe : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hKappaUpper
  have hOneLeExpKappaEta : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg hKappaNonneg hη.le)
  have hExpKappaSuccLe : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKappaAddOneLe hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem upper_transfer_step_error {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) - Cone.transferAmount k (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) - Cone.transferAmount k (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)))) j μ ≠ boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have hTPosReal : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hScalarCondition : t ≠ 0 := ne_of_gt hH.t_pos
  have hEtaQuarterNonneg : 0 ≤ η / 4 := by linarith [hH.etaPos]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.transferAmount]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [step_weights_of_nonpos _ hμ, hEtaQuarterNonneg]
  rw [step_modified_weights_up e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, hJSpec2, hJAux7, hJBound5, hJEstimate2, hJConclusion⟩ := active_transfer_layer_window hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with hHEq2
    have hNormNonneg5 : A ≠ 0 := by
      intro h0
      have := hH.hHalfLeA
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.hHalfLeA
    have hX : boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ = A := by
      rw [step_base_weights_of_pos A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ = 0 := by
      rw [step_base_weights_of_pos A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have hNonzero : ¬ (t * A = t * 0) := by simp [hScalarCondition, hNormNonneg5]
    rw [if_neg hNonzero]
    have hCardNe2 : (0 : ℝ) < k := by have := hH.kLowerBound; exact_mod_cast (by omega : 0 < k)
    have hLamLowerBound := hH.logBalancedWordCount_eq_sum
    have hSixteenHLeLam := hH.hScaleBound32
    have hh : 0 < h := lt_of_lt_of_le hTPosReal hH.heightBound7
    have hShiftLift2 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have hMuDivKLe : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, hShiftLift2, NNReal.coe_mul, div_le_iff₀ hCardNe2]
      nlinarith
    have hInterpEq : ((PairDecomposition.squareInterp h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [PairDecomposition.squareInterp, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have hParamLeA : PairDecomposition.squareInterp h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, hInterpEq, div_le_iff₀ (by linarith)]
      nlinarith
    have hValEq14 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - PairDecomposition.squareInterp h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub hMuDivKLe, NNReal.coe_sub hParamLeA, hShiftLift2, hInterpEq, NNReal.coe_inv, NNReal.coe_mul, hLamLowerBound]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := sub_div_mem_zero_to_quarter_eta hh hH.etaPos hJEstimate2 hJConclusion hJBound5 hSixteenHLeLam
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [hValEq14, abs_of_nonneg hg0]
    exact hg1
  · have heq : boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ = boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ := by
      rw [step_base_weights_of_pos A f hμ, step_base_weights_of_pos A f hμ]
      congr 1
      have hMono20 := hH.pairStepBounds π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hMono20.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, hScalarCondition, hEtaQuarterNonneg]

theorem lower_transfer_step_error {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) + Cone.transferAmount k (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) + Cone.transferAmount k (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)))) j μ ≠ boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have hTPosReal : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hScalarCondition : t ≠ 0 := ne_of_gt hH.t_pos
  have hEtaQuarterNonneg : 0 ≤ η / 4 := by linarith [hH.etaPos]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.transferAmount]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [step_weights_of_nonpos _ hμ, hEtaQuarterNonneg]
  rw [step_modified_weights_lo e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, hJSpec2, hJAux7, hJBound5, hJEstimate2, hJConclusion⟩ := active_transfer_layer_window hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with hHEq2
    have hNormNonneg5 : A ≠ 0 := by
      intro h0
      have := hH.hHalfLeA
      rw [h0] at this
      norm_num at this
    have hX : boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ = A := by
      rw [step_base_weights_of_pos A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ = 0 := by
      rw [step_base_weights_of_pos A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have hNonzero : ¬ (t * A = t * 0) := by simp [hScalarCondition, hNormNonneg5]
    rw [if_neg hNonzero]
    have hCardNe2 : (0 : ℝ) < k := by have := hH.kLowerBound; exact_mod_cast (by omega : 0 < k)
    have hLamLowerBound := hH.logBalancedWordCount_eq_sum
    have hSixteenHLeLam := hH.hScaleBound32
    have hh : 0 < h := lt_of_lt_of_le hTPosReal hH.heightBound7
    have hShiftLift2 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have hInterpEq : ((PairDecomposition.squareInterp h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [PairDecomposition.squareInterp, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have hValEq14 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + PairDecomposition.squareInterp h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, hShiftLift2, hInterpEq, NNReal.coe_inv, NNReal.coe_mul, hLamLowerBound]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := sub_div_mem_zero_to_quarter_eta hh hH.etaPos hJEstimate2 hJConclusion hJBound5 hSixteenHLeLam
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [hValEq14, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ = boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ := by
      rw [step_base_weights_of_pos A f hμ, step_base_weights_of_pos A f hμ]
      congr 1
      have hMono20 := hH.pairStepBounds π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hMono20.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, hScalarCondition, hEtaQuarterNonneg]

end ZetaTheory.LayeredProfileEstimates
