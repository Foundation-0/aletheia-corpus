/- Reading edition
Shows that the norm of the push-forward of the box approximants to the residue lattice
stays close to an expected value, given injective encodings and moduli large relative to
the height bound.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.PushForwardNormAsymptotics
public import P.Zeta.C.CutOutPushForwardBound
public import P.Zeta.F.FilterStepWithSecondModulus
public import P.Zeta.F.FilterParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem pushForward_norm_close (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
      (𝓔.Nonempty → |TransferCertificate.familyNorm (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData) ^ 2 -
            ∑ α : CoordIndex2 κ m, crossEnergy sc.n (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α)| ≤ PrimePowerApproximation.lowDigitSum sc 6) ∧
        TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) ≤ PrimePowerApproximation.lowDigitSum sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : CoordIndex2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q₂ (windowIndicatorSum g i₀ kl logTwoSteps α))) →
        ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
          Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)
            (StructuralData.stack fun α => (ζ α).toStructuralData) (PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨nIndex, cn, hn⟩ := pushForward_norm_estimate hH
  obtain ⟨cIndex, cc, hc⟩ := cutOut_pushForward_norm_le hH
  obtain ⟨lIndex, cl, hl⟩ := digitShift_le_of_box_and_approximants hH
  refine ⟨nIndex + cIndex + lIndex, cn + cc + cl, ?_⟩
  generalize hTensorRewrite : nIndex + cIndex + lIndex = C
  generalize hcEq : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N hNBound ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound Q hQNonneg hQLower hQBound J
  refine ⟨fun hEAux => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hEAux hinj radius9
      hMemRange hLogBound Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9
      hMemRange hLogBound Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J, ?_⟩
  intro N₁ nAux hN₁ hN₁' hNAux ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9
    hMemRange hLogBound Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J N₁ hN₁
    (le_trans (div_eps_pow_mul_T_pow_mono sc hS.ε_pos (by omega) (by omega)) hN₁') hNAux ζ hζ

end ZetaTheory.Filter
