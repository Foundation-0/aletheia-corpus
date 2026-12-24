/- Reading edition
Bounds the norm of the weight-one cut-out of the pushed-forward box approximants, under
the standing hypotheses on moduli, height bounds and encoding injectivity.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.ShiftAndSmallnessLemmas
public import P.Zeta.S.SmallResidualShiftDistance
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.CutOutCompatibilityLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem cutOut_pushForward_norm_le (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
      TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  obtain ⟨shiftCoeff, cs, hs⟩ := SmallShift.shift hH
  obtain ⟨smallCoeff, cm, hm⟩ := SmallShift.small hH
  refine ⟨shiftCoeff + smallCoeff, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound Q _ hQLower hQBound J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9
    hMemRange hLogBound Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := TransferCertificate.le_smoothing (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega))
    𝓔 hinj radius9 hMemRange hLogBound Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : Uniform2 D := hXD.snd
  have hTransferYZero : (TransferCertificate.cutOutInWeight 1 (TransferCertificate.reweight 1 id (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁)))).Y D = 0 := by
    show cut2 w.A.toEquivariantModel 1 ((TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => id (D o)) = 0
    rw [one_smul]
    exact TransferCertificate.cutOut_add_partition_eq2 (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁)) D hD
  rw [hTransferYZero, box_zero, box_zero] at h2
  exact h2

end ZetaTheory.Filter
