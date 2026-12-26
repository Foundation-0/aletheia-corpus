/- Reading edition
Within the filter argument, shows that box approximants for each index plus good
approximants at a second modulus give a lift relation for the digit-shift map, under the
standing parameter hypotheses.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.ShiftedGridComparison
public import P.Zeta.P.ProjectionPreservesLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem digitShift_le_of_box_and_approximants (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : CoordIndex2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q₂ (windowIndicatorSum g i₀ kl logTwoSteps α))) →
    ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (ζ α).toStructuralData) (PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨C, c, hp⟩ := ShiftComparison2.exists_shift_comparison hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound Q _ hQLower hQBound J N₁ _ hN₁ hN₁' hFEstimate ζ hζ
  have hbij : ∀ D : CoordIndex2 κ m → ZMod N₁, Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [residualShiftAct, liftAdd]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [residualShiftAct, liftAdd]
  exact ShiftComparison2.le_proj_of_snd_action (actPair := fun x D => residualShiftAct x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound Q hQLower hQBound J N₁ hN₁ hN₁' hFEstimate ζ hζ)

end ZetaTheory.Filter
