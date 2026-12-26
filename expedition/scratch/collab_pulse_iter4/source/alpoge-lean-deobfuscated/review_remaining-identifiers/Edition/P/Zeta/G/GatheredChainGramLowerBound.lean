/- Reading edition
Assuming band approximant existence, establishes a lower bound on the Gram pairing between
a reflected gathered chain sum and a tagged consistency row closely matching a renamed
chain reduction.
-/

module
public import P.Zeta.G.GatheredChainRowTransferBound
public import P.Zeta.M.MinorToChainGramTransfer
public import P.Zeta.G.GatheredMinorGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gatheredChain_gram_lower_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r F → ∀ hExtension6 : ℕ, cF ≤ hExtension6 → ∀ (K : GluedChainSetup E m r F hExtension6) (j : Fin 2)
      (A : SampleDomain → ResidueVector E.w.D E.top), Uniform2 A →
      prob (fun ω => E.w.galoisIntegerLift 1 A ω ≠
        E.w.galoisIntegerLift 1 (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) ω) ≤ E.sc.τ / 4 →
      totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) - (E.Z ^ k)⁻¹ ≤
        pairing2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := Construction21.gram_gatheredChain_row_transfer hH k
  obtain ⟨c₂, f₂, h₂⟩ := Construction21.gram_minor_to_chain_transfer hH k
  obtain ⟨c₃, f₃, h₃⟩ := Construction21.gatheredMinor_gram_lower_bound hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm hMoment hmn hr hReg hF hExtension6 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm hMoment hmn hr hReg hF hExtension6
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm hMoment hmn hr hReg hF hExtension6
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm hMoment hmn hr hReg hF hExtension6
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end ZetaTheory.GluedChainBounds

end
