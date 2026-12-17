/- Reading edition
For a zero-one unimodular matrix, produces lifted families whose integer lift combination
stays within a fixed tolerance while the logarithm of the state count remains bounded.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.L.LiftedMatrixPairNondegeneracy
public import P.Zeta.I.IntegerLiftMatrixCarryBounds
public import P.Zeta.P.ProductLogCardinalityBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UnimodularLift

theorem lift_combination_and_card_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (copyCount3 multiplicity2 : ι → ℕ) [∀ i, NeZero (copyCount3 i)]
      [∀ i, NeZero (multiplicity2 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
      (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ copyCount3 i) → (∀ i, E.P ^ r ∣ multiplicity2 i) → (∀ i, multiplicity2 i * E.Υ ≤ copyCount3 i) → (∀ i, copyCount3 i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      Uniform2 (pair2 (fun ω i => Moduli.hGApprox E G r D H i ω) (fun ω i => Moduli.subCastVal (X i) (D i) ω)) ∧
      (∀ i, prob (fun o => E.w.galoisIntegerLift 1 (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H)
          (fun l => Moduli.subCastVal (X l) (D l)) i) o ≠
          1 * E.w.galoisIntegerLift 1 (Moduli.hGApprox E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (Moduli.subCastVal (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, ResidueVector E.w.D (copyCount3 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := MatrixLiftCarryBounds.matrix_lift_disagreement_le (L := L) κ
  obtain ⟨c₂, h₂⟩ := ProductCardBound.log_card_pi_le_tolerance_sq (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G copyCount3 multiplicity2 _ _ X D H hι hr hG hWeights hX hD hH hqX hU
  exact ⟨LiftedPairNondegeneracy.nondegenerate_lifted_difference_pair E r G copyCount3 multiplicity2 X D H hr hWeights hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G copyCount3 multiplicity2 X D H hι hr hG hWeights hX hD hH hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) copyCount3 hι hqX⟩

end UnimodularLift

end ZetaTheory.ZeroDensityData2

end
