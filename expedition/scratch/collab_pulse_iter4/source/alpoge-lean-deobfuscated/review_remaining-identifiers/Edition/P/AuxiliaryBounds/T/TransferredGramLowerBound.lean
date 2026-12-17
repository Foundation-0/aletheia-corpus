/- Reading edition
Gives a lower bound on the Gram pairing of a vanishing-weight point against a box
combination of scaled points, with an error controlled by √T, the approximation error and
an entropy bound.
-/

module
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.C.CrossEnergyGramLowerBound
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.M.MetricConeGramBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem scaled_pairing_sub_error_le_gram {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q b) (hc : w.supportedSet ≤ sc.T) (frameData5 : w.VanishingWeights sc β hU2 a) (s : ℝ≥0) {Z X : SampleDomain → ResidueVector w.D q}
    {U₀ : SampleDomain → ResidueVector w.D hU2} (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hAddErrorLe : prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β Z o + w.galoisIntegerLift β U₀ o) ≤ τ₀) :
    s * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (s • frameData5.Y U₀ ⊞₂ s • partitionValue w.W Z) := by
  rw [← MetricCone2.smul_box, MetricCone2.inner_smul_right2]
  have key := w.crossEnergy_sub_le_gram J hc frameData5 hZU hX hTauBound7 hAddErrorLe
  have hφ : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.tPowInvPos.le hφ)
  calc (s : ℝ) * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * pairing2 (J.Y X) (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) := mul_le_mul_of_nonneg_left key s.2

end ZeroEstimates.Field.Quantitative2
