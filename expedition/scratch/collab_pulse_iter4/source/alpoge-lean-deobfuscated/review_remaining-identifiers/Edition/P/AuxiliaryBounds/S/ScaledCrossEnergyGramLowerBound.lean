/- Reading edition
Bounds the Gram pairing of one approximant with a scaled sum of another approximant and a
partition element from below. The bound is s times the cross energy minus an entropy error
when the input mostly equals the sum of the other two.
-/

module
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.C.CrossEnergyParameterInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

theorem gram_vanishing_weights_partition_lower_bound {sc : InfiniteDepthScaling} {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q b)
    (frameData5 : w.VanishingWeights sc hU2 a) (s : ℝ≥0) {Z X : SampleDomain → ZMod q} {U₀ : SampleDomain → ZMod hU2} (hZU : Uniform2 (pair2 Z U₀))
    (hX : Uniform2 X) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hAddErrorLe : prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) ≤ τ₀) :
    s * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (s • frameData5.Y U₀ ⊞₂ s • partitionValue w.A.toEquivariantModel Z) := by
  rw [← MetricCone2.smul_box, MetricCone2.inner_smul_right2]
  have key := w.crossEnergy_sub_le_gram J frameData5 hZU hX hTauBound7 hAddErrorLe
  have hφ : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.tPowInvPos.le hφ)
  calc (s : ℝ) * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * pairing2 (J.Y X) (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) := mul_le_mul_of_nonneg_left key s.2

end ZeroEstimates
