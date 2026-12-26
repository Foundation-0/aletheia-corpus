/- Reading edition
Bounds a Gram pairing with a scaled box sum from below by a scaled profile integral minus
an entropy correction for failures of integer addition.
-/

module
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.G.GramLowerBoundForApproximateAddition

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

theorem gram_vanishing_weights_partition_lower_bound {sc : InfiniteDepthScaling} {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q b)
    (ballData : w.VanishingWeights sc hU2 a) (s : ℝ≥0) {Z X : SampleDomain → ZMod q} {U₀ : SampleDomain → ZMod hU2} (hZU : Uniform2 (pair2 Z U₀))
    (hX : Uniform2 X) {τ₀ : ℝ} (hSmallTermBound : τ₀ ≤ 1 / 4) (hAddErrorLe : prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) ≤ τ₀) :
    s * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (s • ballData.Y U₀ ⊞₂ s • partitionValue w.A.toEquivariantModel Z) := by
  rw [← MetricCone2.smul_box, MetricCone2.inner_smul_right2]
  have key := w.crossEnergy_sub_le_gram J ballData hZU hX hSmallTermBound hAddErrorLe
  have hφ : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.tPowInvPos.le hφ)
  calc (s : ℝ) * crossEnergy sc.n b a - 10000 * s * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * pairing2 (J.Y X) (ballData.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) := mul_le_mul_of_nonneg_left key s.2

end ZeroEstimates
