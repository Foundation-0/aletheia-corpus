/- Reading edition
Shows that a permutation-encoding approximation with bounded decreasing profile and
near-residue witnesses at all primes in the weighting can shift its tolerance from τ to τ'
while increasing its error by an explicit conditional-entropy bound.
-/

module
public import P.ZeroEstimates.U.UniformResidueWitnesses
public import P.ZeroEstimates.A.ApproximantMonotonicity
public import P.ZeroEstimates.L.LocalWeightedSupportSum
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem EncodesPermutation.of_radius_le {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.EncodesPermutation ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ E (w.galoisIntegerLift β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.EncodesPermutation ω n a β X x (e + 4 * entropyScale (τ + τ') T) τ' ε := by
  unfold Setup2.EncodesPermutation at h ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω h le_rfl fun P hP hQ E' hENew => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.toBase5.dist_cone_le_of_prob_ne P ha hOneLeA3 hE.exists_uniform_multiplier_of_lifts hENew.exists_uniform_multiplier_of_lifts (hE.disagreement_le_add2 hENew) hτ (hT P hP)
  calc dist (w.reduce2 P x) (w.toBase5.cone2 P n a E')
      ≤ dist (w.reduce2 P x) (w.toBase5.cone2 P n a E) + dist (w.toBase5.cone2 P n a E) (w.toBase5.cone2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * entropyScale (τ + τ') T := add_le_add (hQ E hE) hd

end Setup2

end ZeroEstimates.Field.Quantitative2
