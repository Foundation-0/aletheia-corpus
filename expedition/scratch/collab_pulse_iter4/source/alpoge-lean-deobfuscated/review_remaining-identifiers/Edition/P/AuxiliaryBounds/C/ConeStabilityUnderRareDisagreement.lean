/- Reading edition
Shows that two nondegenerate prime-power labelings which disagree with probability at most
τ0 ≤ 1/2 yield cone outputs within distance four times an entropy-type error depending on
τ0 and T.
-/

module
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.AuxiliaryBounds.M.MonotonicityOfEncodingAndApproximants
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem Setup2.dist_cone_le_of_prob_ne (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hLeOne7 : ∀ m μ, a m μ ≤ 1) {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (hRenamed : Uniform2 E') {τ₀ T : ℝ}
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ₀) (hTauBound7 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.cone2 P n a E) (w.cone2 P n a E') ≤ 4 * entropyScale τ₀ T := by
  unfold Setup2.cone2
  split_ifs with h7
  · rw [(w.core P).isometry_shift_increment.dist_eq]
    have hm := Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hLeOne7 0 μ) hE hRenamed
    have hLocDiff : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := hRenamed.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (prob fun ω => E ω - E' ω ≠ 0) = prob fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := entropy_le_fano_const hLocDiff (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have hProbNonneg : 0 ≤ prob fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (prob fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hProbNonneg, by linarith⟩ ⟨hProbNonneg.trans hτ, by linarith⟩ hτ
    have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (prob fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT hNLogNonneg (hProbNonneg.trans hτ)
    calc dist (layeredDigitSum (w.sys P h7) n a E) (layeredDigitSum (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * entropyScale τ₀ T := by
        rw [NNReal.coe_one, mul_one, entropyScale]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem Setup2.EncodesPermutation.of_radius_le {ω : PrimeWeights2} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hLeOne7 : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.EncodesPermutation ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction τ E (lift2 X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.EncodesPermutation ω n a X x (e + 4 * entropyScale (τ + τ') T) τ' ε := by
  unfold Setup2.EncodesPermutation at h ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω h le_rfl fun P hP hQ E' hRenamed => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.dist_cone_le_of_prob_ne P ha hLeOne7 hE.exists_uniform_multiplier_of_lifts hRenamed.exists_uniform_multiplier_of_lifts (hE.disagreement_le_add2 hRenamed) hτ (hT P hP)
  calc dist (w.A.restrictValue P x) (w.cone2 P n a E')
      ≤ dist (w.A.restrictValue P x) (w.cone2 P n a E) + dist (w.cone2 P n a E) (w.cone2 P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * entropyScale (τ + τ') T := add_le_add (hQ E hE) hd

end ZeroEstimates
