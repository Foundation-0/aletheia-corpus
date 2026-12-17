/- Reading edition
Defines Galois-shifted integral inputs, the uniform weighted-approximation predicate,
integral-coordinate closeness, and the shifted indicator, total indicator, linear and
tilted stage weights derived from a profile.
-/

module

public import P.Zeta.I.IntegerGridProfiles
public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.Zeta.S.SignedDigitContraction
public import P.Zeta.F.FiniteFibreBoxInterpolation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Setup2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroEstimates.Field.Quantitative2.Setup2 L)

def scaledComponent {σ : Type} {q : σ → ℕ} (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → SampleDomain → 𝓞 L :=
  fun i o => i.2 • w.galoisIntegerLift 1 (X i.1) o

open Classical in
def HasUniformApprox (ω : PrimeWeights2) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, SampleDomain → ResidueVector w.D (q α), Uniform2 (fun o α => X α o) → w.HasWeightedApprox ω S n a (scaledComponent w X) B e

def HasWeightedReductionApproximation (ω : PrimeWeights2) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P y) (x P) ≤ g P + δ

end Setup2

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def profile2 (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) h η

def totalIndicatorProfile (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f t k - k') h η

def profileMonomialTable (r : ℕ) (β : Fin N × Fin n × Fin M) : ProjectiveLineShells.ProfileFamily r :=
  linearStageWeights r (profile2 f h η β) (totalIndicatorProfile (n := n) f h η β.1)

def tiltedProfileWeights (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : ProjectiveLineShells.ProfileFamily r :=
  tiltedStageWeights r ℏ (profile2 f h η β) (totalIndicatorProfile (n := n) f h η β.1)

end Data

end ZetaTheory.GridApproximation
