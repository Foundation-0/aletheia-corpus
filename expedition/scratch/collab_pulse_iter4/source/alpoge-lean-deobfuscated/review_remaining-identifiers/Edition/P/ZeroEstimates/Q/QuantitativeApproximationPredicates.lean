/- Reading edition
Defines quantitative scale, size, near-residue, and rational-approximation predicates
governing weighted-prime filtration approximations of lifted box variables.
-/

module
public import P.ZeroEstimates.V.VanishingWeightFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def GrowthScale (ω : PrimeWeights2) (S G : ℝ) : Prop := ZeroEstimates.GrowthScale ω S G ∧ w.Support2 ω ∧ w.supportedSet ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def SizeParams (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def Bounds5 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (V : σ → SampleDomain → 𝓞 L) : Prop :=
  Uniform2 (fun o α => E α o) ∧ ∀ α, prob (fun o => E α o ≠ w.evalOrZero P n (V α o)) ≤ τ

def ShiftChainCondition (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, IsDecreasingProfile n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V

def HasWeightedApproxAtRadius (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V →
        dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) E) ≤ f P

def HasWeightedApprox (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.HasWeightedApproxAtRadius ω S n a V (S ^ 3) B e

def Has2 (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → SampleDomain → ResidueVector w.D (q α), Uniform2 (fun o α => X α o) →
    w.HasWeightedApprox ω S n a (fun α o => lift2 (w.galoisConjugateBasis β) (X α o)) B e

end Family

end Setup2

end ZeroEstimates.Field.Quantitative2
