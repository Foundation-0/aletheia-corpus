/- Reading edition
Defines arithmetic closure statements, exceptional prime estimates, prime interval
selection criteria, and explicit error bounds for Frobenius and limit parameters.
-/

import P.Arithmetic.F.FrobeniusParametersAndExceptionalPrimes
import P.CoordinateModels.S.SeparatedIntervalFrameApproximation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
    AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

def linearApproachMonotonicity : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Control Q x w → w ≤ w' → Control Q x w'
def linearApproachProduct : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Control Q x w] [Control Q y w'],
    Control Q (x * y) (w + w')
def linearApproachSum : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Control Q x w] [Control Q y w'],
    Control Q (x + y) (max w w' + 1)
def linearApproachPower : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Control Q x w], Control Q (x ^ k) (k * w)
def linearApproachSquareRoot : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Control Q x w], Control Q (√x) ((w + 1) / 2)
def linearApproachNatCast : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Control Q (k : ℝ) k
def linearApproachFiniteSum : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Control Q (f i) w) → Control Q (∑ i ∈ s, f i) (k + w)

def mostPrimesMonotonicity : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ForMostGoodPrimes m' q'
def mostPrimesConjunction : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → S.ForMostGoodPrimes m' q' → S.ForMostGoodPrimes (m + m') fun P => q P ∧ q' P
def mostPrimesFiniteIntersection : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.ForMostGoodPrimes m (r i)) → S.ForMostGoodPrimes (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def mostPrimesExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → m < S.W.card → ∃ P ∈ S.W, q P
def mostPrimesOfUniversal : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.ForMostGoodPrimes 0 q
def mostPrimesOfLogWeightedBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S :
    PrimePowerApproximationData d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.ForMostGoodPrimes (2 * T / ε) fun P => f P ≤ ε
def mostPrimesUnitCriterion : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.ForMostGoodPrimes (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def hWMeasurable (M n : ℕ) : ℕ := max (max n 10) M
def exponentialParameterOffset (M n : ℕ) : ℕ := 17 * 1755 ^ n + hWMeasurable M n + 5
def hEq7 (n : ℕ) : ℕ := 1729 * 2 ^ n
def parameterProductMaximum (M n : ℕ) : ℕ := max (exponentialParameterOffset M n * hEq7 n) (10 * ((n + 4) * 10 + 21))
def combinedParameterBound (M n : ℕ) : ℕ := parameterProductMaximum M n + 10 * (exponentialParameterOffset M n +
    30) + exponentialParameterOffset M n * hEq7 n

def fiberIdentityGramEstimate : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ),
  𝒥.SatisfiesFiberIdentity → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) → 2 * k + 8 ≤ p →
  CoordinateUpdateGramBound (combinationFromSystem 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.windowLogWidth η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.windowLogWidth η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def primeCountLowerBound : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (primeCountDyadicTen J : ℝ)

def primeInterval (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace Setup2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n)
def integerStepBound : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def sqrtSlack : ℝ := 3 / √W.t
def certificateErrorBound : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def approxErrorBound : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def gramScale : ℝ := √(2 * n) * etaOfScale W.J * (ceilLogPow W.b W.J : ℝ)
def updateWeightBound (k : ℕ) (s : ℝ) : ℝ := etaOfScale W.J * (n * quadraticScaleSum W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (ceilLogPow W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end Setup2

def primeIntervalSelection : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (primeCountDyadicTen J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeInterval J) \ B).card ∧
    ∀ P ∈ primeInterval J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def primeCountToIntervalSelection : Prop := primeCountLowerBound → primeIntervalSelection

def frobeniusParameterErrorBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S :
    PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ),
    ParameterSet S b J t →
  LargeParameterBounds n b C S.c₀ J t → S.levelBounds3 ≤ 5 * J ^ 5 ∧ S.translateWitt ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.entropyErrorBound p ≤ S.lam / t ^ 6

def limitEstimateLaws : Prop :=
  linearApproachMonotonicity ∧ linearApproachProduct ∧ linearApproachSum ∧ linearApproachPower ∧
      linearApproachSquareRoot ∧ linearApproachNatCast ∧ linearApproachFiniteSum ∧
  mostPrimesMonotonicity ∧ mostPrimesConjunction ∧ mostPrimesFiniteIntersection ∧ mostPrimesExistence ∧
      mostPrimesOfUniversal ∧ mostPrimesOfLogWeightedBound ∧ mostPrimesUnitCriterion ∧
  frobeniusParameterErrorBounds

end ArithmeticCore.E
