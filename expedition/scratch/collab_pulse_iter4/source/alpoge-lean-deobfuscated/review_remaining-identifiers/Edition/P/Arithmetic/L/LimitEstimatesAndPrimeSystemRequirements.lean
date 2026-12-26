/- Reading edition
Defines power bounds, exceptional prime estimates, scale thresholds and approximation
requirements for constructing plain limit data and Frobenius systems with controlled
errors.
-/

import P.Arithmetic.F.FrobeniusDataAndParameterBounds
import P.CoordinateModels.S.SeparatedIntervalFrameApproximation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
    AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

def linearApproachMonotonicity : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Control Q x w → w ≤ w' → Control Q x w'
def linearApproachProduct : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Control Q x w] [Control Q y w'], Control Q (x * y) (w + w')
def linearApproachSum : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Control Q x w] [Control Q y w'], Control Q (x + y) (max w w' + 1)
def linearApproachPower : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Control Q x w], Control Q (x ^ k) (k * w)
def linearApproachSquareRoot : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Control Q x w], Control Q (√x) ((w + 1) / 2)
def linearApproachNatCast : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Control Q (k : ℝ) k
def linearApproachFiniteSum : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Control Q (f i) w) → Control Q (∑ i ∈ s, f i) (k + w)

def mostPrimesMonotonicity : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ForMostGoodPrimes m' q'
def mostPrimesConjunction : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → S.ForMostGoodPrimes m' q' → S.ForMostGoodPrimes (m + m') fun P => q P ∧ q' P
def mostPrimesFiniteIntersection : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S :
    PrimePowerApproximationData d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.ForMostGoodPrimes m (r i)) → S.ForMostGoodPrimes (s.card * m) fun P => ∀ i ∈ s, r i P
def mostPrimesExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (m : ℝ) (q : Nat.Primes → Prop),
  S.ForMostGoodPrimes m q → m < S.W.card → ∃ P ∈ S.W, q P
def mostPrimesOfUniversal : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.ForMostGoodPrimes 0 q
def mostPrimesOfLogWeightedBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S :
    PrimePowerApproximationData d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.ForMostGoodPrimes (2 * T / ε) fun P => f P ≤ ε
def mostPrimesUnitCriterion : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)
    (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.ForMostGoodPrimes (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def primeCombinationLiftCondition {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), PrimeCoordinates.CombinationSystem (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeCoordinates.upperWindow ((Real.log J)⁻¹ ^ 2) l ≤ PrimeCoordinates.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        PrimeCoordinates.CombinationSystem (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → PrimeCoordinates.BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.firstMoment = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeCoordinates.lo ((Real.log J)⁻¹ ^ 2) l *
            PrimeCoordinates.windowLogWidth ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
            ConfigPartition.DependsOnlyOn (Setoid.ker E) I → ConfigPartition.DependsOnlyOn (Setoid.ker L) I →
            PrimeCoordinates.finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def frameLiftsFromParameters : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A) (c₀ : ℝ), d.DegreeEstimates c₀ →
    ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  primeCombinationLiftCondition d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p :=
      p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def plainLimitDataFromFrameLifts : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ),
    d.DegreeEstimates c₀ → ContainsSpecialLinear2 n b C c₀ J (Real.log J) →
  primeCombinationLiftCondition d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p := p) 𝒥) n 10 2 b C J →
  ∃ W : Setup2 d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def hWMeasurable (M n : ℕ) : ℕ := max (max n 10) M
def exponentialParameterOffset (M n : ℕ) : ℕ := 17 * 1755 ^ n + hWMeasurable M n + 5
def hEq7 (n : ℕ) : ℕ := 1729 * 2 ^ n
def parameterProductMaximum (M n : ℕ) : ℕ := max (exponentialParameterOffset M n * hEq7 n) (10 * ((n + 4) * 10 + 21))

def combinedParameterBound (M n : ℕ) : ℕ := parameterProductMaximum M n + 10 * (exponentialParameterOffset M n +
    30) + exponentialParameterOffset M n * hEq7 n
def combinedGrowthBound (M n : ℕ) : ℕ := combinedParameterBound M n ^ 2 + 10 ^ 6 * (hWMeasurable M n + 1) ^ 3 +
    parameterProductMaximum M n + 11 * n + 20 + 10 ^ 30
def LatticeExpr (M n : ℕ) : ℕ := 3 ^ combinedGrowthBound M n

def growthBoundsFromScaleThreshold : Prop := ∀ (M n : ℕ) (J : ℝ), (LatticeExpr M n : ℝ) ≤ J → tThreshold ≤ Real.log J ∧
  10 ^ 6 * ((hWMeasurable M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (exponentialParameterOffset M n * hEq7 n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → ContainsSpecialLinear2 n (exponentialParameterOffset M n) (parameterProductMaximum M n) c₀ J (Real.log J)

def plainLimitDataAboveThreshold : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A) (c₀ : ℝ) (M : ℕ), d.DegreeEstimates c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (LatticeExpr M n : ℝ) ≤ J →
    ∃ W : Setup2 d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = exponentialParameterOffset M n ∧ W.C = parameterProductMaximum M n ∧
        W ∈ {W : Setup2 d n | tThreshold ≤ W.t}

def CenteredCoordApproxCertificateExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W :
    Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊W.t ^ (W.b + 5)⌋₊) ∧ ApproxCertificate d W.c₀ W.b W.C W.J
        (quadraticScaleSum W.J W.Λ) W.ζ j z (PrimeCoordinates.centeredCoord z 0) y badLocus err

def fiberIdentityGramEstimate : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W :
      PrimeCoordinates.ResidueClosureModel p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ),
  𝒥.SatisfiesFiberIdentity → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) → 2 * k + 8 ≤ p →
  CoordinateUpdateGramBound (combinationFromSystem 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.windowLogWidth η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.windowLogWidth η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def primeCountLowerBound : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (primeCountDyadicTen J : ℝ)

def AckermannAndIntervalFirstMomentBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ quadraticScaleSum W.J W.Λ ∧ quadraticScaleSum W.J W.Λ ≤
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * quadraticScaleSum W.J W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ ≤ 2 / 5 * ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2

def primeInterval (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ primeInterval J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def primeCountToIntervalSelection : Prop := primeCountLowerBound → primeIntervalSelection

def SingleCoordReductionApproximation : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.integerStepBound ∧ d.D y ≤ (1 + W.sqrtSlack) * ((j :
        ℕ) + 1) * quadraticScaleSum W.J W.Λ * z + W.certificateErrorBound ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeCountDyadicTen W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primeInterval W.J, P ∉ B → ∃ E, ModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.approxErrorBound
def CoordApproximationOfCertificate : Prop := CenteredCoordApproxCertificateExistence → SingleCoordReductionApproximation

def InterlacingAndCoordinateGramBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  (∀ P ∈ primeInterval W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    CoordinateUpdateGramBound (W.ζ P) (quadraticScaleSum W.J W.Λ) α γ a k (W.updateWeightBound k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.updateWeightBound k s ∧ W.updateWeightBound k s ≤ n * ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def GramBoundsOfFiberIdentityEstimate : Prop := fiberIdentityGramEstimate → InterlacingAndCoordinateGramBounds

def PrimeIntervalZetaLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n), ∀ P ∈ primeInterval W.J,
  PrimePowerCombinationLaws (W.ζ P) (quadraticScaleSum W.J W.Λ) (linearBudget W.J W.Λ) (ceilLogPow W.b W.J) ∧
  CoordinateModels.IsAdmissibleZeta (W.ζ' P) (CoordinateModels.intervalFirstMomentSum (etaOfScale W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.gramScale * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Uniform2 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def FrobeniusDataOfPrescribedSizes : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : PrimePowerApproximationData d n, ParameterSet S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def FrobeniusDataOfScaleEstimates : Prop := primeIntervalSelection → SingleCoordReductionApproximation →
    InterlacingAndCoordinateGramBounds → PrimeIntervalZetaLaws → AckermannAndIntervalFirstMomentBounds →
    FrobeniusDataOfPrescribedSizes

def frobeniusParameterErrorBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S :
    PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ), ParameterSet S b J t →
  ContainsSpecialLinear2 n b C S.c₀ J t → S.levelBounds3 ≤ 5 * J ^ 5 ∧ S.translateWitt ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.entropyErrorBound p ≤ S.lam / t ^ 6

def limitEstimateLaws : Prop :=
  linearApproachMonotonicity ∧ linearApproachProduct ∧ linearApproachSum ∧ linearApproachPower ∧
      linearApproachSquareRoot ∧ linearApproachNatCast ∧ linearApproachFiniteSum ∧
  mostPrimesMonotonicity ∧ mostPrimesConjunction ∧ mostPrimesFiniteIntersection ∧ mostPrimesExistence ∧
      mostPrimesOfUniversal ∧ mostPrimesOfLogWeightedBound ∧ mostPrimesUnitCriterion ∧
  plainLimitDataAboveThreshold ∧ FrobeniusDataOfPrescribedSizes ∧ frobeniusParameterErrorBounds

end ArithmeticCore.E
