/- Reading edition
Defines local and global inequalities relating reciprocal difference heights, weighted
prime sums, power relations and the exceptional primes contributed by a reference point.
-/

module
public import P.Arithmetic.S.SuperellipticPointCountingFramework
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module ArithmeticCore.ProjectiveVanishingOrders

def ReciprocalHeightComparison : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), IsNormalizedRootConfiguration ρ →
      rootDifferenceProduct4 ρ x ≠ 0 →
    logHeight₁ x ≤ reciprocalDifferenceHeight ρ x + finrank ℚ L * log 2 ∧
      rootHeightSum2 ρ ≤ 3 * (k + 1) * (reciprocalDifferenceHeight ρ x + finrank ℚ L * log 2)

def LocalVandermondeOrderBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), IsNormalizedRootConfiguration ρ → rootDifferenceProduct4 ρ x ≠ 0 → rootDifferenceProduct4 ρ x₀ ≠ 0 →
    z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ x → v ∉ badRootPlaces ρ →
        v ∉ pointDifferencePlaces ρ x₀ → v ∈ pointDifferencePlaces ρ x →
    ∀ m : ℤ, (∀ a, m ≤ projectiveVanishingOrder v (x - prependZero ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        projectiveVanishingOrder v (reciprocalVandermondeProduct ρ x) - ((k + 3).choose 2 : ℤ) * m

def WeightedPrimeLogBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), IsNormalizedRootConfiguration ρ →
        rootDifferenceProduct4 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ projectiveVanishingOrder v (x - prependZero ρ a)⁻¹) →
      (w v : ℤ) ≤ projectiveVanishingOrder v (reciprocalVandermondeProduct ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * logNorm2 v ≤
      ((k + 3).choose 2 : ℝ) * reciprocalDifferenceHeight ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def NewPrimeLogBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), IsNormalizedRootConfiguration ρ →
    rootDifferenceProduct4 ρ x ≠ 0 → rootDifferenceProduct4 ρ x₀ ≠ 0 → z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * placeLogNormSum (pointDifferencePlaces ρ x \
        (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * reciprocalDifferenceHeight ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def NewPrimeBoundAssembly : Prop := LocalVandermondeOrderBound → WeightedPrimeLogBound → NewPrimeLogBound

def SupportLogHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), placeLogNormSum {v : HeightOneSpectrum (𝓞 L) | projectiveVanishingOrder v y ≠ 0} ≤
    2 * logHeight₁ y

def SupportBoundAssembly : Prop := ZeroSumHeightBound → PoleSumHeightBound → FiniteVanishingOrderSupport → SupportLogHeightBound

def ExceptionalPrimeLogBound : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), IsNormalizedRootConfiguration ρ →
    rootDifferenceProduct4 ρ x ≠ 0 → rootDifferenceProduct4 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      placeLogNormSum (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀) ≤ c * (reciprocalDifferenceHeight ρ x + finrank ℚ L)

def ExceptionalBoundAssembly : Prop := ReciprocalHeightComparison → SupportLogHeightBound → FiniteVanishingOrderSupport →
    ExceptionalPrimeLogBound

end ArithmeticCore.ReciprocalDifferenceHeights
