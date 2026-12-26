/- Reading edition
Defines uniform point counting statements for squarefree superelliptic equations and
normalized split models, together with reciprocal difference heights and sets of
exceptional finite places.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Arithmetic.W.WeightedRadicalsAndReductionInvariants

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module Polynomial ArithmeticCore.ProjectiveVanishingOrders

def Hyperbolic2 (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def AdjustedHyperbolic (N s : ℕ) : Prop := if N ∣ s then Hyperbolic2 N (s - 1) else Hyperbolic2 N s

def superellipticPoints2 {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def UniformSuperellipticPointBound2 : Prop :=
  ∀ N s d : ℕ, AdjustedHyperbolic N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (superellipticPoints2 N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def prependZero (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def IsNormalizedRootConfiguration (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (prependZero ρ)

def rootDifferenceProduct4 (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - prependZero ρ a)

def reciprocalVandermondeProduct (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - prependZero ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - prependZero ρ p.1)⁻¹ - (x - prependZero ρ p.2)⁻¹)

variable [NumberField L]

def reciprocalDifferenceHeight (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - prependZero ρ a)⁻¹

def rootHeightSum2 (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def badRootPlaces (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ projectiveVanishingOrder v (prependZero ρ a - prependZero ρ b) ≠ 0}

def pointDifferencePlaces (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, projectiveVanishingOrder v (x - prependZero ρ a) ≠ 0}

def placeLogNormSum (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, logNorm2 v

end Roots

def SplitPointCountBoundAt (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * rootDifferenceProduct4 ρ x) →
      X.card ≤ B

def Split2 (N k e : ℕ) : Prop := ∃ B : ℕ, SplitPointCountBoundAt N k e B

def UniformPowerClassCardBound (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ →
    ∀ (x₀ : L) (Y : Finset L), rootDifferenceProduct4 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, rootDifferenceProduct4 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + rootHeightSum2 ρ + e)) →
      Y.card ≤ B

end ArithmeticCore.ReciprocalDifferenceHeights
