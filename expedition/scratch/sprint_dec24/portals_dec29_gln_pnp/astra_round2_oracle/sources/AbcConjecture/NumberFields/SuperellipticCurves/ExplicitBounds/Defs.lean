module
public import AbcConjecture.NumberFields.SuperellipticCurves.Defs

@[expose] public section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds

open NumberField Height Real Module Polynomial AbcNumberFields.CurveCount

def SuperUniformWith (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, IsHyperbolicSuperelliptic N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (affinePoints N f).encard ≤ B N s d

def SplitWith (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, Hyperbolic N (k + 2) → SplitBound N k e (S N k e)

def UpperBound (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, Normalised ρ →
    ∀ (x₀ : L) (Y : Finset L), rootPoly ρ x₀ ≠ 0 →
      (∀ x ∈ Y, rootPoly ρ x ≠ 0 ∧ (∃ z : L, z ^ N * rootPoly ρ x₀ = rootPoly ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + moduliHeight ρ + e)) →
      Y.card ≤ B

def UpperWith (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, Hyperbolic N (k + 2) → UpperBound N k e K (U N k e K)

def topBound (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def splitBound (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds
