module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Defs
public import AbcConjecture.NumberFields.SuperellipticCurves.Statements.LocalDefects

@[expose] public section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds

def exceptC (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def pointA (N k : ℕ) : ℕ := N * (k + 2).choose 2

def pointJ (N k : ℕ) : ℕ := 3 * (3 * k + 4) * pointA N k

def pointN (N k K : ℕ) : ℕ := 3 * pointA N k * (exceptC k + K * (3 * k + 4))

def pointC (N k e K C : ℕ) : ℕ :=
  3 * pointA N k * (exceptC k * e + 2 * (pointN N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module AbcNumberFields.CurveCount

def ExceptionalCountWith : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), Normalised ρ →
    rootPoly ρ x ≠ 0 → rootPoly ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normSum (badSet ρ ∪ meetSet ρ x₀) ≤ exceptC k * (configHeight ρ x + finrank ℚ L)

def PointBoundWith : Prop :=
  ∀ N k e K C : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, Normalised ρ → ∀ (x₀ : L) (x : Fin (pointN N k K + 1) → L), rootPoly ρ x₀ ≠ 0 →
      (∀ i, rootPoly ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * rootPoly ρ x₀ = rootPoly ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + moduliHeight ρ + e)) →
      ∑ i, configHeight ρ (x i) ≤ normSum (badSet ρ ∪ ⋃ i, meetSet ρ (x i)) +
          1 / ((pointJ N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + moduliHeight ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ pointC N k e K C

def PointBoundWithOf : Prop := ExceptionalCountWith → PointBoundWith

end

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds
