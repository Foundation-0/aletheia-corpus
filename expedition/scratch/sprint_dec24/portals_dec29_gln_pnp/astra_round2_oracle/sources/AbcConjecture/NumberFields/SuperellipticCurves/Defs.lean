module
public import AbcConjecture.NumberFields.Vojta.Statement
public import AbcConjecture.NumberFields.EllipticHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount

open NumberField Height IsDedekindDomain Real Module Polynomial AbcNumberFields.EllipticHeight

def Hyperbolic (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def IsHyperbolicSuperelliptic (N s : ℕ) : Prop := if N ∣ s then Hyperbolic N (s - 1) else Hyperbolic N s

def affinePoints {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def SuperUniform : Prop :=
  ∀ N s d : ℕ, IsHyperbolicSuperelliptic N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (affinePoints N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def roots (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def Normalised (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (roots ρ)

def rootPoly (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - roots ρ a)

def defectForm (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - roots ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - roots ρ p.1)⁻¹ - (x - roots ρ p.2)⁻¹)

variable [NumberField L]

def configHeight (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - roots ρ a)⁻¹

def moduliHeight (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def badSet (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ ordAt v (roots ρ a - roots ρ b) ≠ 0}

def meetSet (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, ordAt v (x - roots ρ a) ≠ 0}

def normSum (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, logNorm v

end Roots

def SplitBound (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, Normalised ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, rootPoly ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * rootPoly ρ x) →
      X.card ≤ B

def Split (N k e : ℕ) : Prop := ∃ B : ℕ, SplitBound N k e B

def Upper (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, Normalised ρ →
    ∀ (x₀ : L) (Y : Finset L), rootPoly ρ x₀ ≠ 0 →
      (∀ x ∈ Y, rootPoly ρ x ≠ 0 ∧ (∃ z : L, z ^ N * rootPoly ρ x₀ = rootPoly ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + moduliHeight ρ + e)) →
      Y.card ≤ B

end AbcNumberFields.CurveCount
