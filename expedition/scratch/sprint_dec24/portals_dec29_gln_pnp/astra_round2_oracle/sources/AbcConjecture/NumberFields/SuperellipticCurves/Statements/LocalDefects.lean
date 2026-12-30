module
public import AbcConjecture.NumberFields.SuperellipticCurves.Defs
public import AbcConjecture.NumberFields.EllipticHeight.WeightedAbc

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount

open NumberField Height IsDedekindDomain Real Module AbcNumberFields.EllipticHeight

def HeightFromConfig : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), Normalised ρ → rootPoly ρ x ≠ 0 →
    logHeight₁ x ≤ configHeight ρ x + finrank ℚ L * log 2 ∧
      moduliHeight ρ ≤ 3 * (k + 1) * (configHeight ρ x + finrank ℚ L * log 2)

def LocalDefect : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), Normalised ρ → rootPoly ρ x ≠ 0 → rootPoly ρ x₀ ≠ 0 →
    z ^ N * rootPoly ρ x₀ = rootPoly ρ x → v ∉ badSet ρ → v ∉ meetSet ρ x₀ → v ∈ meetSet ρ x →
    ∀ m : ℤ, (∀ a, m ≤ ordAt v (x - roots ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        ordAt v (defectForm ρ x) - ((k + 3).choose 2 : ℤ) * m

def DefectSum : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), Normalised ρ → rootPoly ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ ordAt v (x - roots ρ a)⁻¹) →
      (w v : ℤ) ≤ ordAt v (defectForm ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * logNorm v ≤
      ((k + 3).choose 2 : ℝ) * configHeight ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def MeetCount : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), Normalised ρ →
    rootPoly ρ x ≠ 0 → rootPoly ρ x₀ ≠ 0 → z ^ N * rootPoly ρ x₀ = rootPoly ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * normSum (meetSet ρ x \ (badSet ρ ∪ meetSet ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * configHeight ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def MeetCountOf : Prop := LocalDefect → DefectSum → MeetCount

def SupportCount : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), normSum {v : HeightOneSpectrum (𝓞 L) | ordAt v y ≠ 0} ≤
    2 * logHeight₁ y

def SupportCountOf : Prop := ZeroSumLe → PoleSumLe → OrdSupportFinite → SupportCount

def ExceptionalCount : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), Normalised ρ →
    rootPoly ρ x ≠ 0 → rootPoly ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normSum (badSet ρ ∪ meetSet ρ x₀) ≤ c * (configHeight ρ x + finrank ℚ L)

def ExceptionalCountOf : Prop := HeightFromConfig → SupportCount → OrdSupportFinite → ExceptionalCount

end AbcNumberFields.CurveCount
