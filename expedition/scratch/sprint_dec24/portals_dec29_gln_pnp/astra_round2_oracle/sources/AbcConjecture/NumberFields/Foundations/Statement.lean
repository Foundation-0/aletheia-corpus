module
public import AbcConjecture.Foundations.Statement.AbcConjecture

@[expose] public section

namespace AbcVojtaHyperbolicity

open NumberField Height IsDedekindDomain Real Module

def natRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NatAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

def AbcOverIntegers : Prop := ∀ ε > 0, ∃ K, NatAt ε K

def AbcQEff : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NatAt (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def normalizedLogRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def HeightBoundAtDegree (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * normalizedLogRadical x + A * (1 + log |(discr F : ℝ)|)

def UniformAt (ε : ℝ) : Prop := ∀ d, ∃ A, HeightBoundAtDegree d ε A

def Uniform : Prop := ∀ ε > 0, UniformAt ε

def UniformEff : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, HeightBoundAtDegree d (1 / (n + 1)) (A d n)

def UniformOne : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, HeightBoundAtDegree d ε (A d)

end AbcVojtaHyperbolicity
