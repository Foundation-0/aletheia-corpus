import AbcConjecture.NumberFields.Foundations.UniformReduction

namespace AbcNumberFields.E.Bounds
open NumberField IsDedekindDomain

def HtRat : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcVojtaHyperbolicity.ht ((a : ℚ) / c) = Real.log c

def ValRat : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def NormInjRat : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def RationalRadicalBound : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcVojtaHyperbolicity.normalizedLogRadical ((a : ℚ) / c) ≤ Real.log (AbcVojtaHyperbolicity.natRadical (a * b * c))

def RationalRadicalBoundOf : Prop := ValRat → NormInjRat → RationalRadicalBound

def AtMonoA : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcVojtaHyperbolicity.HeightBoundAtDegree d ε A → AbcVojtaHyperbolicity.HeightBoundAtDegree d ε A'

def NatAtOfAt : Prop :=
  HtRat → RationalRadicalBound → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcVojtaHyperbolicity.HeightBoundAtDegree 1 ε A → AbcVojtaHyperbolicity.NatAt ε ((3 ^ A : ℕ) : ℝ)

end AbcNumberFields.E.Bounds
