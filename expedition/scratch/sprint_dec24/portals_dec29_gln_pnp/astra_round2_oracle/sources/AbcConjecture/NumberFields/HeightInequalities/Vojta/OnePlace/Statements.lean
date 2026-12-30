module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Merge
open AbcNumberFields.V.Rational NumberField Module AbcVojtaHyperbolicity
open AbcNumberFields.UniformInequality (lh lD)

def ProductFormulaLog : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def HeightFacts : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def AbsNormLe : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def FinitePartLe : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      lp (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def DenominatorIdeal : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def DenominatorSized : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * lD F

def DenominatorCoprime : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), lD F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ lh n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * lD F

def QuotientGenerator : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → lD F ≤ H → lh L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ lh U ≤ K * H ∧ lh M ≤ K * lD F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      lp (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        lp (Algebra.norm ℤ U) + K * lD F

def ReduceCombination : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → lD F ≤ H → lh L₀ ≤ H →
    (∀ f, lh (L f) ≤ H) → lh x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, lh (g f) ≤ K * H) ∧ lh μ ≤ K * H

def InfinitePart : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), lD F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ lh (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ lh (w f i) ≤ ν) ∧
      (∀ f, lh (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * lD F

def DenominatorIdealOf : Prop := CommonDenominator → DenominatorIdeal
def DenominatorSizedOf : Prop := Prescribed → DenominatorIdeal → DenominatorSized
def DenominatorCoprimeOf : Prop := HouseLaws → Prescribed → DenominatorIdeal → FinitePartLe → DenominatorCoprime
def QuotientGeneratorOf : Prop := HouseLaws → Prescribed → QuotientGenerator
def ReduceCombinationOf : Prop := HouseLaws → SmallResidue → ReduceCombination
def InfinitePartOf : Prop := HouseLaws → Prescribed → HeightFacts → DenominatorSized → InfinitePart
def MergeOfParts : Prop := HouseLaws → CommonDenominator → HeightFacts → ProductFormulaLog → AbsNormLe →
  DenominatorCoprime → QuotientGenerator → ReduceCombination → InfinitePart → Merge

theorem mergeOf_of (product : ProductFormulaLog) (absNorm : AbsNormLe) (finitePart : FinitePartLe)
    (heights : HeightFacts) (ideal : DenominatorIdealOf) (sized : DenominatorSizedOf)
    (coprime : DenominatorCoprimeOf) (quotient : QuotientGeneratorOf) (reduce : ReduceCombinationOf)
    (infinite : InfinitePartOf) (parts : MergeOfParts) : MergeOf := fun laws prescribed residue denominator =>
  parts laws denominator heights product absNorm (coprime laws prescribed (ideal denominator) finitePart)
    (quotient laws prescribed) (reduce laws residue)
    (infinite laws prescribed heights (sized prescribed (ideal denominator)))

end AbcNumberFields.Extra.Vojta.Merge
