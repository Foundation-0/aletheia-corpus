module
public import AbcConjecture.NumberFields.EllipticHeight.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.EllipticHeight

open NumberField IsDedekindDomain Real Module AbcVojtaHyperbolicity Height

def PosLogFinitePlace : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(ordAt v x : ℝ)) * logNorm v

def PoleSumLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(ordAt v x : ℝ)) * logNorm v) ≤ logHeight₁ x

def OrdInv : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    ordAt v x⁻¹ = -ordAt v x

def ZeroSumLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (ordAt v x : ℝ) * logNorm v) ≤ logHeight₁ x

def LogHeightNatCast : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def HeightSubOneLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def OrdSupportFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | ordAt v x ≠ 0}.Finite

def TruncatedCountingSplit : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      normalizedLogRadical x ≤ weightedCount a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (ordAt v x : ℝ) * logNorm v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (ordAt v (x - 1) : ℝ) * logNorm v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(ordAt v x : ℝ)) * logNorm v)) / finrank ℚ F

def WeightedOfSharp : Prop :=
  PoleSumLe → ZeroSumLe → HeightSubOneLe → TruncatedCountingSplit → UniformSharp → WeightedSharp

def WeightedOfWeak : Prop :=
  PoleSumLe → ZeroSumLe → HeightSubOneLe → TruncatedCountingSplit → Uniform → WeightedWeak

end AbcNumberFields.EllipticHeight
