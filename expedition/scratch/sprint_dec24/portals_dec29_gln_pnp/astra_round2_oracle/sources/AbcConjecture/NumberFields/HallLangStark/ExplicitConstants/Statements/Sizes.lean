module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def PathArchimedeanHalf : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → IsRootTuple a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖pathProduct t σ‖

def PathArchimedeanHalfOf : Prop := QuarticIdentities → PathArchimedeanHalf

def PathHeightWith (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsRootTuple (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (natRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (pathProduct t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def PathHeightWithOf : Prop := PathArchimedeanHalf → PathLocal → QuarticIdentities → PathHeightWith 9

def FivePointSizesWith (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsRootTuple (a : F) x y t →
      Function.Injective t ∧
      collisions (fivePoints t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      crossRatioSum (fivePoints t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def FivePointSizesWithOf : Prop := QuarticIdentities → FivePointSizesWith 50400

def TameDiscriminantWith : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (natRadical m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end AbcNumberFields.LangStark.HallLangStarkExplicit
