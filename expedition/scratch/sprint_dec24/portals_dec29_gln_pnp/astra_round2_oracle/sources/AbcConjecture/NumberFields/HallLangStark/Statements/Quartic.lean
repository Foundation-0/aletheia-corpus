module
public import AbcConjecture.NumberFields.HallLangStark.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def QuarticIdentities : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    IsRootTuple a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def PathArchimedean : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → IsRootTuple a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖pathProduct t σ‖

def PathArchimedeanOf : Prop := QuarticIdentities → PathArchimedean

def PathLocal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → IsRootTuple (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      ordAt v (pathProduct t σ) + ordAt v ((natRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        ordAt v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * ordAt v (6 : F)

def PathLocalOf : Prop := QuarticIdentities → PathLocal

def PathHeight : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsRootTuple (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (natRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (pathProduct t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def PathHeightOf : Prop := PathArchimedean → PathLocal → QuarticIdentities → PathHeight

end AbcNumberFields.LangStark
