import Mathlib
import GaussianModel.Ramanujan.Statement

noncomputable section
namespace FormsOfAllRanks.Statement
open NumberField IsDedekindDomain MeasureTheory RamanujanBound.Statement
open scoped AdeleRing SchwartzMap

structure Eigenform (n : ℕ) (E : Type) [Field E] [NumberField E] where
  φ : GL (Fin n) 𝔸[E] → ℂ
  S : Finset (HeightOneSpectrum (𝓞 E))
  α : HeightOneSpectrum (𝓞 E) → Fin n → ℂ
  cusp : IsCuspForm φ
  satake : ∀ p ∉ S, HasSatake p φ (α p)

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def Eigenform.factor (f : Eigenform n E) (s : ℂ) (p : {p // p ∉ f.S}) : ℂ := ∏ i, (1 - f.α p i / (p.1.asIdeal.absNorm : ℂ) ^ s)⁻¹

def RiemannHypothesis : Prop := ∀ (E : Type) [Field E] [NumberField E], ∀ n ≥ 2, ∀ f : Eigenform n E,
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0

def RankOne : Prop := ∀ (E : Type) [Field E] [NumberField E] (f : Eigenform 1 E), ∃ (L : ℂ → ℂ) (k : ℕ) (τ : ℝ), k ≤ 1 ∧ Differentiable ℂ L ∧
  (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s / (s - τ * .I - 1) ^ k)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0

def ideleNorm (x : 𝔸[E]ˣ) : ℝ := (∏ w : InfinitePlace E, ‖x.1.1 w‖ ^ w.mult) * ∏ᶠ p : HeightOneSpectrum (𝓞 E), ‖x.1.2 p‖

open Classical in
variable (n E) in
structure TestFunction where
  infinite : 𝓢(Fin n → Fin n → mixedEmbedding.mixedSpace E, ℂ)
  finite : (Fin n → Fin n → FiniteAdeleRing (𝓞 E) E) → ℂ
  constant : IsLocallyConstant finite
  compact : HasCompactSupport finite

open Classical in
def Eigenform.integrand (f : Eigenform n E) (F : TestFunction n E) (s : ℂ) (g : GL (Fin n) 𝔸[E]) : ℂ :=
  F.infinite (fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace E (g i j).1) * F.finite (fun i j => (g i j).2) * f.φ g *
    (ideleNorm g.det : ℂ) ^ (s + (n - 1) / 2)

def CriticalLine : Prop := ∀ (E : Type) [Field E] [NumberField E], ∀ n ≥ 2, ∀ (f : Eigenform n E)
    [MeasurableSpace (GL (Fin n) 𝔸[E])] [BorelSpace (GL (Fin n) 𝔸[E])] (μ : Measure (GL (Fin n) 𝔸[E])) [μ.IsHaarMeasure],
  ∃ Z : TestFunction n E → ℂ → ℂ, (∀ F, Differentiable ℂ (Z F)) ∧
    (∀ F (s : ℂ), n < s.re → Integrable (f.integrand F s) μ ∧ Z F s = ∫ g, f.integrand F s g ∂μ) ∧ ∀ ρ : ℂ, (∀ F, Z F ρ = 0) → ρ.re = 1 / 2

def EigenformsExist : Prop := ∀ (E : Type) [Field E] [NumberField E] (n), Nonempty (Eigenform n E)

end FormsOfAllRanks.Statement
