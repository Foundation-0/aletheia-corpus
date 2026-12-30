import GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

def Hecke.ComesFrom (ψ φ : Hecke K) : Prop := ψ.𝔪 ≤ φ.𝔪 ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞

def Hecke.IsPrimitive (ψ : Hecke K) : Prop := ∀ φ, ψ.ComesFrom φ → φ.𝔪 = ψ.𝔪

open Classical in
def Hecke.completed (ψ : Hecke K) (s : ℂ) : ℂ := (((discr K).natAbs * ψ.𝔪.absNorm : ℕ) : ℂ) ^ (s / 2) *
  (∏ v : InfinitePlace K, if v.IsReal then Gammaℝ (s + ((ψ.n v).natAbs % 2 : ℕ) - ψ.t v * I) else Gammaℂ (s + ((ψ.n v).natAbs - ψ.t v * I) / 2)) *
    ∑' 𝔞 : Ideal (𝓞 K), ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s

structure CriticalLine (K : Type) [Field K] [NumberField K] : Prop where
  primitive (ψ : Hecke K) : ∃ φ, ψ.ComesFrom φ ∧ φ.IsPrimitive
  completed (ψ : Hecke K) : ψ.IsPrimitive → ∃ (ξ : ℂ → ℂ) (ε : ℂ), Differentiable ℂ ξ ∧
    ((∀ s, 1 < s.re → ξ s = ψ.completed s) ∨ ∃ a, ψ.IsPower a ∧ ∀ s, 1 < s.re → ξ s = (s - a) * (s - a - 1) * ψ.completed s) ∧
    (∀ s, ξ s = ε * conj (ξ (1 - conj s))) ∧ ∀ s, ξ s = 0 → s.re = 1 / 2
  strip (ψ : Hecke K) : ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 0 < s.re → ¬ψ.IsPower (s - 1) → L s = 0 → s.re = 1 / 2

end GaussianFoundations.Statement
