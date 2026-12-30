import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations
open Filter
variable {Z : Flow}

structure AnyPrimes (Z : Flow) where
  P : Type
  cls : P → Z
  pos_pos (p) : 0 < Z.pos (cls p)
  mertens : ∃ c > 0, ∃ᶠ t in atTop, ∃ s : Finset P, (∀ p ∈ s, |Z.pos (cls p) - t| ≤ 1) ∧ c ≤ ∑ p ∈ s, Z.pos (cls p) / Z.exp (cls p)

structure AnyCode (L : Lin) [World L] (π : AnyPrimes Z) extends PrimeDivisors L π.P where
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  rk_eq (z) : rk (A z) = rk (A 1)
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • div p) (A (z * π.cls p)) (A z) ≤ ε
  le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X

end GaussianFoundations
