module
public import AbcConjecture.NumberFields.Vojta.Effective.Statement
public import AbcConjecture.NumberFields.Statement.Explicit

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities

def FramesRatWith (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), Tangent ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, tangentJac x v (a w) ≠ 0) → (∀ w, tangentJac x v (b w) ≠ 0) →
        frameSum (tangentJac x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def FramesRatTower : Prop := FramesRatWith fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

def IntTermsTower : Prop :=
  IntTermsWith (fun g => tower 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => tower 4 (10 ^ 18 * (g + 1) ^ 10)

end AbcNumberFields.V.Four
