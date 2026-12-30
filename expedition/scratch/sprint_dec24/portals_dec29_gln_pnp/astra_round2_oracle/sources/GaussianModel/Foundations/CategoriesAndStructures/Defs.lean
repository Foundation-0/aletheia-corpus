import GaussianModel.Foundations.Statement.Category
import GaussianModel.Foundations.Defs.Code

namespace GaussianFoundations.Statement
open CategoryTheory Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {Z : Flow} (π : Primes Z) (τ : Twists C π.P)
  {W : C} (A : Z → Subobject W)

structure IsCode : Prop where
  constant : IsConstant W
  rank_one : rank W = 1
  subbundle (z) : IsSubbundle (A z)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (A z) (A z') < ε
  height_le : ∃ c, ∀ z, height (A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

def IsLipschitz : Prop := ∃ c, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p ^ j)) (A z) ≤ c * h

def IsFaithful : Prop := ∀ u, Z.pos u = 0 → (∀ z, A (z * u) = A z) → u = 1

def HasCode : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : Numbers C) (_ : Rules C)
    (τ : Twists C π.P) (W : C) (A : Z → Subobject W), IsCode π τ A ∧ IsLipschitz π τ A ∧ IsFaithful A

def CategoriesGiveWeil : Prop :=
  ∀ (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
    (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (τ : Twists C π.P) (W : C) (A : Z → Subobject W),
    Z.Lie → π.Independent → IsCode π τ A → IsLipschitz π τ A → IsFaithful A → π.WeilInequality

end GaussianFoundations.Statement
