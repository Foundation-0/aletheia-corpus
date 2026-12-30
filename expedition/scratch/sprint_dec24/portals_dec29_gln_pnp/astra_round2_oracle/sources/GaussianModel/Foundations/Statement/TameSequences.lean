import GaussianModel.Foundations.Statement.Category

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement

def h₀ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (s + w) 0 ∂slopes E
def h₁ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (-s - w) 0 ∂slopes E

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, Numbers (C n)]

def IsTame (ξ : ℕ → ℝ) : ObjectProperty (∀ n, C n) := fun E =>
  (∀ n, IsBundle (E n)) ∧ (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) ∧
    ∀ ε > 0, ∃ a, ∀ᶠ n in hyperfilter ℕ, h₀ (E n) (-(a * (ξ n).exp)) + h₁ (E n) (a * (ξ n).exp) ≤ ε * (ξ n).exp

def AreConstants : ObjectProperty (∀ n, C n) := fun U => (∀ n, IsConstant (U n)) ∧ ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (U n) ≤ r

abbrev TameSeq (ξ : ℕ → ℝ) := (IsTame C ξ).FullSubcategory
abbrev ConstSeq := (AreConstants C).FullSubcategory

end GaussianFoundations.Cat
