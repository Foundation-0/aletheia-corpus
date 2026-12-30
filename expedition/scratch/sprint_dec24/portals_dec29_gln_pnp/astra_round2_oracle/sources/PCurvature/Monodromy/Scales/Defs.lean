import PCurvature.Monodromy.Defs
import PCurvature.Hull.Use.Defs

noncomputable section
namespace PCurvatureTheory.Monodromy
open MvPolynomial Module Hull
variable {ξ X Λ R : Type} [Fintype X] [Fintype Λ] [NormedCommRing R] [NormedAlgebra ℂ R]

def FromFamily (p : X → MvPolynomial ξ ℂ) (rel : Set (MvPolynomial ξ ℂ)) (d ν B : ℕ) (β : ℝ) (Q : Λ → X → ℂ) : Prop :=
  ∃ ζ : MvPolynomial ξ ℂ →ₐ[ℂ] Matrix (Fin ν) (Fin ν) (MvPolynomial (Fin d) ℂ), (∀ h ∈ rel, ζ h = 0) ∧
    (∀ s i j, (ζ (.X s) i j).totalDegree ≤ B ∧ ∀ α, ‖(ζ (.X s) i j).coeff α‖ ≤ β) ∧
    ∀ l, Combo {v | ∃ t : Fin d → ℂ, ‖t‖ ≤ 1 ∧ ∃ i j, v = fun x => eval t (ζ (p x) i j)} β (Q l)

def Controls (p : X → R) (I : Submodule ℂ R) (β η : ℝ) (Q : Λ → X → ℂ) : Prop :=
  ∀ (o : R) (a : X → ℂ), ∃ i ∈ I, ‖o * ∑ x, a x • p x - i‖ ≤ ‖o‖ * (β * ‖fun l => ∑ x, Q l x * a x‖ + η * ‖a‖)

end PCurvatureTheory.Monodromy
