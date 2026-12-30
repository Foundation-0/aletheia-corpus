import PCurvature.Units.UniversalOperator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section
namespace PCurvatureTheory.Diag
open MvPolynomial
open scoped PowerSeries
variable {R ι : Type*} [CommRing R] {k : ℕ}

def Low (w : ι → ℕ) (d : ℤ) (f : MvPolynomial ι R) : Prop := ∀ m ∈ f.support, 2 * (Finsupp.weight w m : ℤ) ≤ d

def Slow (w : ι → ℕ) (a : (MvPolynomial ι R)⟦X⟧) : Prop := ∃ C : ℤ, ∀ m : ℕ, Low w (m + C) (PowerSeries.coeff m a)

def centred (l : ι → R) (ν : ι) : MvPolynomial ι R := X ν + C (l ν)

def pair (θ : Matrix (Fin k) (Fin k) R⟦X⟧) : MvPolynomial (Fin k) R →ₗ[R] R :=
  (basisMonomials (Fin k) R).constr R fun e => (Matrix.of fun a b => ((e a).factorial : R) * PowerSeries.coeff (e a) (θ a b)).det

variable (R) in
def ell (b : Fin k) : MvPolynomial (Fin k) R := (-1) ^ (b : ℕ) * esymm (Fin k) R (b + 1)

end PCurvatureTheory.Diag
