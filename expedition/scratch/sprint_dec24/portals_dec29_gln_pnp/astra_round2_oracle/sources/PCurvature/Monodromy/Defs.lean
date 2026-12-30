import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
namespace PCurvatureTheory.Monodromy
open MvPolynomial
variable {K : Type} [CommRing K] {ξ : Type}

def point (z : ξ → K) : Ideal (MvPolynomial ξ K) := RingHom.ker (eval z)

abbrev Trunc (ξ K : Type) [CommRing K] (k : ℕ) := MvPolynomial ξ K ⧸ idealOfVars ξ K ^ k

def closure {F : Type} [CommRing F] (ι : F →+* K) (z : ξ → K) : Ideal (MvPolynomial ξ K) :=
  (RingHom.ker (eval₂Hom ι z)).map (map ι)

end PCurvatureTheory.Monodromy
