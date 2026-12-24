/- Reading edition
Defines a polynomial transformation multiplying each coefficient by Δ raised to the
truncated difference between a target degree and its monomial degree.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def scaleByDegreeDeficit {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

end ArithmeticCore
