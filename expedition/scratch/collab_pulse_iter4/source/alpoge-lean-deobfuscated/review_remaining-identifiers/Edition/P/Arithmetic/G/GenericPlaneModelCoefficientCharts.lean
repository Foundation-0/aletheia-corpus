/- Reading edition
Defines the rational polynomial ring of bivariate coefficients, coefficient charts cut out
by equations and a nonvanishing condition, and the generic polynomial over a prime
quotient’s fraction field.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial

abbrev CoefficientRing (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def coeffGrid {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def InCoefficientChart {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (CoefficientRing n)) (f : CoefficientRing n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev residueFractionField {n : ℕ} (℘ : Ideal (CoefficientRing n)) [℘.IsPrime] : Type := FractionRing (CoefficientRing n ⧸ ℘)

def genericModelPolynomial {n : ℕ} (℘ : Ideal (CoefficientRing n)) [℘.IsPrime] : (residueFractionField ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (CoefficientRing n ⧸ ℘) (residueFractionField ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end ArithmeticCore.HankelDeterminantsAndCurves
