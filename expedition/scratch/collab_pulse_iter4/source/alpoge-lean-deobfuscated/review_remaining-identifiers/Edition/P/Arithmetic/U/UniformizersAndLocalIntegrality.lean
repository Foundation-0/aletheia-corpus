/- Reading edition
Defines uniformizers of valuation rings, places lying over zeros of a polynomial in a
transcendental element, differentials integral at a place, and elements integral at all
places over those zeros.
-/

module
public import P.Arithmetic.I.IntegralBasesOverRationalFunctions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsUniformizer (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def TowerMatchesFrame (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  ContainsConstants k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def IsIntegralDifferentialAt (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def zeroLocusIntegralRing (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, TowerMatchesFrame k K t P O → x ∈ O}

end Local

end ArithmeticCore.HankelDeterminantsAndCurves
