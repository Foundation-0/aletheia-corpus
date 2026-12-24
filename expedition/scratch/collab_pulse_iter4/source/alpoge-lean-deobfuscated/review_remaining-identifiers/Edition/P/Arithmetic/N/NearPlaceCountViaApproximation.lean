/- Reading edition
States that rational places near a fixed value number at most the degree over the
generator field, and reduces this to weak approximation for incomparable valuation rings
and incomparability of rational places.
-/

module
public import P.Arithmetic.F.FunctionFieldGenusAndPlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Module

def NearPlaceCountSingle : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsOneVarFunctionField F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ positive_genus_bound_after_three_jumps F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def IndependentApproximation2 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def RationalPlacesIncomparable : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsOneVarFunctionField F K →
  ∀ O O' : ValuationSubring K, O ∈ positive_genus_bound_after_three_jumps F K → O' ∈ positive_genus_bound_after_three_jumps F K → O ≤ O' → O = O'

def ValuationFiberBoundReduction : Prop := IndependentApproximation2 → RationalPlacesIncomparable → NearPlaceCountSingle

end ArithmeticCore.HankelDeterminantsAndCurves
