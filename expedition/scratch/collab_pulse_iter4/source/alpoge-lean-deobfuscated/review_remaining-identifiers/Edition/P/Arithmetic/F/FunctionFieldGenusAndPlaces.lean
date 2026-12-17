/- Reading edition
Defines one variable function fields with algebraically closed constants, places
containing the constants, regular differentials, the genus as the dimension of their span,
and the set of rational places.
-/

module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Module

section Curves2
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure IsOneVarFunctionField : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def ContainsConstants (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def RegularAt2 (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def IsRegularDifferential (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, ContainsConstants F K O → RegularAt2 F K O s

def genus2 : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | IsRegularDifferential F K s})

def positive_genus_bound_after_three_jumps : Set (ValuationSubring K) :=
  {O | ContainsConstants F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end Curves2

end ArithmeticCore.HankelDeterminantsAndCurves
