/- Reading edition
Defines the rings of elements integral at finite or infinite places relative to a
transcendental element, and normalized bases describing both rings with a unit first
vector and trace zero others.
-/

module
public import P.Arithmetic.F.FunctionFieldGenusAndPlaces
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField

section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def finiteIntegralRing (t : K) : Set K := {x | ∀ O : ValuationSubring K, ContainsConstants k K O → t ∈ O → x ∈ O}

def infiniteIntegralRing (t : K) : Set K := {x | ∀ O : ValuationSubring K, ContainsConstants k K O → t ∉ O → x ∈ O}

open Classical in
def differentialRatio (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0

structure IsIntegralBasisPair {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ finiteIntegralRing k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ infiniteIntegralRing k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))

structure IsNormalizedIntegralBasis {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends IsIntegralBasisPair k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0

end Reduced

end ArithmeticCore.HankelDeterminantsAndCurves
