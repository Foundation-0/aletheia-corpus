/- Reading edition
Defines propositions characterizing finite-chart integral elements, existence of ratios of
regular differentials, integral bases at finite and infinite charts, and transfers between
them via matrix factorization.
-/

module
public import P.Arithmetic.I.IntegralBasesOverRationalFunctions
public import P.Arithmetic.H.HankelFiltrationMatrixStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField

def EverywhereIntegralIsConstant : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], IsOneVarFunctionField k K →
  ∀ x : K, (∀ O : ValuationSubring K, ContainsConstants k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def FiniteChartIntegralCharacterization : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ finiteIntegralRing k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def DifferentialsRankOne : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsOneVarFunctionField k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def RegularDifferentialRatioExists : Prop := DifferentialsRankOne → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsOneVarFunctionField k K → 2 ≤ genus2 k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), IsRegularDifferential k K s₁ ∧ IsRegularDifferential k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def FiniteChartIntegralBasis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsOneVarFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ finiteIntegralRing k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def IntegralClosureAtInfinity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsOneVarFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ infiniteIntegralRing k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def RationalLatticeBasisTransfer : Prop := RationalMatrixFactorization → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsOneVarFunctionField k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ finiteIntegralRing k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ infiniteIntegralRing k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), IsIntegralBasisPair k K t ω d

def NormalizeTwoLatticeBasis : Prop := EverywhereIntegralIsConstant → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsOneVarFunctionField k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    IsIntegralBasisPair k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), IsNormalizedIntegralBasis k K t ω' d' l₀

end ArithmeticCore.HankelDeterminantsAndCurves
