/- Reading edition
States uniformizer existence, a regularity criterion for multiples of dt, a different
exponent bound for Dedekind extensions, and a trace-dual criterion, together with the
reduction combining them.
-/

module
public import P.Arithmetic.U.UniformizersAndLocalIntegrality
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField

def UniformizerExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, ContainsConstants k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, IsUniformizer K O π

def UniformizerDifferentialGeneration : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), ContainsConstants k K O →
    IsUniformizer K O π → ∀ u ∈ O, differentialRatio k K π u ∈ O

def RegularDifferentialCriterion : Prop := UniformizerDifferentialGeneration → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), ContainsConstants k K O →
    IsUniformizer K O π → ∀ s : K,
      IsIntegralDifferentialAt k K O (s • KaehlerDifferential.D k K t) ↔ s / differentialRatio k K t π ∈ O

def UniformizerDerivativeBound : Prop := UniformizerDifferentialGeneration → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → TowerMatchesFrame k K t P O → IsUniformizer K O π →
      differentialRatio k K t π * aeval t P / π ∈ O ∧ π / (differentialRatio k K t π * aeval t P) ∈ O

def DifferentExponentLtRamification : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def LocalTraceDualCriterion : Prop := DifferentExponentLtRamification → UniformizerExistence → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ zeroLocusIntegralRing k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, TowerMatchesFrame k K t P O → ∀ π : K, IsUniformizer K O π → s * aeval t P / π ∈ O

def RegularDifferentialTraceCriterion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, TowerMatchesFrame k K t P O → IsIntegralDifferentialAt k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ zeroLocusIntegralRing k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def TraceCriterionReduction : Prop := UniformizerExistence → UniformizerDifferentialGeneration → RegularDifferentialCriterion → UniformizerDerivativeBound →
  DifferentExponentLtRamification → LocalTraceDualCriterion → RegularDifferentialTraceCriterion

end ArithmeticCore.HankelDeterminantsAndCurves
