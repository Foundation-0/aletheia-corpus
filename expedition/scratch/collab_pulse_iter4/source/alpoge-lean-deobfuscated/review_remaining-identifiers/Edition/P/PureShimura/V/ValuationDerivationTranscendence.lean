/- Reading edition
Defines valuation rings compatible with algebraically independent parameters, bounded
logarithmic derivatives over subfields, and statements on nonvanishing for most good
primes and stability of derivation bounds under finite extensions.
-/

import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open MvPolynomial
open W hiding isGaussValued logDerivIntegral logDerivIntegralityExtends boundedIntegralFromGaloisBound
open Siegel2.F (AlgNumbers)

section
variable {e : ℕ} (t : Fin e → ℂ)
def isGaussValued (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgNumbers) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def logDerivIntegral (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, isGaussValued t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def boundedIntegralFromGaloisBound : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgNumbers k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, isGaussValued t O → a ∈ O) →
  IsMaximalFiber t 2 (Real.exp B) a → IntegralBoundedRelation (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def logDerivIntegralityExtends : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → logDerivIntegral t δ 1 (codeBit_closed t) ∧ ∀ (E : IntermediateField (codeBit_closed t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (codeBit_closed t) E → FiniteDimensional E E' → logDerivIntegral t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → logDerivIntegral t δ (ν * μ) E'.toSubfield

end PureShimura2.SubdataAndModularForms
