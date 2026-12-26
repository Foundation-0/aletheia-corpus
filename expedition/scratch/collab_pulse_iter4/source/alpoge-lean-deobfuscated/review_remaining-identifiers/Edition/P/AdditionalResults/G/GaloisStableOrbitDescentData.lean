/- Reading edition
Defines descent data for backward orbits, including coefficient sets, ideal division
conditions, Galois-stable subfields, fixed fields of orbit-preserving automorphisms, and
sets of points sharing a defect ideal.
-/

import P.AdditionalResults.G.GenericPointsAndValuationCenters
import P.AdditionalResults.Q.QuotientSystemsOrbitDescent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def HasCoeffsIn {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def coefficientSet2 (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def GeneratesOverCoefficientSubrings (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, coefficientSet2 G ⊆ A →
  ∀ P ∈ J, HasCoeffsIn P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, HasCoeffsIn (a g) A) ∧ P = ∑ g ∈ G, a g * g
def IsStableUnder (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def ImportedBelow (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (hFlatRep k x) a → V.valuation a < 1 → O.valuation a < 1
def HasResiduallyIndependentLift (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, ResiduallyIndependent V E fun a => aeval x (w a)
def LocalRealization (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, HasResiduallyIndependentLift E O V x m ∧ V.valuation (aeval x h) = 1
def IsPurelyInseparableOver (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def relativeAlgebraicClosure (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem mem_relative_algebraic_closure_iff3 {E : IntermediateField k Ω} {a : Ω} : a ∈ relativeAlgebraicClosure E ↔ IsAlgebraic E a := by
  unfold relativeAlgebraicClosure; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure PrimeIdealDynamics (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  locallyConstantOnPrimes : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  dimComap : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  dim_lt_of_lt2 : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace PolarizedDynamicalSystem
variable (S : PolarizedDynamicalSystem k)
def IsAlgebraicallyClosedUnderAction (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.GeneralPosition2 x → Algebra.IsAlgebraic (S.kerFixedField x) Ω
def minLocalExponent (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def branchDivisors : Set (Ideal S.R) := S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}
def admissibleAutomorphismSubgroup (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.IsAdmissibleZeta y fun b => σ ∘ y b}
def associatedRealization (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.admissibleAutomorphismSubgroup y)
def automorphicFunctionSpace (y : ℤ → S.ι → Ω) : IntermediateField k Ω := relativeAlgebraicClosure (S.associatedRealization y)
structure IsDefiningPolynomialFamily (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : coefficientSet2 G ⊆ S.associatedRealization y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.admissibleAutomorphismSubgroup y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : GeneratesOverCoefficientSubrings G {P | HasCoeffsIn P (S.associatedRealization y) ∧ eval (y 0) P = 0}
def HasCenterContainingTheta (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, IsValuationCenter O (y 0) D ∧ ∀ a ∈ S.automorphicFunctionSpace y, a ∈ O
def sameIdealApproxPoints (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | defectIdeal E x' = defectIdeal E x ∧ ∃ l, x' ∈ S.localIterateFiber O l x}
end PolarizedDynamicalSystem

end
end BoundContext
