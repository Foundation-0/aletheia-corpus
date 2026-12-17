/- Reading edition
Defines conditions for lifting specialized curve points and preserving regular
differential coefficients, then formulates their role in reducing genus specialization.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Module Polynomial IntermediateField ArithmeticCore.V StatementData ArithmeticResults.Curves2

def ModelSpecializationExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  importedIsModel G t y → ∀ (Γ : Finset K) (initialSet : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), initialSet ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : RationalPoint2 k F), HasFiniteFieldModel z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (specializePolynomial z₀ B).eval t' ≠ 0 → ∃ z : RationalPoint2 K F, HasFiniteFieldModel z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def CurveSpecializationDerivation : Prop := ModelSpecializationExistence → ForwardStep

def BasisSpecialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : IntegralBasisData k K), importedIsModel G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 k F), HasFiniteFieldModel z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), importedIsModel (spec z G) t' y' → ∀ w : RationalPoint2 K K', HasFiniteFieldModel w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (basis10 : IntegralBasisData F K') (e : 𝓑.Index2 ≃ basis10.Index2), basis10.t = t' ∧ ∀ a, w.val (𝓑.s a) = basis10.s (e a)

def RegularDifferentialLift : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : IntegralBasisData k K), IsCurveFunctionField k K → importedIsModel G t y → 𝓑.t = t → 𝓑.Smooth2 → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 k F), HasFiniteFieldModel z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), importedIsModel (spec z G) t' y' → ∃ w : RationalPoint2 K K', HasFiniteFieldModel w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, IsRegularDifferentialCoeff F t' (w.val (𝓑.s a))

def CurveSpecializationFromCover : Prop := PeriodRepresentation → ForwardStep → RegularDifferentialLift

def GenusReductionFromBasisInputs : Prop := BasisSpecialization → CurveSpecializationFromCover → GenusSpecializationReduction

end ArithmeticCore.HankelDeterminantsAndCurves
