/- Reading edition
Defines propositions that L ⊗ K is a domain for curves, that its fraction field is again a
curve over L, and that derivations extend from both factors to this fraction field.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open ArithmeticResults.Curves2 (IsCurveFunctionField)
open scoped TensorProduct

def TensorProductIsDomain : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → IsDomain (L ⊗[k] K)

def BaseChangePreservesCurve : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∀ [IsDomain (L ⊗[k] K)], IsCurveFunctionField L (FractionRing (L ⊗[k] K))

def TensorFractionDerivationExtension : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end ArithmeticCore.HankelDeterminantsAndCurves
