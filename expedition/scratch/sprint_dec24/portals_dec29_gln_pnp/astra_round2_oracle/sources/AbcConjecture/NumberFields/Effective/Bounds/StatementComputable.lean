import AbcConjecture.NumberFields.Effective.Bounds.StatementCalculus
import AbcConjecture.NumberFields.Foundations.UniformReduction
import AbcConjecture.NumberFields.IntegralCoordinates.Defs
import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.NumberFields.FieldSide.Statements

namespace AbcNumberFields.E.Bounds
open AbcNumberFields.UniformInequality

def ComputableCertificateBound : Prop :=
  CompPow → CompClosure → ∀ (s : ℕ) (mf kf : ℕ → ℕ), Computable mf → Computable kf →
    Computable₂ fun d t => kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))

def ComputableAbcBound : Prop :=
  CompPow → CompClosure → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => aN cF d t (J d t) (Q d t)

def CompSzO : Prop := CompPow → CompClosure → Computable integralCoordDegreeBound

def CompSzC : Prop := CompPow → CompClosure → Computable BlockC.szC

def ComputableFieldConstant : Prop := CompPow → CompClosure → Computable₂ AbcNumberFields.F.fieldStageConst

end AbcNumberFields.E.Bounds
