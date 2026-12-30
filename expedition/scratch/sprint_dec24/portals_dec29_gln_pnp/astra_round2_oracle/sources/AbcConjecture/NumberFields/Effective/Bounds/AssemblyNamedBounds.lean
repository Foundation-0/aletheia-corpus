import AbcConjecture.NumberFields.Effective.Bounds.StatementNamedBounds
import AbcConjecture.NumberFields.Effective.Bounds.StatementRational
import AbcConjecture.NumberFields.Effective.Bounds.ComputableCalculus
import AbcConjecture.NumberFields.Effective.Bounds.ComputableBounds

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.E AbcNumberFields.UniformInequality

theorem natOf (hH : HtRat) (hV : ValRat) (hI : NormInjRat) (hN : RationalRadicalBoundOf) (hQ : NatAtOfAt) : NatOf :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem targets_of (hD : DicAt EffectiveCorrespondence.dictionaryUniformBound) (hP : PreQ preF) (h₁ : MachineQOf) (h₂ : CalcQOf) (h₃ : Homog)
    (hO : CalcOOf integralCoordDegreeBound) (hF : FieldStage F.fieldStageConst) (hA : AlgStage) (hc : PlanDef1Certificate)
    (xD : ComputableDictionaryBound) (xC : CompCalc) (cm : Computable Cert.mOf) (ck : Computable Cert.kapOf)
    (hH : HtRat) (hV : ValRat) (hI : NormInjRat) (hN : RationalRadicalBoundOf) (hQ : NatAtOfAt) :
    AbcVojtaHyperbolicity.UniformEff ∧ AbcVojtaHyperbolicity.AbcQEff ∧ AbcVojtaHyperbolicity.UniformOne :=
  have h := plan_lemma1 hD hP h₁ h₂ h₃ hO hF hA hc xD xC (compSzO compPow compClosure)
    (computableFieldConstant_holds compPow compClosure) cm ck (natOf hH hV hI hN hQ)
  ⟨h.1, h.2, uniformOne_of h.1⟩

end AbcNumberFields.E.Bounds
