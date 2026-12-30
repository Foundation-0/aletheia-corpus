import AbcConjecture.NumberFields.Effective.Bounds.Assembly
import AbcConjecture.NumberFields.Effective.Bounds.AssemblyNamedBounds
import AbcConjecture.NumberFields.Effective.Bounds.ComputableNamedBounds
import AbcConjecture.NumberFields.Effective.Bounds.Monotonicity
import AbcConjecture.NumberFields.Effective.Bounds.RationalHeight
import AbcConjecture.NumberFields.Effective.Bounds.RationalValuation
import AbcConjecture.NumberFields.Effective.Bounds.RationalRadical
import AbcConjecture.NumberFields.Effective.Certificate.Computability

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.E AbcNumberFields.UniformInequality

theorem uniformEffOf_closed : UniformEffOf := uniformEffOf compPow compClosure computableCertificateBound_holds computableAbcBound_holds

theorem abcQEffOf_closed : AbcQEffOf := abcQEffOf compPow htRat valRat normInjRat nradRatOf natAtOfAt

theorem natOf_closed : NatOf := natOf htRat valRat normInjRat nradRatOf natAtOfAt

theorem compCalcF_closed : CompCalcF := compCalc

theorem targets_of_stages (hD : DicAt EffectiveCorrespondence.dictionaryUniformBound) (hP : PreQ preF) (h₁ : MachineQOf) (h₂ : CalcQOf) (h₃ : Homog)
    (hO : CalcOOf integralCoordDegreeBound) (hF : FieldStage F.fieldStageConst) (hA : AlgStage) (hc : PlanDef1Certificate) (xD : ComputableDictionaryBound) :
    AbcVojtaHyperbolicity.UniformEff ∧ AbcVojtaHyperbolicity.AbcQEff ∧ AbcVojtaHyperbolicity.UniformOne :=
  targets_of hD hP h₁ h₂ h₃ hO hF hA hc xD compCalc Cert.comp_mOf Cert.comp_kapOf
    htRat valRat normInjRat nradRatOf natAtOfAt

end AbcNumberFields.E.Bounds
