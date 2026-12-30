import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.IntegralCoordinates.Defs
import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.Effective.Correspondence.Constants
import AbcConjecture.NumberFields.Effective.Certificate.Defs

namespace AbcNumberFields.E
open UniformInequality

def B0 : ℕ → ℕ := calcF EffectiveCorrespondence.dictionaryUniformBound preF
def A0 : ℕ → ℕ → ℕ := AOf B0 integralCoordDegreeBound F.fieldStageConst Cert.s0 Cert.mOf Cert.kapOf
def K0 : ℕ → ℕ := KOf A0

def PlanDef1Certificate : Prop := CertificateWith Cert.s0 Cert.mOf Cert.kapOf

section
variable (hD : DicAt EffectiveCorrespondence.dictionaryUniformBound) (hP : PreQ preF) (h₁ : MachineQOf) (h₂ : CalcQOf) (h₃ : Homog) (hO : CalcOOf integralCoordDegreeBound)
  (hF : FieldStage F.fieldStageConst) (hA : AlgStage) (hc : PlanDef1Certificate)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem nf_eff_of (d n : ℕ) : AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (n + 1)) (A0 d n) :=
  abc_inequality_at_explicit_constant (calcWith_calcF hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem abc_eff_of (hN : NatOf) (n : ℕ) : AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (K0 n) :=
  hN n _ (nf_eff_of hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem plan_lemma1 (cD : Computable EffectiveCorrespondence.dictionaryUniformBound) (cB : CompCalcF) (cO : Computable integralCoordDegreeBound) (cF : Computable₂ F.fieldStageConst)
    (cm : Computable Cert.mOf) (ck : Computable Cert.kapOf) (hN : NatOf) : AbcVojtaHyperbolicity.UniformEff ∧ AbcVojtaHyperbolicity.AbcQEff :=
  have cA : Computable₂ A0 := computable_AOf _ (cB.2 _ _ cD cB.1) cO cF cm ck
  ⟨⟨A0, cA, nf_eff_of hD hP h₁ h₂ h₃ hO hF hA hc⟩, K0, computable_KOf cA, abc_eff_of hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end AbcNumberFields.E
