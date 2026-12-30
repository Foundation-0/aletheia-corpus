import AbcConjecture.NumberFields.Main
import AbcConjecture.NumberFields.Effective.Bounds.Main
import AbcConjecture.NumberFields.Effective.Correspondence.ExplicitBound
import AbcConjecture.NumberFields.Effective.Certificate.Main
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Main
import AbcConjecture.NumberFields.Effective.Homogenization.FractionCalculus
import AbcConjecture.NumberFields.Effective.Homogenization.TemplateWeights
import AbcConjecture.NumberFields.Effective.Homogenization.AdmissibleValues
import AbcConjecture.NumberFields.Effective.Homogenization.PrimePowerRepresentatives
import AbcConjecture.NumberFields.Effective.Homogenization.Main
import AbcConjecture.NumberFields.Effective.Scale.Main
import AbcConjecture.NumberFields.Effective.TowerBound

namespace AbcNumberFields
open E

open BlockC in
theorem E.calcQOf : CalcQOf :=
  Homog.calcQOf_of c1 c1e c1f c2 (templatesWellFormed_of_countExceedsError c11) c8f c8s (stageProductMemOfParts_holds c1f c11 c9c c9d c9y uniformizerPowMem_holds taylorExpansionAtCopy_holds) c10 lastStageVanishes_holds c11
    Homog.templateWeightLeOne_holds Homog.fractionValuesAdmissibleOfFit_holds Homog.reps_of_congr

theorem calcWith_B0 : CalcWith B0 :=
  calcWith_calcF EffectiveCorrespondence.dictionary_at_dictionaryUniformBound Scale.length_rule_mod_prime_preF MachineQ.rules_of_dictionary_of_length_rule E.calcQOf Homog.homog

theorem at_A0 (d n : ℕ) : AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (n + 1)) (A0 d n) :=
  abc_inequality_at_explicit_constant calcWith_B0 calcOOf_integralCoordDegreeBound F.fieldStage A.algStage Cert.named_certificate_holds d n

theorem natAt_K0 (n : ℕ) : AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (K0 n) := Bounds.natOf_closed n _ (at_A0 1 n)

theorem uniformTower : AbcVojtaHyperbolicity.UniformTower := uniformTower_of at_A0
theorem abcQTower : AbcVojtaHyperbolicity.AbcQTower := abcQTower_of natAt_K0

theorem E.targets : AbcVojtaHyperbolicity.UniformEff ∧ AbcVojtaHyperbolicity.AbcQEff ∧ AbcVojtaHyperbolicity.UniformOne :=
  Bounds.targets_of_stages EffectiveCorrespondence.dictionary_at_dictionaryUniformBound Scale.length_rule_mod_prime_preF MachineQ.rules_of_dictionary_of_length_rule E.calcQOf Homog.homog
    calcOOf_integralCoordDegreeBound F.fieldStage A.algStage Cert.named_certificate_holds EffectiveCorrespondence.compF

theorem uniformEff : AbcVojtaHyperbolicity.UniformEff := E.targets.1
theorem abcQEff : AbcVojtaHyperbolicity.AbcQEff := E.targets.2.1
theorem uniformOne : AbcVojtaHyperbolicity.UniformOne := E.targets.2.2

end AbcNumberFields
