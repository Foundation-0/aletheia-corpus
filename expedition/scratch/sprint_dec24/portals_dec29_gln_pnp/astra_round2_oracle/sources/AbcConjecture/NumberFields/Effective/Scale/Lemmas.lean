import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main
import AbcConjecture.NumberFields.Effective.ScaleStructure.Main
import AbcConjecture.NumberFields.Effective.Representatives.Main
import AbcConjecture.NumberFields.Effective.Fiber.Main
import AbcConjecture.NumberFields.Effective.FiltrationSteps.Laws
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Main
import AbcConjecture.NumberFields.Effective.Exact.ScaleFreeLaws
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Main

namespace AbcNumberFields.E.Scale

theorem scalePrerequisites_holds : ScalePrerequisites where
  var := varTop
  world := setupLemmas_holds
  rep := Rep.representativeLaws_holds
  repNum := Rep.repNum
  fib := Fiber.fiberLemmas
  fibNum := Fiber.fibNum
  steps :=
    let ⟨e1, e2, i1, w1, mk, mkf, m2, r1, r2, _, rest⟩ := Steps.oneIndexStepLaws_holds
    ⟨e1, e2, i1, w1, mk, mkf, m2, r1, r2, rest⟩
  spread := Spread.spreadLaws_of_setup_representativeLaws varTop setupLemmas_holds Rep.representativeLaws_holds
  exact := Exact.laws
  words := MachineQ.RulesAtPrimeProofs.wordsAdmissibleReduction_holds MachineQ.wszUp MachineQ.smallWordsAdmissible_holds MachineQ.movingWordsAdmissible_holds MachineQ.ruleSize MachineQ.RulesAtPrimeProofs.rule_word_bounds

end AbcNumberFields.E.Scale
