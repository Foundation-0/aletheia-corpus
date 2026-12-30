module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.EliminationStep
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionOfElimination
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.RootOfValuesHeight
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionNumberField

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Normal.Chevalley

theorem smallSolutionOf_rankConditions : AbcNumberFields.Chevalley.SmallSolutionOf :=
  fun hR => smallOfCore (smallCoreOfStep (eliminationStepOf hR)) rootOfValuesHeight

end AbcNumberFields.Extra.Towers.Normal.Chevalley
