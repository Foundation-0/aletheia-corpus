module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Main
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.CutOutProperties
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Remainder
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.RootEquations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Encoding
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.SpanningEquations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Tangency
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.IntegralEquations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.ClauseEquations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.WitnessEquations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.ValidNumerators
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.ValidEquations

@[expose] public section

namespace AbcNumberFields.V.Four

theorem systemsOf : SystemsOf :=
  AbcNumberFields.Extra.Towers.Normal.Systems.systemsOf_of AbcNumberFields.Extra.Towers.Normal.Systems.cutOutLaws
    AbcNumberFields.Extra.Towers.Normal.Systems.rootRemainder AbcNumberFields.Extra.Towers.Normal.Systems.rootCutOutOf
    AbcNumberFields.Extra.Towers.Normal.Systems.eqnEncoding AbcNumberFields.Extra.Towers.Normal.Systems.spanningCutOut
    AbcNumberFields.Extra.Towers.Normal.Systems.tangentialNumerator AbcNumberFields.Extra.Towers.Normal.Systems.integralNumerator
    AbcNumberFields.Extra.Towers.Normal.Systems.clauseCutOutOf AbcNumberFields.Extra.Towers.Normal.Systems.witnessSystemOf
    AbcNumberFields.Extra.Towers.Normal.Systems.validNumerator AbcNumberFields.Extra.Towers.Normal.Systems.validSystemOf

end AbcNumberFields.V.Four
