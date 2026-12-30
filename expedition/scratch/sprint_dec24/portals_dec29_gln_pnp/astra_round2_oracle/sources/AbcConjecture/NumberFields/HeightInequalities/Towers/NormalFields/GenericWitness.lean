module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.WitnessOfDirections
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.DerivationSlope
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.RootsSpecialise
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SpanningDirections
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.TangentialDirections
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDirections

@[expose] public section

namespace AbcNumberFields.V.Four

theorem genericWitnessOf : GenericWitnessOf :=
  AbcNumberFields.Extra.Towers.Normal.genericWitnessOf_of AbcNumberFields.Extra.Towers.Normal.derivationSlope
    AbcNumberFields.Extra.Towers.Normal.rootsSpecialise AbcNumberFields.Extra.Towers.Normal.spanningDirectionsOf
    AbcNumberFields.Extra.Towers.Normal.tangentialDirectionsOf AbcNumberFields.Extra.Towers.Normal.integralDirectionsOf

end AbcNumberFields.V.Four
