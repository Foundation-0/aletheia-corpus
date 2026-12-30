module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericPoint
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.RelationFromVanishing
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelAtGenericPoint
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelSpecialisation

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Fibre

theorem modelAtPoint_of : AbcNumberFields.V.Four.ModelAtPointOf :=
  AbcNumberFields.V.Four.modelAtPointOf genericPointOver relationOfVanishing genericModelOf

end AbcNumberFields.Extra.Towers.Fibre
