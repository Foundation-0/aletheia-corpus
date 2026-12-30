module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Fibre
open AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four

def QuotientHeights : Prop := Leaf QuotHeight

def RootHeights : Prop := Leaf Lang.RootHeight

def KernelMinors : Prop := Leaf KernelMinor

def InversesInRoot : Prop := Leaf InverseInRoot

end AbcNumberFields.Extra.Towers.Fibre
