module
public import AbcConjecture.NumberFields.Vojta.Cover.TrivialCover
public import AbcConjecture.NumberFields.Vojta.Cover.ClearDenominator
public import AbcConjecture.NumberFields.Vojta.Cover.TaylorExpansion
public import AbcConjecture.NumberFields.Vojta.Cover.FormDescent
public import AbcConjecture.NumberFields.Vojta.Cover.GenericPoint
public import AbcConjecture.NumberFields.Vojta.Cover.LiftToCover
public import AbcConjecture.NumberFields.Vojta.Cover.PowerSums
public import AbcConjecture.NumberFields.Vojta.Cover.RootJets
public import AbcConjecture.NumberFields.Vojta.Cover.JetSpans
public import AbcConjecture.NumberFields.Vojta.Cover.TraceForm
public import AbcConjecture.NumberFields.Vojta.Cover.WeightSum
public import AbcConjecture.NumberFields.Vojta.Cover.WittRoots

@[expose] public section

namespace AbcNumberFields.V.Cover

theorem coverOf : CoverOf :=
  coverOf_of weightSum baseExists
    (formDescendsOf spanLaws (traceFormOf spanLaws rootJets clearInverse powerSums) expansion wittRoots genericPoint)
    conclusionLifts

end AbcNumberFields.V.Cover
