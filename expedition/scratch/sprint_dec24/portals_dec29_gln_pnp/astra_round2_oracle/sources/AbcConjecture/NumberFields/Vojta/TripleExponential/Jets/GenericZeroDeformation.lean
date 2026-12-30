module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.LevelComponentDerivative
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GenericDescent
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GenericZeroTangentColumns

@[expose] public section

namespace AbcNumberFields.V.Four

theorem genericSlidesOf_holds : GenericSlidesOf :=
  genericSlidesOfParts_holds levelComponentDerivative_holds genericDescent_holds

end AbcNumberFields.V.Four
