module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Normal.Systems

theorem systemsOf_of (laws : CutOutLaws) (remainder : RootRemainder) (roots : RootCutOutOf) (encoding : EqnEncoding)
    (spanning : SpanningCutOut) (tangential : TangentialNumerator) (integral : IntegralNumerator)
    (clause : ClauseCutOutOf) (witness : WitnessSystemOf) (validNumerator : ValidNumerator) (valid : ValidSystemOf) :
    AbcNumberFields.V.Four.SystemsOf := fun a G G' h =>
  ⟨witness laws encoding spanning (clause laws (roots remainder) tangential integral) a G G' h,
    valid (roots remainder) validNumerator a G G' h⟩

end AbcNumberFields.Extra.Towers.Normal.Systems
