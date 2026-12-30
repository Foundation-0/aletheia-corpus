import AbcConjecture.NumberFields.CurveHeightBound.Statement

namespace AbcNumberFields.D
open Polynomial

noncomputable def sexticCurve : (BinaryFormRing ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def DataInhabited : Prop := Data 3 2 sexticCurve 1 0 0

end AbcNumberFields.D
