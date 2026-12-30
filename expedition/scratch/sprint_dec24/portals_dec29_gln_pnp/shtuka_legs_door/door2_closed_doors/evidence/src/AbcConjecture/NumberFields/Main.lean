import AbcConjecture.NumberFields.Foundations.UniformReduction
import AbcConjecture.NumberFields.LiouvilleRule.Main
import AbcConjecture.NumberFields.Calculus.Main
import AbcConjecture.NumberFields.IntegralCoordinates.Main
import AbcConjecture.NumberFields.FieldSide.Main
import AbcConjecture.NumberFields.UniformInequality.Assembly
import AbcConjecture.NumberFields.AlgebraAtPrime.Main

namespace AbcNumberFields

theorem uniform : AbcVojtaHyperbolicity.Uniform :=
  uniform_of machine BlockC.calcOf calcOOf_integralCoordDegreeBound F.fieldStage A.algStage UniformInequality.glue

end AbcNumberFields
