/- Reading edition
Imports number field height results for curves, including discriminant bounds from
generators of bounded height and invariance under field embeddings.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions
public import P.Arithmetic.U.UniformNumberFieldHeightFacts

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

theorem number_field_height_facts : NumberFieldHeightFacts :=
  ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels.number_field_height_facts

end ArithmeticResults.Curves2
