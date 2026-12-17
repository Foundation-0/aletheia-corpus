/- Reading edition
Applies a curve specialization result for derivations to an auxiliary hypothesis to
establish the forward step for curves.
-/

module
public import P.Arithmetic.P.PlaneModelSpecialization
public import P.Arithmetic.C.CurveSpecializationDerivationDefect

@[expose] public section

namespace ArithmeticCore.HankelDeterminantsAndCurves

theorem forward_step : ArithmeticResults.Curves2.ForwardStep := curve_specialization_derivation_spec model_specialization_exists

end ArithmeticCore.HankelDeterminantsAndCurves
