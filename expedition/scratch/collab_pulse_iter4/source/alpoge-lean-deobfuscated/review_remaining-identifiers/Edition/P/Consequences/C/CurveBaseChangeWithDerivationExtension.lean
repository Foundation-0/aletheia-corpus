/- Reading edition
Combines existing arithmetic results to obtain curve base change with a common extension
of derivations on the new base field and original function field.
-/

module
public import P.Arithmetic.T.TensorFractionBaseChangeAssembly
public import P.Arithmetic.T.TensorProductIsDomainForCurves
public import P.Arithmetic.B.BaseChangePreservesCurveModel
public import P.Arithmetic.T.TensorProductDerivationExtension

@[expose] public section

namespace ArithmeticResults.Curves2

theorem curve_base_change_with_derivations : ArithmeticResults.Curves2.CurveBaseChangeWithDerivations :=
  ArithmeticCore.HankelDeterminantsAndCurves.base_change_assembly ArithmeticCore.HankelDeterminantsAndCurves.tensor_isDomain_of_curve ArithmeticCore.HankelDeterminantsAndCurves.base_change_is_curve
    ArithmeticCore.HankelDeterminantsAndCurves.exists_tensor_fraction_derivation

end ArithmeticResults.Curves2
