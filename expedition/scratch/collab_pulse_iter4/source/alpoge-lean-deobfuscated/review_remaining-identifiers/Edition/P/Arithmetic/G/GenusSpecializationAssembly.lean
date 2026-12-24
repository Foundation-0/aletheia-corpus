/- Reading edition
Combines two auxiliary results with a general reduction to establish the stated genus
specialization implication for curves.
-/

module
public import P.Arithmetic.B.BasisCoordinatesUnderSpecialization
public import P.Arithmetic.S.SpecializationUnderFieldExtension
public import P.Arithmetic.S.SmoothBasisGenusReduction

@[expose] public section

namespace ArithmeticCore.HankelDeterminantsAndCurves

theorem genus_specialization_reduction : ArithmeticResults.Curves2.GenusSpecializationReduction := genus_reduction_of_basis_inputs establish_basis_specialization derive_curve_specialization

end ArithmeticCore.HankelDeterminantsAndCurves
