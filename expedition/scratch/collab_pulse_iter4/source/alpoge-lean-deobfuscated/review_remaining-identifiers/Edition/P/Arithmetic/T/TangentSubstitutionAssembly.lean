/- Reading edition
Combines filtered Witt translation, polynomial substitution and perturbed Witt jet
estimates to establish the tangent substitution result.
-/

import P.Arithmetic.J.JacobianVanishingReductionAssembly
import P.Arithmetic.F.FilteredPolynomialTranslationAndWittBounds
import P.Arithmetic.W.WittPolynomialSubstitutionBounds
import P.Arithmetic.P.PerturbedWittJetCoefficientReduction
import P.Arithmetic.P.PerturbedWittEquationCongruence
import P.Arithmetic.S.ShiftedWittCoefficientSpanBound
import P.Arithmetic.P.PerturbedWittEvaluationFiltration
import P.Arithmetic.J.JacobianInverseBoundReduction
import P.Arithmetic.W.WittReindexingAndSubstitutionBounds
import P.Arithmetic.W.WittSubstitutionCoefficientBounds
import P.Arithmetic.W.WittIndexFiltrationUnderSubstitution
import P.Arithmetic.W.WittSlotDegreeSubstitutionReduction
import P.Arithmetic.U.UnitJacobianThickeningVanishing

namespace ArithmeticCore.FixedDegree2

theorem tangent_substitution_assembly : TangentSubstitutionAssembly := fun span sub _ inverse =>
  tangent_substitution_filtration (filtered_witt_translation_reduction span inverse) (polynomial_substitution_bound span sub)
    (perturbed_witt_jet_reduction perturbed_equation_reduction shifted_coeff_filtered_span_bound perturbed_evaluation_reduction
      jacobian_inverse_bound_reduction span sub)
    (witt_substitution_bound_reduction span (substitution_coefficient_bound span sub) (linear_substitution_index_bound span sub)
      (specialization_bound_of_filtration span sub))
    eq_zero_of_lt_and_unit_jacobian

end ArithmeticCore.FixedDegree2
