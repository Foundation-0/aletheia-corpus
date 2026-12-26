/- Reading edition
Combines basis data, injectivity of form evaluation and a hyperbolic conclusion to
establish the final arithmetic statement from its intermediate inputs.
-/

import P.Hyperbolicity.V.ValuativeFormsFromHyperbolicity
import P.Arithmetic.C.ComputableArithmeticHeightEstimates
import P.Arithmetic.U.UnconditionalClosureInstances
import P.Arithmetic.N.NormalizedHeightComparison
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms
import P.Vojta.P.PairLogFormCriterionByUnitShifts
import P.Vojta.V.ValuativePluriformsOnOneModel
import P.Vojta.T.TranscendenceDegreeOverRationals

namespace ArithmeticCore.SearchHeights2

open V.SchemeSetting2

theorem extract_specialized_input : PairHeightBound EffectiveHeights.weakAckermannJump := fun g P T m f a b c d e i j k l F _ _ y s =>
  (ComputableHeightEstimates.deriv_le_of_monomial_bound.2.2.2.1 g P T m f ⟨⟨a, b, c, d⟩, e, i⟩ ⟨j, k⟩ l F y s).imp_right fun h => by simpa using h

theorem basis_form_evaluation_consequence : EffectiveHeightSearch := height_bound_of_ackermann_pair_bound (extract_specialized_input.mono ComputableHeightEstimates.height_constant_le_ack_fifteen) pair_log_form_criterion
  rational_derivation_basis pluriform_evaluation_of_basis model_regular_forms

theorem general_case_transfer : GeneralCaseTransfer :=
  general_case_transfer_proof trdeg_over_rational rational_derivation_basis pluriform_evaluation_of_basis

theorem combine_hyperbolic_left_conclusion : HyperbolicGeneralCase := hyperbolic_general_case_proof Hyperbolic2.left_conclusion general_case_transfer

theorem importedHyperbolicAlgorithmTheorem : PartialHeightSearchUnderHyperbolicity :=
  chart_height_reduction_proof signed_polynomial_correctness rePred_closure diophantineRelationClosure_holds definableFunctionClosure_holds basis_form_evaluation_consequence general_case_transfer combine_hyperbolic_left_conclusion

end ArithmeticCore.SearchHeights2
