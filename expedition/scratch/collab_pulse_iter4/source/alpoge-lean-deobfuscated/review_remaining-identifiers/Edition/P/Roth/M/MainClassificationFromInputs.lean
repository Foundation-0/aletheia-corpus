/- Reading edition
Derives the full positivity classification from four effective inputs covering sign
thresholds, stable thresholds, oscillating windows and critical negative searches.
-/

import P.Roth.P.PositivityClassificationAssembly
import P.Roth.D.DecisionFromClassDichotomy
import P.Roth.E.ExponentialSumCoefficientUniqueness
import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.R.RealDominantRootViaCesaro
import P.Roth.C.ComplexDominantRootExistence
import P.Roth.D.DominantCountParity

namespace ArithmeticCore.Roth2.Positivity2

theorem classification_of_effective_inputs (hSignThreshold : ComputableSignAgreementThreshold) (hThreshold4 : StableThresholdEffective)
    (hOscillating : OscillatingWindowEffective) (hCriticalNeg : CriticalNegativeEffective) :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧ PositivityStableOrOscillating2 ∧
      DominantDegreeZeroDecisions ∧ PositivityTame2 ∧ NonnegativityUpToOrderFive :=
  main_classification_assembly exp_poly_coefficients_unique class_form_decomposition_exists transfer_class_form_bounds
    real_dominant_root_exists_holds (complex_dominant_root_exists_holds (transfer_class_form_bounds exp_poly_coefficients_unique
      class_form_decomposition_exists)) critical_count_from_canonical hSignThreshold hThreshold4 hOscillating hCriticalNeg tame_dichotomy_assembly_holds
    dichotomy_implies_decision_holds list_recurrence_and_height_bounds

end ArithmeticCore.Roth2.Positivity2
