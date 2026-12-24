/- Reading edition
Proves that for a homogeneous ideal over an infinite field satisfying the stated algebraic
dependence hypothesis, r linear forms exist that do not all vanish at any nonzero point of
its zero locus.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.H.HomogeneousEvaluationAndNullstellensatz
set_option autoImplicit false

namespace ProjectiveVarieties2.E
theorem exists_linear_forms_avoiding_zeros : DirectionsIncluded → ArithmeticToolkit → LinearNormalizationExists := fun _ _ _ _ _ _ _ I a b => HomogeneousEvaluation.exists_linear_forms_avoiding_zeros2 I a b
end ProjectiveVarieties2.E
