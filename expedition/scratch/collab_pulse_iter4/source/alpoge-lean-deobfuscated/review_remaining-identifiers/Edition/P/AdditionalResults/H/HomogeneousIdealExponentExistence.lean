/- Reading edition
Uses the field hypothesis to obtain an exponent satisfying the required condition for
every homogeneous polynomial ideal.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.H.HomogeneousRegularityIndexExists
set_option autoImplicit false

theorem ProjectiveVarieties2.F.exists_exponent_of_homogeneous_ideal : ProjectiveVarieties2.F.GoodReductionInputs → ProjectiveVarieties2.F.HomogeneousRegularityExists := fun o _ _ _ _ => ProjectiveVarieties2.F.HomogeneousRegularity.all o.field
