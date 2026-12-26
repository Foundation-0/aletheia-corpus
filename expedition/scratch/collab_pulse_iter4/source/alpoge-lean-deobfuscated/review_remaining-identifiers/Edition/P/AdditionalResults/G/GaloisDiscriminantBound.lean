/- Reading edition
Bounds the absolute discriminant of a Galois extension in terms of the base discriminant,
extension degrees and an integer controlling ramification.
-/

import P.Varieties.F.FinitenessReductionRoadmap
import P.Varieties.U.UnramifiedDiscriminantEstimate

theorem ProjectiveVarieties2.L.galois_discriminant_bound : ProjectiveVarieties2.C.CoreFoundations → ProjectiveVarieties2.L.unramifiedDiscriminantBound := fun _ _ _ _ _ _ _ _ _ _ M0 h => ProjectiveVarieties2.L.UnramifiedIntegrality.discr_bound_of_unramified M0 h
