/- Reading edition
Shows that polynomial relations among generators spread to specializations, by directly
applying the projective image bounds result.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SpreadingOutProjectiveRelations

namespace ProjectiveVarieties2.B

theorem relation_spreads_of_image_bounds : ImportedFoundations → RelationSpreadsToSpecialization :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom h ht hχ => AffineChartSpecialization.exists_model_of_bounded_representation hom h ht hχ

end ProjectiveVarieties2.B
