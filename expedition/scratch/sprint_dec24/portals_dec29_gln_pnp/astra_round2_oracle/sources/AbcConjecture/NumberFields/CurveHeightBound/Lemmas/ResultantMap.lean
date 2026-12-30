import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NormMap

namespace AbcNumberFields.D
open Polynomial

theorem resultant_map_of_monic : ResMap := by
  intro R S _ _ φ G H hG
  exact norm_mk_map (MvPolynomial.map φ) hG H

end AbcNumberFields.D
