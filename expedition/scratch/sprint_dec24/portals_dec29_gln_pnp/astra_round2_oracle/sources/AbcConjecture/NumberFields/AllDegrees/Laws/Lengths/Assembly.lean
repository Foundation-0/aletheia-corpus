import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcNumberFields.DegreeFree.Laws

theorem lengthBound_of (assemble : BoundFromParts) (le : LenModLe) (valuations : LogNormSum) : LengthBound :=
  assemble le valuations

theorem lengthIndex_of (assemble : IndexFromParts) (barInf : BarInf) (summable : SupDefSummable)
    (sumLe : SupDefSummable → SupDefSumLe) (sup : SupDefSummable → LenModSup)
    (inf : BarInf → SupDefSummable → LenModInf) (lower : SupDefSummable → LenModLower) (valuations : LogNormSum) :
    LengthIndex :=
  assemble (sup summable) (inf barInf summable) (lower summable) valuations (sumLe summable)

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
