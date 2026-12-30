import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Assembly
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.SaturationMeet
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.IndexSummable
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.WeightedIndexBound
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LocalUpperBound
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.SumSubadditivity
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.MeetSubadditivity
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LocalLowerBound
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.LogNormSum
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.GlobalBound
import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.GlobalIndex

namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcNumberFields.DegreeFree.Laws

theorem lengthBound : LengthBound :=
  lengthBound_of boundFromParts lenModLe logNormSum

theorem lengthIndex : LengthIndex :=
  lengthIndex_of indexFromParts barInf supDefSummable supDefSumLe lenModSup lenModInf lenModLower logNormSum

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
