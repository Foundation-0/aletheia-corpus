import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Assembly
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.FrameRows
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.WordLeftLimit
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.WordsUnderLatticeMaps
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.FrameToUniform
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.UniformIndependence

namespace AbcNumberFields.DegreeFree.Words

theorem frameLengths : FrameLengths :=
  frameLengths_of (frameToUniform frameRows (wordNearEq wordLeftLimit)) (uniformFree frameRows)

end AbcNumberFields.DegreeFree.Words
