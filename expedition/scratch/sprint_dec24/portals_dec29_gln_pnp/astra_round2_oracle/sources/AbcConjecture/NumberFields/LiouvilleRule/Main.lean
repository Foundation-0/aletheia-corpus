import AbcConjecture.NumberFields.LiouvilleRule.Model
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors
import AbcConjecture.NumberFields.LiouvilleRule.LengthDimensionComparison
import AbcConjecture.NumberFields.LiouvilleRule.LimitOfTowers
import AbcConjecture.NumberFields.LiouvilleRule.LengthApproximation
import AbcConjecture.NumberFields.LiouvilleRule.LimitRule
import AbcConjecture.NumberFields.LiouvilleRule.AlongSequences

namespace AbcNumberFields

theorem machine : Machine :=
  G.machine_of_parts_model (G.dictionary_holds_of_bridge G.bridgeG) (G.towerLimitOfExactSystems_holds _)
    (G.lengthsOfLengthDimensionComparison_holds _) (G.liouvilleRule_holds _) (B.holdsAlongSequencesOf_holds _)

end AbcNumberFields
