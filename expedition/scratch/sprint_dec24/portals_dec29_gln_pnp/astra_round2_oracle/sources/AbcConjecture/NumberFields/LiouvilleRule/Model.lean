import AbcConjecture.NumberFields.LiouvilleRule.Assembly
import AbcConjecture.NumberFields.LiouvilleRule.ExactSystems
import AbcConjecture.Foundations.DiagonalArgument
import AbcConjecture.Foundations.Tiling

namespace AbcNumberFields.G
open AbcFoundations

theorem modelExists : ModelExists :=
  let ⟨c⟩ := Diagonal.noRingIdentity.liouvilleClass
  Tiling.model c

theorem machine_of_parts_model (hD : LengthDimensionComparison WittJets.ExactX) (hW : TowerLimitOfExactSystems WittJets.ExactX)
    (hA : LengthsOfLengthDimensionComparison WittJets.ExactX) (hR : LiouvilleRule WittJets.ExactX) (hB : HoldsAlongSequencesOf WittJets.ExactX) : Machine :=
  machine_of_parts_setups (fun R _ => exists_plus modelExists R) hD hW hA hR hB

end AbcNumberFields.G
