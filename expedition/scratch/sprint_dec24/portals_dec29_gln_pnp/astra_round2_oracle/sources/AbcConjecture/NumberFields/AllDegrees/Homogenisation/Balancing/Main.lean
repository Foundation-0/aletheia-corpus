import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Assembly
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedMultiple
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedElement
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.MultipleChoice
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Threshold
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceMap
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexCuts
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexEvaluation
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexBar
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexUniversalPoint
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.RelationCuts
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.PlaceCofactor
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Annihilation
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Sizes
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedRelations
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.StageInequalities
import AbcConjecture.NumberFields.AllDegrees.Lattice

namespace AbcNumberFields.DegreeFree.Homog.Balance

theorem calcOneOf (hE : BalancedElementHyp) (hT : ThresholdLaws) : CalcOneOf :=
  calcOneOf_of (balancedPick (balancedMultiple hE) balancedLaws) (thresholdNumbers hT) balanceSizes balanceSlow
    balanceStages (balanceKills nullMapOfCofactor renameCuts (relationCuts renameCuts mapOEv) placeCofactor mapOEv
      mapOBar relPointRename)

theorem calcOneOf_of_balancedElement (hE : BalancedElement) (hT : ThresholdLaws) : CalcOneOf :=
  calcOneOf hE hT

end AbcNumberFields.DegreeFree.Homog.Balance
