import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafOffIndexStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafTori

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree

theorem leafOrders_of_off (rows : IntegerRowsAgree) (levels : StandardLevelsOffOf) (comm : LeafLevelsCommute)
    (keeps : LeafSumKeeps) (fine : LeafFine) (leaves : StandardLeavesOffOf) (standard : LeafOrdersOfStandardOff)
    (move : TorusLevelMove) (hypZeta : HypZeta) : LeafOrders :=
  fun lim => standard (leaves lim rows (levels move hypZeta) (leafTori_of comm keeps fine))

end AbcNumberFields.DegreeFree.Continued
