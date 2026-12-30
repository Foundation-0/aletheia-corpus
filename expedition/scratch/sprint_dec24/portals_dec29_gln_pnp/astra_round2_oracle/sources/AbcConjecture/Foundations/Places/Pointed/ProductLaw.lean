module

public import AbcConjecture.Foundations.Places.Pointed.Limit
import AbcConjecture.Foundations.Places.PointedProduct.Main

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace ModelOn
variable {m : ModelOn Name} {J : SysFun Name} {Δ : ℕ → SysFun Name} (hJ : m.IsPointed J) (h : IsModel LeveledPartitionParty.Plus J Δ)
  {M : FiniteLengthSystem.{0} ℚ} {F : LeveledPartitionParty Name → M.F} (r : Rep LeveledPartitionParty.Plus J M F)
include hJ h r
theorem IsPointed.prod : ProductLaw LeveledPartitionParty.Plus F := hJ.productLaw h r
end ModelOn

end AbcFoundations
