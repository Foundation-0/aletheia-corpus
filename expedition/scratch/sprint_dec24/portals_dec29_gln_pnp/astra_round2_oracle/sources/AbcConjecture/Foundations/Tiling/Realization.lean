module

public import AbcConjecture.Foundations.Tiling.TwoSidedRank
import AbcConjecture.Foundations.Tiling.RankRealization.Finite
import AbcConjecture.Foundations.Tiling.RankRealization.Ultraproduct

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

theorem TwoSided.exists_windowRealization {C R : Type} [Preorder C] [Preorder R] (r : TwoSided C R) : Nonempty (LengthRealization r) :=
  RankRealization.windowRealization_of_finite r fun _ _ => RankRealization.exists_windowRealization_finite _

end AbcFoundations.Tiling
