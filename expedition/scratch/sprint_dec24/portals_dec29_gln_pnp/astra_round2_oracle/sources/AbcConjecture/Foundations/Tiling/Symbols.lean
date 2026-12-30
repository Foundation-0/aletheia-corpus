module

public import AbcConjecture.Foundations.Tiling.StepSymbol
public import AbcConjecture.Foundations.Tiling.Purity
import AbcConjecture.Foundations.Tiling.LevelOne.ProductOfFactors

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

theorem exists_symbolProductModel {F : Flat} (hF : F.Homog) {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : IsPartyRankLimit F r) (h0 : Level0 r)
    {I I' : Finset Bit} (hd : Disjoint I I') : Nonempty (SymbolProductModel r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_isMirror F hF
  exact LevelOne.Setup.exists_symbolProductModel ⟨hm, hF, hF', h, h0⟩ hd

end AbcFoundations.Tiling
