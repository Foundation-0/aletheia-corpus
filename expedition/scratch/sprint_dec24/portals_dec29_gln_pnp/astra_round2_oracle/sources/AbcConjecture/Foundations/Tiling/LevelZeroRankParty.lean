module

public import AbcConjecture.Foundations.Tiling.Hull
public import AbcConjecture.Foundations.Tiling.Cuts
public import AbcConjecture.Foundations.Tiling.EvenCover
public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
import AbcConjecture.Foundations.Tiling.TileCover.IndexIndependence

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {I I' : Finset Bit} {x : LeveledPartitionParty Bit} {j : ℕ}

theorem breaksIn_breakPoints (hx : x.Plus) : BreaksIn x (breakPoints x) := TileCover.breaksIn_breakPoints_of_plus hx
theorem breakPoints_subset {E : Finset ℝ} (h : BreaksIn x E) : breakPoints x ⊆ E := TileCover.breakPoints_subset_of_breaksIn h
theorem partyEnd_zero : (partyEnd I j LeveledPartitionParty.zero).Plain := TileCover.partyEnd_zero
theorem partyEnd_pray (hx : x.Plus) {y : ℝ} (hy : 0 ≤ y) : (partyEnd I j (partitionRay x y)).Eqv ((partyEnd I j x).scale y) :=
  TileCover.partyEnd_pray hx hy
theorem partyEnd_flip : (partyEnd I j x).flip.Eqv (partyEnd I j x) := TileCover.partyEnd_flip
theorem tendsto_rad_partyEnd (I : Finset Bit) (x : LeveledPartitionParty Bit) : Tendsto (fun j => (partyEnd I j x).rad) atTop (𝓝 0) :=
  TileCover.tendsto_rad_partyEnd I x
theorem pair_partyEnd_bdd (F : Flat) {x y : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (hy : ChainPartitionOn I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (pair s (partyEnd I j y) (partyEnd I j x)).ex F s ≤ B := TileCover.pair_partyEnd_bdd F hx hy hs

theorem pencil_cover (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, ChainPartitionOn I (b k).c.1 ∧ ChainPartitionOn I' (b k).c.2) (ha : ∀ i, ChainPartitionOn I (a i).c.1 ∧ ChainPartitionOn I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (pencil 1 (fun k => (partyEnd (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (partyEnd (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (pencil 1 (fun k => ((partyEnd I j (b k).c.1).mul (partyEnd I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((partyEnd I j (a i).c.1).mul (partyEnd I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := TileCover.pencil_cover F hd b a m hb ha hη

theorem exists_partyRank (F : Flat) : ∃ r, IsPartyRankLimit F r ∧ r.Shifts := TileCover.exists_partyRank F

theorem IsPartyRankLimit.flip {F F' : Flat} (hm : IsMirror F F') {r} (h : IsPartyRankLimit F r) : IsPartyRankLimit F' r.flip :=
  TileCover.partyRank_flip hm h

end AbcFoundations.Tiling
