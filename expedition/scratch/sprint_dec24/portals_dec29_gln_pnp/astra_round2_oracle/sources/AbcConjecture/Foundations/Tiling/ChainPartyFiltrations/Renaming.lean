module

public import AbcConjecture.Foundations.Tiling.ChainPartyFiltrations.Operations
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
import AbcConjecture.Foundations.Tiling.PureLayers.ColumnSums

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.ChainParties
open PP.Sub

def tagHom {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_steps_move {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : Level0 r) (ρ : LengthRealization r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → LeveledPartitionParty Bit} (hx : ∀ i, (x i).Chain) (b : ι → ℝ)
    {g : Equiv.Perm (Omega Bit)} (hg : IsRenaming g) :
    ρ.M.rel ((cols v fun i => partitionStep ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩))
        (pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩)) =
      ρ.M.rel ((cols v fun i => partitionStep ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩))
        (pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩)) := by
  let val : Tag {y : LeveledPartitionParty Bit // y.Chain} →o Tag (LeveledPartitionParty Bit) := tagHom Subtype.val
  let moved : Tag {y : LeveledPartitionParty Bit // y.Chain} →o Tag (LeveledPartitionParty Bit) := tagHom fun y => y.1.move g
  let k₀ : Tag {y : LeveledPartitionParty Bit // y.Chain} := ⟨⟨LeveledPartitionParty.zero, (chainPartyOn_zero ∅).1⟩, 0⟩
  have steps := PureLayers.lengthRealization_corr_cols_sup_pow v fun i => (ρ.pull val val).realizationWordCorrespondence_cut (ρ.pull moved moved) k₀
    (fun y => ⟨partitionRay (x i) y, chain_pray_of_chain (hx i) y⟩) 0 (b i)
  have same := LengthRealization.RealizationWordCorrespondence.rel_eq (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (PureLayers.lengthRealization_corr_pow k₀)
  rw [ENNReal.coe_one, one_mul] at same
  refine Eq.trans ?_ same
  change _ = ρ.M.rel ((cols v fun i => ρ.cut ⟨LeveledPartitionParty.zero.move g, 0⟩ (fun y => (partitionRay (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨LeveledPartitionParty.zero.move g, 0⟩)) (pow σ (ρ.K ⟨LeveledPartitionParty.zero.move g, 0⟩))
  simp only [move_zero, ← pray_move_comm]

end AbcFoundations.Tiling.ChainParties
