module

public import AbcConjecture.Foundations.Tiling.PureLayers.Purity

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.PureLayers
open PP PP.Sub

variable {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} {I : Finset Bit} {A : SymFactor r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def tagHom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_steps_eq (ρ : LengthRealization r) (ρ' : LengthRealization A.r) (v : Matrix σ ι ℚ) {x : ι → LeveledPartitionParty Bit} (hx : ∀ i, ChainPartitionOn I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((cols v fun i => step1 ρ' (x i) 0 (b i)) ⊔ pow σ (K0 ρ')) (pow σ (K0 ρ')) =
      ρ.M.rel ((cols v fun i => partitionStep ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩))
        (pow σ (ρ.K ⟨LeveledPartitionParty.zero, 0⟩)) := by
  let val : Tag {y // ChainPartitionOn I y} →o Tag (LeveledPartitionParty Bit) := tagHom Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tagHom fun y : {y // ChainPartitionOn I y} => A.pc y) (tagHom fun y : {y // ChainPartitionOn I y} => A.pr y)
  let k₀ : Tag {y // ChainPartitionOn I y} := ⟨⟨LeveledPartitionParty.zero, chainPartyOn_zero_partition I⟩, 0⟩
  have steps := lengthRealization_corr_cols_sup_pow v fun i => ρ₀.realizationWordCorrespondence_cut ρ₁ k₀ (fun y => ⟨partitionRay (x i) y, (hx i).chainPartyOn_partitionRay y⟩) 0 (b i)
  have := LengthRealization.RealizationWordCorrespondence.rel_eq (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (lengthRealization_corr_pow k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem length_colSpan_eq_layerLen {ρ : LengthRealization r} (m : Model0 ρ) (ρ' : LengthRealization A.r) (v : Matrix σ ι ℤ) {x : ι → LeveledPartitionParty Bit}
    (hx : ∀ i, ChainPartitionOn I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FiniteLengthSystem.lg (colSpan v fun i => (m.F (x i)).step (β - β₀ i)) = layerLen ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, partitionStep ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨LeveledPartitionParty.zero, 0⟩ ⊔ ρ.K ⟨LeveledPartitionParty.zero, 0⟩ := fun i => by
    simpa only [partitionRay_at_zero] using cut_le_zero ρ ⟨LeveledPartitionParty.zero, 0⟩ (partitionRay (x i)) 0 (β - β₀ i)
  rw [layerLen, layer, rel_steps_eq ρ ρ' _ hx, ← length_colSpan_read_eq_rel m.W le_sup_right v (fun i => le_cut ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end AbcFoundations.Tiling.PureLayers
