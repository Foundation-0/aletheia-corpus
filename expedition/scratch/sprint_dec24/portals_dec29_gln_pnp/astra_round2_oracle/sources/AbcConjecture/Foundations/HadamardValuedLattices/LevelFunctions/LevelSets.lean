module

public import AbcConjecture.Foundations.HadamardValuedLattices.Cells

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.LevelFunctions
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [RkLat L]

theorem memLp_of_cells (C : CellAlg Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : Fil L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.law = C.ν.map g := Fil.law_unique x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.val_cell _ (hg measurableSet_Ici)).symm
  exact (law ▸ Fil.memLp_law x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem exists_lev_of_cells (C : CellAlg Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : Fil L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.lev f = x ∧ C.lev (-f) = x' := by
  have mem := memLp_of_cells C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, Fil.ext (funext fun a => ?_), Fil.ext (funext fun a => ?_)⟩
  · exact (C.lev_step _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.lev_step _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end AbcFoundations.LevelFunctions
