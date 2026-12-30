module

public import AbcConjecture.Foundations.HadamardValuedLattices.Cells
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.LevelSets
import AbcConjecture.Foundations.HadamardValuedLattices.StoneCells.MeasurableLevel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
open HCone
theorem Comm.exists_cells {J : Type} [Countable J] {x x' : J → Fil L} (h : Comm x x') :
    ∃ C : CellAlg (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, KeepsSub (x j) (x' j) S) → C.KeepsSub S := StoneCells.exists_cells h
theorem Comm.exists_levels {J : Type} [Fintype J] {x x' : J → Fil L} (h : Comm x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (lev : Lp ℝ 2 ν → Fil L), Isometry lev ∧
      (∀ f g, lev (f + g) = lev f ⊞₂ lev g) ∧ (∀ (c : ℝ≥0) f, lev ((c : ℝ) • f) = c • lev f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ lev f = x j ∧ lev (-f) = x' j) ∧
      (∀ f, (lev f).law = ν.map f) ∧
      ∀ S, (∀ j, KeepsSub (x j) (x' j) S) → ∀ f, KeepsSub (lev f) (lev (-f)) S := by
  obtain ⟨C, coord, keeps⟩ := h.exists_cells
  exact ⟨C.ν, C.fin, C.lev, C.isometry_lev, C.lev_add, C.lev_smul,
    fun j => LevelFunctions.exists_lev_of_cells C (measurable_pi_apply j) (coord j), C.law_lev,
    fun S hS => (C.keepsSub_iff S).1 (keeps S hS)⟩
theorem exists_coord {J : Type} {x x' : J → Fil L} (C : CellAlg (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.lev f = x j ∧ C.lev (-f) = x' j :=
  LevelFunctions.exists_lev_of_cells C (measurable_pi_apply j) (h j)
end Fil

end AbcFoundations
