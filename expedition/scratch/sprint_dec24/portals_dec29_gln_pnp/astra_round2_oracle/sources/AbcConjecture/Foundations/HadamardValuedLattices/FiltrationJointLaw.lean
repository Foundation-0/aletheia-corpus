module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.JointLaw

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
theorem exists_law (x y : Fil L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := FilDistance.exists_law x y
def law2 (x y : Fil L) : Measure (ℝ × ℝ) := (exists_law x y).choose
def law (x : Fil L) : Measure ℝ := (law2 x x).map Prod.fst
def mean (x : Fil L) : ℝ := ∫ a, a ∂x.law
def choquet (deg : L → ℝ) (x : Fil L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end Fil
def Fil.ctr {L : Type*} [RkLat L] (y : Fil L) : Fil L := y.addConst (-y.mean)

end AbcFoundations
