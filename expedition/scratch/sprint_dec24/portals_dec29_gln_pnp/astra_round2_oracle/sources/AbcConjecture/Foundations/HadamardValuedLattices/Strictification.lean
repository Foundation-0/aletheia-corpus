module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus
import AbcConjecture.Foundations.HadamardValuedLattices.TermModel.OrderReflection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R]
theorem exists_strictification (M : PP.{u} R) (c : M.Congr) : ∃ (N : PP.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := Strict.exists_strictification M c
end PP

end AbcFoundations
