module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.Degenerations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace ChainGraded
open PP PP.Sub FiniteLengthSystem
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Sq
variable {M : PP.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem mk_mem_iff {S : (PP.sq A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (sqLift S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem exists_rep (y : ι → (PP.sq A B hBA).W) : ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end Sq

variable {M : FiniteLengthSystem.{u} R} (C : M.FChain) {f : M.toPP.defEnd} (hf : ∀ j, (C.c j).mapEnd f ≤ C.c j)
include hf

end ChainGraded

end AbcFoundations
