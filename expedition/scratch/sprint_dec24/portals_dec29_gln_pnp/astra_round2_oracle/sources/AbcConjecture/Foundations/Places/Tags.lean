module

public import AbcConjecture.Foundations.Places.Tags.Norms
public import AbcConjecture.Foundations.Places.Tags.Tower

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace TagSys
variable {T : Type} [Preorder T] (τ : TagSys T)

theorem exists_real : Nonempty τ.Real :=
  let ⟨P⟩ := τ.exists_preReal
  let ⟨_, ⟨e⟩⟩ := P.N.exists_closed P.tame
  P.exists_real e

end TagSys

end AbcFoundations
