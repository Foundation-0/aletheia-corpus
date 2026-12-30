module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.StarMove
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.Statements
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def skew {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma skew_apply {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    skew ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [skew]

def routingEndpoint {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end SortingNetworks
