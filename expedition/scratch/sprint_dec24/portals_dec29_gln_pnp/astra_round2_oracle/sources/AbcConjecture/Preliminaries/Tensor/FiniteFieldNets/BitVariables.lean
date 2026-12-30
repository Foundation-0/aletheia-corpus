module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AbcConjecture.Preliminaries.Tensor.ParityComputable.TernaryConstraints
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.CoverTowers
public import AbcConjecture.Preliminaries.Tensor.Plane.BalancedNetworks
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import AbcConjecture.Preliminaries.Tensor.ParityComputable.RingSystems

@[expose] public section
set_option linter.unusedSectionVars false
namespace RankBalancing
class Val where
  K : Type
  [i1 : Field K]
  [i2 : Fintype K]
attribute [instance] Val.i1 Val.i2
open Finset SpectralPoints Classical
open W (F)
open Comp (Lit nv binaryValue_eq_sum nv_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end RankBalancing
