module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.WeightedNetworks

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
open Classical
noncomputable section

def cmpStep {α : Type} [LinearOrder α] {u : ℕ} (l : Bits u × Fin u) (it : Bits u → α) (p : Bits u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def Pass {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (Bits u × Fin u) → (Bits u → α) → Prop
  | [], _ => True
  | l :: ls, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      Pass key ls (cmpStep l it)
def BitonicSortingNetwork : Prop := ∀ u, ∃ ly : List (Bits u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : Bits u → α, Pass key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end SortingNetworks
