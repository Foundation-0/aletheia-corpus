module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.Defs
import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.StrandExchange
import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.WireRemoval

@[expose] public section

namespace AbcFoundations.Diagonal
variable [Val] {D i x x' w s : ℕ} {p : UseSizes}
theorem swap_of (h : Quad D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    Swap D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (RemovalExchange.sq_of_quad h).elim fun S => RemovalExchange.swap_of_sq S hx hs
theorem rem_of (h : Quad D i p x w s) (hs : w ≤ s) : WireRemoval D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (RemovalExchange.sq_of_quad h).elim fun S => RemovalExchange.rem_of_sq S hs

end AbcFoundations.Diagonal
