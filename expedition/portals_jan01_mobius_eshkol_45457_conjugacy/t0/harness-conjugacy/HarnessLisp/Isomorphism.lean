import HarnessLisp.Unmarked

/-! An isomorphism is a pair of inverse, initial-state-preserving homomorphisms.
    The same value map acts on the program, argument and result of a call. -/
namespace HarnessLisp.Recovery
open HarnessLisp.Unmarked

structure Iso (M N : System) where
  toHom : Hom M N
  invHom : Hom N M
  leftX : ∀ x, invHom.code (toHom.code x) = x
  rightX : ∀ y, toHom.code (invHom.code y) = y
  leftS : ∀ s, invHom.state (toHom.state s) = s
  rightS : ∀ t, toHom.state (invHom.state t) = t

abbrev Aut (M : System) := Iso M M

def FixX (M : System) (x : M.X) : Prop := ∀ e : Aut M, e.toHom.code x = x

end HarnessLisp.Recovery
