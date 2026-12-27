prelude
import Init.Omega
import Init.Grind
import Init.Data.Int.OfNat
import Init.GrindInstances
import Init.Data.Nat.Lemmas

example (x y : Nat) : (x+1)*(x+y) = x*x+x*y+x+y := by grind
example (x y : Nat) (h : x ≤ y) : x+3 ≤ y+4 := by omega
example (x : Nat) : (x+1)*(x+1) = x*x+2*x+1 := by grind
