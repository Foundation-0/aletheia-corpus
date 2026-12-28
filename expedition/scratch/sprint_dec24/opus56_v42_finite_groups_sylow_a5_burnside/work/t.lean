import FiniteGroupsSylow.Soundness
open FiniteGroupsSylow
def a4 : List (Alt 4) := altList 4
def tab : List Nat := (a4.flatMap fun a => a4.map fun b => (a4.map altCode).idxOf (altCode (a*b)))
def inv : List Nat := a4.map fun a => (a4.map altCode).idxOf (altCode a⁻¹)
#eval tab
#eval inv
#eval (check ⟨1,[[12,0,0],tab,inv]⟩).code
