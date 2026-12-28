import ContextualityWignerMagic
open ContextualityWignerMagic
#print axioms Fin.cases
#print axioms bcons
#print axioms rmX
#print axioms rmC
#print axioms steane
#print axioms bitLists
#print axioms pmSign
#print axioms wtTable
#print axioms ghz
#print axioms PStr.entry
#print axioms GInt.ipow
#print axioms List.instDecidableMemOfLawfulBEq
#print axioms Nat.decidableForallFin
#print axioms Nat.testBit
example : ∀ i j : Fin 3, i = j ∨ i ≠ j := by decide
theorem a1 : ∀ i : Fin 3, i = i := by decide
#print axioms a1
theorem a2 : ∀ r ∈ bitLists 3, r = r := by decide +kernel
#print axioms a2
theorem a3 : ∀ r ∈ bitLists 3, r = r := by decide
#print axioms a3
theorem a4 : wt (rmX 0) = 8 := by decide +kernel
#print axioms a4
theorem a5 : wt (rmX 0) = 8 := by decide
#print axioms a5
