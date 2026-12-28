import Init
def guardN (n : Nat) : Nat := (Nat.shiftRight n 10)%1024
theorem test : guardN 0x1000 = 4 := by rfl
#print axioms test
def checkX (b : Bool) : Bool := b && true
theorem testx : checkX (Nat.beq 12 12) = true := by rfl
#print axioms testx
