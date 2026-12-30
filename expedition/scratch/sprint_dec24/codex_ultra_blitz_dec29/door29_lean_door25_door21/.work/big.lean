import Init
set_option maxRecDepth 2048
#check Nat.shiftLeft
example : (2^3000000: Nat) ≠ 0 := by decide +kernel
example : (Nat.shiftLeft 1 2800000 / 2^2799999:Nat) = 2 := by decide +kernel
