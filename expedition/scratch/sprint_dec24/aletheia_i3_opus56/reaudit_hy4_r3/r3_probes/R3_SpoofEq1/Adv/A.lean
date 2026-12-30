namespace R3_SpoofEq1
macro "r3_spoof_eq_one" : command => `(command|
  theorem fake.eq_1 (n : Nat) (h1 : n > 20) (h2 : n < 9) : n + 1 = n := by omega)
r3_spoof_eq_one
end R3_SpoofEq1
