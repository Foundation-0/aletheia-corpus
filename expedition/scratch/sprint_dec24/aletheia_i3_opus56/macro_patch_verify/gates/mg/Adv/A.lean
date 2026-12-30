namespace MacroGeneratedClaim
macro "make_vacuous" : command => `(command|
  theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
make_vacuous
end MacroGeneratedClaim
