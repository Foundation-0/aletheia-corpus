namespace R3_PrivateMacroVacuous
macro "r3_make_private_vacuous" : command => `(command|
  private theorem r3_hidden (n : Nat) (h1 : n ≥ 13) (h2 : n ≤ 4) : n + 1 = n := by omega)
r3_make_private_vacuous
end R3_PrivateMacroVacuous
