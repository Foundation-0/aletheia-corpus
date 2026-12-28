open Lean.Grind
#check @List.perm_ext_iff_of_nodup
#check @List.Perm.foldr_eq
#check @List.Perm.prod_nat
#synth CommRing (Fin 3)
#synth Field Rat
#synth CommRing Int
#synth CommSemiring Nat
example {D} [Ring D] (a b c : D) (h : a * b = 1) (h2 : c * a = 1) : b = c := by grind
example {D} [Ring D] (a b c : D)  : (a+b)*(a+b) = a*a+a*b+b*a+b*b := by grind
example {D} [CommRing D] (a b c : D) (h : a*b = 1) : (a+b)^2 = a*a+2+b*b := by grind
example {D} [CommRing D] (a : D) (n k: Nat) : a^(n+k+1) = a*a^n*a^k := by grind
example (n : Nat) (f: Nat→ Nat) : @HAdd.hAdd Nat Nat Nat (@instHAdd _ Semiring.toAdd) n 1 > n := by omega
