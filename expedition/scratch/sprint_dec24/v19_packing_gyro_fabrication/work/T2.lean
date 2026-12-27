example (a b p q : Rat) (d : Nat) (h4 : (d:Rat)*(b*b)*((d:Rat)*(q*q)) ≤ a*a*(p*p)) : (d:Rat)*(b*q)*((d:Rat)*(b*q)) ≤ a*p*(a*p) := by grind
example (a b p q : Rat) (d : Nat) (h4 : (d:Rat)*(b*b)*((d:Rat)*(q*q)) ≤ a*a*(p*p)) : (d:Rat)*(b*q)*((d:Rat)*(b*q)) ≤ a*p*(a*p) := by generalize (d:Rat) = D at *;  grind
example (a b p q : Rat) (d : Nat) (h4 : (d:Rat)*(b*b)*((d:Rat)*(q*q)) ≤ a*a*(p*p)) : (d:Rat)*(b*q)*((d:Rat)*(b*q)) ≤ a*p*(a*p) := by generalize (d:Rat) = D at *;  grind only
#check @Rat.divInt_self'
#check @Rat.num_divInt_den
#check @Rat.divInt_eq_div
#check @Rat.mkRat_self
#check @Rat.mul_def
#check @Rat.mkRat_mul_mkRat
