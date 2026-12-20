import Init
example (x : Rat) : 0 ≤ x*x := by grind
example (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) : x = 0 := by grind
example (x : Rat) (h : x * x = 0) : x = 0 := by grind
example (a b c : Rat) : (a+b)*(a-b)*c = a*a*c - b*b*c := by grind
example (x : Int) : 0 ≤ x*x := Int.mul_self_nonneg x
example (x : Int) (h : x * x = 0) : x = 0 := by grind
#check @Rat.mul_self_nonneg
#check @Fin.castSucc
