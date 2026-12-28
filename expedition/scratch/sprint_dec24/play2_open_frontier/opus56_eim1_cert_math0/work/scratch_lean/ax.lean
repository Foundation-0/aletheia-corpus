theorem t1 (a b : Int) (h : a < b) : a + 1 ≤ b := by omega
theorem t2 (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t3 (a b : Nat) (h : a < b) : ¬ b ≤ a := by omega
theorem t4 {α} [Lean.Grind.CommRing α] (a b : α) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t5 (a b : Int) : max a b = a ∨ max a b = b := by omega
theorem t6 (n : Nat) : (List.replicate n 0).sum = 0 := by simp
theorem t7 (a b c : Int) (h : a = b + c) : a*a = b*b+2*b*c+c*c := by grind
theorem t8 (a b : Nat) (h : a ∣ b) (hb : b ∣ a) : a = b := Nat.dvd_antisymm h hb
theorem t9 (x : Fin 5) : x.val < 7 := by omega
theorem t10 (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]; omega
theorem t11 (a b d: Int) (h : d ∣ a) (h' : d ∣ b): d ∣ a*a + b := by
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h) h'
theorem t12 (a b : Nat) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
theorem t13 (a b : Int) (h: ¬ (a ≤ b)) : b < a := by omega
theorem t14 (p : Prop) [Decidable p] (a b : Int) (h : p → a ≤ b) (g: ¬p → a < b): a ≤ b := by omega
theorem t15 (p : Prop) [Decidable p] (a b : Int) (h : p → a ≤ b) (g: ¬p → a < b): a ≤ b := by by_cases h : p <;> simp_all <;> omega
theorem t16 : (2:Nat)^5930 < 3^5000 := by decide +kernel
theorem t17 (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by ring_nf
#print axioms t1
#print axioms t2
#print axioms t3
#print axioms t4
#print axioms t5
#print axioms t6
#print axioms t7
#print axioms t8
#print axioms t9
#print axioms t10
#print axioms t11
#print axioms t12
#print axioms t13
#print axioms t14
#print axioms t15
#print axioms t16
