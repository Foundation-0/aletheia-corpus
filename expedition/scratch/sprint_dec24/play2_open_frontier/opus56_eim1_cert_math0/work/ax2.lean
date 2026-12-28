theorem a1 (a b : Int) (h : a < b) : a + 1 ≤ b := by lia
theorem a2 (a b : Int) (h : a < b) : a + 1 ≤ b := by apply Decidable.byContradiction; intro g; lia
theorem a3 (a b : Int) (h : a < b) : a + 1 ≤ b := by simp +arith [h]; exact h
theorem a4 (a b : Nat) (h : a < b) (g : b < a + 1): False := by grind
theorem a5 (a b : Int) (h : (a+b)*(a+b) ≠ a*a+2*a*b+b*b) : False := by grind
theorem a6 (a b : Int) (h : (a+b)*(a+b) ≠ a*a+2*a*b+b*b) : False := by grind -linarith -lia
theorem a7 {α} [Lean.Grind.CommRing α] (a b : α) (h : (a+b)*(a+b) ≠ a*a+2*a*b+b*b) : False := by grind
theorem a8 (a b c : Int) (h : a = b + c) (g : a*a ≠ b*b+2*b*c+c*c): False := by grind
theorem a9 (a b : Nat) (h : a % 5 = 3) (g: a - 2 + 1 = 0): False := by lia
theorem a10 (a b : Int) (h : max a b = a) (g : ¬ b ≤ a) : False := by grind
theorem a11 (a b : Int) (h : a ≤ b) (g : ¬ b.natAbs * 0 = 0) : False := by grind
theorem a12 (a b c: Int) (h : a < b) (h2 : b < c) : a < c := by exact Int.lt_trans h h2
theorem a13 (a b c: Nat) (h : a = b) (h2 : b = c) (f : Nat → Nat) (g : f a ≠ f c): False := by grind
theorem a14 (a b c: Int) (h : a = b + c) : a*a = b*b+2*b*c+c*c := by
  subst h; simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]; simp +arith
theorem a15 (a b : Nat) (h : a ≤ b) : a * 2 + 3 ≤ b * 2 + 4 := by simp +arith; exact Nat.le_succ_of_le h
theorem a16 (n:Nat) (h : 0 < n) : n / 2 < n := Nat.div_lt_self h (by decide)
theorem a17 (a b:Int) (h : 0 < b): a % b < b := Int.emod_lt_of_pos a h
theorem a18 (a b:Nat) : Nat.gcd (a+b) b = Nat.gcd a b := by simp
theorem a19 (a b:Int) : (Int.gcd a b : Int) ∣ a := Int.gcd_dvd_left a b
theorem a20 (l : List Nat) : (l ++ []).length = l.length := by simp
theorem a21 : (List.range 20).foldl (·+·) 0 = 190 := by decide
theorem a22 (a b c d : Nat) : a*b*c*d = d*c*b*a := by ac_rfl
theorem a23 (n : Nat): n.testBit 0 = n.testBit 0 := rfl
theorem a24 (l : List Nat) (h : ∀ x ∈ l, x < 5) (x) (hx : x∈ l): x ≠ 7 := by intro e; subst e; exact absurd (h _ hx) (by decide)
#print axioms a1
#print axioms a2
#print axioms a3
#print axioms a4
#print axioms a5
#print axioms a6
#print axioms a7
#print axioms a8
#print axioms a9
#print axioms a10
#print axioms a11
#print axioms a12
#print axioms a13
#print axioms a14
#print axioms a15
#print axioms a16
#print axioms a17
#print axioms a18
#print axioms a19
#print axioms a20
#print axioms a21
#print axioms a22
#print axioms a23
#print axioms a24
