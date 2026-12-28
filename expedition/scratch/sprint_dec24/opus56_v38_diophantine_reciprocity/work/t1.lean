theorem a1 (x1 x2 y1 y2 d : Int) : (x1*x2+d*y1*y2)*(x1*x2+d*y1*y2) - d*((x1*y2+y1*x2)*(x1*y2+y1*x2)) = (x1*x1-d*(y1*y1))*(x2*x2-d*(y2*y2)) := by grind
theorem a2 (a b n: Int) (h : -n ≤ 2*a) (h' : 2*a ≤ n) : 4*(a*a) ≤ n*n := by
  have := Int.mul_nonneg (show 0 ≤ n - 2*a by omega) (show 0 ≤ n+2*a by omega)
  grind
theorem a3 (a b : Int) (h : 0 < a) (h2 : 0 < b) : 0 < a*b := Int.mul_pos h h2
theorem a4 (x y d x1 y1: Int) (h : x*x-d*(y*y)=1) (h2 : x1*x1-d*(y1*y1)=1) : (x*x1-d*(y*y1))*(x*x1-d*(y*y1)) - d*((y*x1-x*y1)*(y*x1-x*y1)) = 1 := by grind
theorem a5 (p a b c d:Int) (h : p ∣ a - b) (h2 : p ∣ c - d) : p ∣ a*c - b*d := by grind
theorem a6 (p a b c :Int) (h : p ∣ a - b) (h2 : p ∣ b - c) : p ∣ a - c := by grind
example (n : Int) (h : ∃ a b : Int, n = a*a+b*b) : n % 4 ≠ 3 := by grind
theorem sq4 (a : Int) : (a*a)%4 = 0 ∨ (a*a)%4=1 := by
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases h with h|h|h|h <;> simp [Int.mul_emod, h]
#check @Int.gcd_eq_natAbs
#check @Nat.Coprime.dvd_of_dvd_mul_left
#check @List.perm_cons_erase
#check @List.Perm
#check @List.Nodup.erase
#check @List.Nodup.mem_erase_iff
#check @Int.dvd_natAbs
#check @Nat.le_div_iff_mul_le
