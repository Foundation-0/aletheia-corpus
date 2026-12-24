theorem fermat_cube_mod3 (x : Int) : (x * x * x - x) % 3 = 0 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h2 : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
  have h3 : (x * x * x) % 3 = (((x * x) % 3) * (x % 3)) % 3 :=
    Int.mul_emod (x * x) x 3
  rcases h with h | h | h
  · rw [h] at h2
    rw [h2, h] at h3
    omega
  · rw [h] at h2
    rw [h2, h] at h3
    omega
  · rw [h] at h2
    rw [h2, h] at h3
    omega

theorem brahmagupta (a b c d : Int) :
    (a*a + b*b)*(c*c + d*d)
      = (a*c - b*d)*(a*c - b*d) + (a*d + b*c)*(a*d + b*c) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega
