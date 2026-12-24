theorem fermat_cube_mod3 (x : Int) : (x * x * x - x) % 3 = 0 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  -- push % 3 down to the occurrences of x
  rw [Int.sub_emod, Int.mul_emod, Int.mul_emod x x]
  -- check the three residues
  rcases h with h | h | h <;> rw [h] <;> rfl

theorem brahmagupta (a b c d : Int) :
    (a*a + b*b) * (c*c + d*d)
      = (a*c - b*d) * (a*c - b*d) + (a*d + b*c) * (a*d + b*c) := by
  -- expand both sides and normalize every monomial up to associativity and commutativity
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  -- the nonlinear monomials are now atoms, so the goal is linear
  omega
