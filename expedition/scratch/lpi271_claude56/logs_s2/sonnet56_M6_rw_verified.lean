/-!
Exact 2x2 integer matrices in pure Init Lean 4 (no imports).
Proves Cayley-Hamilton and multiplicativity of the determinant.
-/

/-- The matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Mat2

def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def matAdd (M N : Mat2) : Mat2 := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

def matSub (M N : Mat2) : Mat2 := ⟨M.a - N.a, M.b - N.b, M.c - N.c, M.d - N.d⟩

def smul (k : Int) (M : Mat2) : Mat2 := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

def id2 : Mat2 := ⟨1, 0, 0, 1⟩

def zero2 : Mat2 := ⟨0, 0, 0, 0⟩

def tr2 (M : Mat2) : Int := M.a + M.d

def det2 (M : Mat2) : Int := M.a * M.d - M.b * M.c

private theorem cancel_cross (x y : Int) : x - y + (y - x) = 0 := by
  rw [← Int.neg_sub x y, Int.add_right_neg]

private theorem mul_swap_inner (x y z w : Int) : x * y * (z * w) = x * z * (y * w) := by
  rw [Int.mul_assoc, Int.mul_left_comm y, ← Int.mul_assoc]

/-- Cayley-Hamilton, one entry at a time. -/
theorem cayley_hamilton_entries (M : Mat2) :
    (matMul M M).a - tr2 M * M.a + det2 M * 1 = 0 ∧
    (matMul M M).b - tr2 M * M.b + det2 M * 0 = 0 ∧
    (matMul M M).c - tr2 M * M.c + det2 M * 0 = 0 ∧
    (matMul M M).d - tr2 M * M.d + det2 M * 1 = 0 := by
  cases M with
  | mk a b c d =>
    dsimp only [matMul, tr2, det2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_one, Int.add_mul, Int.add_sub_add_left, Int.mul_comm d a, cancel_cross]
    · rw [Int.mul_zero, Int.add_zero, Int.add_mul, Int.mul_comm b d, Int.sub_self]
    · rw [Int.mul_zero, Int.add_zero, Int.add_mul, Int.mul_comm c a, Int.sub_self]
    · rw [Int.mul_one, Int.add_mul, Int.add_sub_add_right, Int.mul_comm c b, cancel_cross]

/-- Cayley-Hamilton: `M^2 - tr(M) * M + det(M) * I = 0`. -/
theorem cayley_hamilton (M : Mat2) :
    matAdd (matSub (matMul M M) (smul (tr2 M) M)) (smul (det2 M) id2) = zero2 := by
  obtain ⟨ha, hb, hc, hd⟩ := cayley_hamilton_entries M
  show Mat2.mk ((matMul M M).a - tr2 M * M.a + det2 M * 1)
      ((matMul M M).b - tr2 M * M.b + det2 M * 0)
      ((matMul M M).c - tr2 M * M.c + det2 M * 0)
      ((matMul M M).d - tr2 M * M.d + det2 M * 1) = Mat2.mk 0 0 0 0
  rw [ha, hb, hc, hd]

/-- The determinant is multiplicative on `matMul`. -/
theorem det2_matMul (M N : Mat2) : det2 (matMul M N) = det2 M * det2 N := by
  cases M with
  | mk a b c d =>
    cases N with
    | mk e f g h =>
      dsimp only [det2, matMul]
      -- Expand both sides into products of monomials.
      rw [Int.add_mul (a * e), Int.add_mul (a * f), Int.mul_add (a * e), Int.mul_add (b * g),
        Int.mul_add (a * f), Int.mul_add (b * h), Int.sub_mul (a * d),
        Int.mul_sub (a * d), Int.mul_sub (b * c)]
      -- Rename each monomial on the left to match its partner.
      have p : a * f * (c * e) = a * e * (c * f) := by
        rw [mul_swap_inner a f, mul_swap_inner a e, Int.mul_comm f]
      have s : b * h * (d * g) = b * g * (d * h) := by
        rw [mul_swap_inner b h, mul_swap_inner b g, Int.mul_comm h]
      have q : a * e * (d * h) = a * d * (e * h) := mul_swap_inner ..
      have r : b * g * (c * f) = b * c * (f * g) := by
        rw [mul_swap_inner b g, Int.mul_comm g]
      have t : a * f * (d * g) = a * d * (f * g) := mul_swap_inner ..
      have u : b * h * (c * e) = b * c * (e * h) := by
        rw [mul_swap_inner b h, Int.mul_comm h]
      rw [p, s, q, r, t, u]
      -- The two shared monomials cancel.
      rw [Int.add_assoc (a * e * (c * f)), Int.add_assoc (a * e * (c * f)),
        Int.add_sub_add_left, ← Int.add_assoc (a * d * (e * h)),
        ← Int.add_assoc (a * d * (f * g)), Int.add_sub_add_right]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_assoc (a * d * (e * h)), Int.add_assoc (a * d * (e * h)),
        Int.add_comm (-(b * c * (e * h))), Int.add_left_comm (b * c * (f * g))]

end Mat2

/-! Axiom audit: the build fails if any dependency list changes (for example `sorryAx`). -/

/-- info: 'Mat2.cayley_hamilton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mat2.cayley_hamilton

/-- info: 'Mat2.cayley_hamilton_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mat2.cayley_hamilton_entries

/-- info: 'Mat2.det2_matMul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mat2.det2_matMul
