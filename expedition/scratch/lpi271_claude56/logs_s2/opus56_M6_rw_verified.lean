/-
  2x2 integer matrices: Cayley-Hamilton and multiplicativity of det.

  Pure Init: no imports, no sorry, no axioms. "No axioms" is meant literally:
  the core Int ring lemmas (Int.add_comm, Int.mul_assoc, ...) depend on propext,
  and grind / ac_rfl / closing simp calls add more, so the few ring laws needed
  are reproved here from Int.subNatNat. The guards at the end of the file make
  compilation fail if any axiom ever enters the main theorems.
-/

namespace M6

/-! ### Nat semiring laws without propext -/

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

/-- Rewrite one side at a time to a sorted sum of products. Working inside
    `conv` keeps the proof term to congruence and transitivity, with no propext. -/
macro "nat_ring" : tactic => `(tactic| (
  try conv =>
    lhs
    simp only [Nat.mul_add, nat_add_mul, Nat.mul_comm, nat_mul_left_comm, nat_mul_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero, Nat.zero_mul]
  try conv =>
    rhs
    simp only [Nat.mul_add, nat_add_mul, Nat.mul_comm, nat_mul_left_comm, nat_mul_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero, Nat.zero_mul]))

/-! ### Integers as differences of naturals -/

/-- `z p n` is the integer `p - n`. -/
abbrev z (p n : Nat) : Int := Int.subNatNat p n

theorem z_shift (p n k : Nat) : z (p + k) (n + k) = z p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    show Int.subNatNat (p + k + 1) (n + k + 1) = Int.subNatNat (p + k) (n + k)
    unfold Int.subNatNat
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem z_eq {p n q m : Nat} (h : p + m = q + n) : z p n = z q m := by
  rw [← z_shift p n m, h, Nat.add_comm n m, z_shift]

theorem z_ofNat (k : Nat) : Int.ofNat k = z k 0 := by
  show Int.ofNat k = Int.subNatNat k 0
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem z_negOfNat (k : Nat) : Int.negOfNat k = z 0 k := by
  cases k <;> rfl

theorem z_pos (k n : Nat) : z (k + n) n = Int.ofNat k := by
  rw [z_ofNat]; exact z_eq rfl

theorem z_negS (k p : Nat) : z p (k + 1 + p) = Int.negSucc k := by
  show _ = z 0 (k + 1)
  apply z_eq; nat_ring

theorem z_rep (a : Int) : ∃ p n, a = z p n := by
  cases a with
  | ofNat k => exact ⟨k, 0, z_ofNat k⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem nat_split (p n : Nat) : (∃ k, p = k + n) ∨ (∃ k, n = k + 1 + p) := by
  induction n with
  | zero => exact Or.inl ⟨p, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · cases k with
      | zero => exact Or.inr ⟨0, by rw [hk]; nat_ring⟩
      | succ k => exact Or.inl ⟨k, by rw [hk]; nat_ring⟩
    · exact Or.inr ⟨k + 1, by rw [hk]; nat_ring⟩

theorem z_neg (p n : Nat) : -(z p n) = z n p := by
  rcases nat_split p n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [z_pos]
    show Int.negOfNat k = _
    rw [z_negOfNat]; apply z_eq; nat_ring
  · rw [z_negS, z_pos]; rfl

theorem z_add (p n q m : Nat) : z p n + z q m = z (p + q) (n + m) := by
  rcases nat_split p n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases nat_split q m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [z_pos, z_pos]
    show Int.ofNat (k + l) = _
    rw [z_ofNat]; apply z_eq; nat_ring
  · rw [z_pos, z_negS]
    show z k (l + 1) = _
    apply z_eq; nat_ring
  · rw [z_negS, z_pos]
    show z l (k + 1) = _
    apply z_eq; nat_ring
  · rw [z_negS, z_negS]
    show z 0 (k + l + 1 + 1) = _
    apply z_eq; nat_ring

theorem z_mul (p n q m : Nat) : z p n * z q m = z (p * q + n * m) (p * m + n * q) := by
  rcases nat_split p n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases nat_split q m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [z_pos, z_pos]
    show Int.ofNat (k * l) = _
    rw [z_ofNat]; apply z_eq; nat_ring
  · rw [z_pos, z_negS]
    show Int.negOfNat (k * (l + 1)) = _
    rw [z_negOfNat]; apply z_eq; nat_ring
  · rw [z_negS, z_pos]
    show Int.negOfNat ((k + 1) * l) = _
    rw [z_negOfNat]; apply z_eq; nat_ring
  · rw [z_negS, z_negS]
    show Int.ofNat ((k + 1) * (l + 1)) = _
    rw [z_ofNat]; apply z_eq; nat_ring

/-! ### Int ring laws without axioms -/

theorem add_comm (a b : Int) : a + b = b + a := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  rw [z_add, z_add]; apply z_eq; nat_ring

theorem add_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  obtain ⟨r, l, rfl⟩ := z_rep c
  rw [z_add, z_add, z_add, z_add]; apply z_eq; nat_ring

theorem add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_comm (a b : Int) : a * b = b * a := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  rw [z_mul, z_mul]; apply z_eq; nat_ring

theorem mul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  obtain ⟨r, l, rfl⟩ := z_rep c
  rw [z_mul, z_mul, z_mul, z_mul]; apply z_eq; nat_ring

theorem mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  obtain ⟨r, l, rfl⟩ := z_rep c
  rw [z_add, z_mul, z_mul, z_mul, z_add]; apply z_eq; nat_ring

theorem add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem add_neg_self (a : Int) : a + -a = 0 := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  rw [z_neg, z_add]
  show _ = z 0 0
  apply z_eq; nat_ring

theorem mul_one (a : Int) : a * 1 = a := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  show z p n * z 1 0 = _
  rw [z_mul, Nat.mul_one, Nat.mul_one]; apply z_eq; nat_ring

/-- Product of two differences. -/
theorem sub_mul_sub (a b c d : Int) :
    (a - b) * (c - d) = (a * c + b * d) - (a * d + b * c) := by
  obtain ⟨p, n, rfl⟩ := z_rep a
  obtain ⟨q, m, rfl⟩ := z_rep b
  obtain ⟨r, l, rfl⟩ := z_rep c
  obtain ⟨s, k, rfl⟩ := z_rep d
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [z_neg, z_neg, z_add, z_add, z_mul, z_mul, z_mul, z_mul, z_mul,
    z_add, z_add, z_neg, z_add]
  apply z_eq; nat_ring

/-- Differences agree when the cross sums agree. -/
theorem sub_eq_sub {a b c d : Int} (h : a + d = c + b) : a - b = c - d := by
  have cancel : ∀ x y : Int, x + y + -y = x := fun x y => by
    rw [add_assoc, add_neg_self, Int.add_zero]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← cancel a d, h, add_assoc c b,
    add_comm b, add_assoc c, add_assoc (-d), add_neg_self, Int.add_zero]

/-- `int_ring` closes semiring identities over Int (no subtraction). -/
macro "int_ring" : tactic => `(tactic| (
  try conv =>
    lhs
    simp only [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc]
  try conv =>
    rhs
    simp only [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc]))

/-! ### 2x2 integer matrices -/

/-- The matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Exact matrix product (rows times columns). -/
def matMul (M N : Mat2) : Mat2 where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

def tr2 (M : Mat2) : Int := M.a + M.d

def det2 (M : Mat2) : Int := M.a * M.d - M.b * M.c

def matAdd (M N : Mat2) : Mat2 := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def matSub (M N : Mat2) : Mat2 := ⟨M.a - N.a, M.b - N.b, M.c - N.c, M.d - N.d⟩
def smul (k : Int) (M : Mat2) : Mat2 := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩
def one2 : Mat2 := ⟨1, 0, 0, 1⟩
def zero2 : Mat2 := ⟨0, 0, 0, 0⟩

/-- The characteristic polynomial of `M` evaluated at `M`:
    `M^2 - tr(M) * M + det(M) * I`. -/
def charEval (M : Mat2) : Mat2 :=
  matAdd (matSub (matMul M M) (smul (tr2 M) M)) (smul (det2 M) one2)

/-! ### Main theorems -/

/-- Diagonal helper: `(x - y) + (u - v) = 0` when `x + u = y + v`. -/
theorem diag_zero {x y u v : Int} (h : x + u = y + v) : x - y + (u - v) * 1 = 0 := by
  have h' : x - y = v - u := sub_eq_sub (by rw [h, add_comm])
  rw [mul_one, h', Int.sub_eq_add_neg, Int.sub_eq_add_neg, add_assoc,
    ← add_assoc (-u), add_comm (-u) u, add_neg_self, add_comm 0, Int.add_zero, add_neg_self]

/-- Off-diagonal helper: `(x - y) + k * 0 = 0` when `x = y`. -/
theorem off_zero {x y k : Int} (h : x = y) : x - y + k * 0 = 0 := by
  rw [h, Int.mul_zero, Int.add_zero, Int.sub_eq_add_neg, add_neg_self]

/-- Cayley-Hamilton, entrywise. -/
theorem cayley_hamilton_entries (M : Mat2) :
    (matMul M M).a - tr2 M * M.a + det2 M * 1 = 0 ∧
    (matMul M M).b - tr2 M * M.b + det2 M * 0 = 0 ∧
    (matMul M M).c - tr2 M * M.c + det2 M * 0 = 0 ∧
    (matMul M M).d - tr2 M * M.d + det2 M * 1 = 0 := by
  obtain ⟨a, b, c, d⟩ := M
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a * a + b * c - (a + d) * a + (a * d - b * c) * 1 = 0
    apply diag_zero; int_ring
  · show a * b + b * d - (a + d) * b + (a * d - b * c) * 0 = 0
    apply off_zero; int_ring
  · show c * a + d * c - (a + d) * c + (a * d - b * c) * 0 = 0
    apply off_zero; int_ring
  · show c * b + d * d - (a + d) * d + (a * d - b * c) * 1 = 0
    apply diag_zero; int_ring

/-- Cayley-Hamilton as a matrix equation: `M^2 - tr(M) * M + det(M) * I = 0`. -/
theorem cayley_hamilton (M : Mat2) : charEval M = zero2 := by
  obtain ⟨ha, hb, hc, hd⟩ := cayley_hamilton_entries M
  show Mat2.mk _ _ _ _ = Mat2.mk 0 0 0 0
  exact (congr (congr (congr (congrArg Mat2.mk ha) hb) hc) hd)

/-- The determinant is multiplicative. -/
theorem det2_matMul (M N : Mat2) : det2 (matMul M N) = det2 M * det2 N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨e, f, g, h⟩ := N
  show (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g)
    = (a * d - b * c) * (e * h - f * g)
  rw [sub_mul_sub]
  apply sub_eq_sub; int_ring

/-! ### Axiom guards (silent on success, compile error otherwise) -/

/-- info: 'M6.cayley_hamilton_entries' does not depend on any axioms -/
#guard_msgs in #print axioms cayley_hamilton_entries

/-- info: 'M6.cayley_hamilton' does not depend on any axioms -/
#guard_msgs in #print axioms cayley_hamilton

/-- info: 'M6.det2_matMul' does not depend on any axioms -/
#guard_msgs in #print axioms det2_matMul

end M6
