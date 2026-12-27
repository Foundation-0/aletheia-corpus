p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace('''  have h5 := Quad.mul_nonneg (Quad.abs_nonneg (err golden p q) (y := _ - _) (Quad.sub_nonneg.mpr h4)
''','''  have h5 := Quad.mul_nonneg (Quad.abs_nonneg (err golden p q)) (Quad.sub_nonneg.mpr h4)
''')
s=s.replace("rcases Classical.em (2 - golden ≤ q * e)","rcases Classical.em (2 - golden ≤ (q : Quad 5) * e)")
a=s.index("/-- `|F(n) φ - F(n+1)| = φ^(-n)`"); b=s.index("/-! ## Fractions approximate `φ` badly")
s=s[:a]+'''theorem conj_pow (n : Nat) : (1 - golden) ^ n = (alt n : Quad 5) * (golden - 1) ^ n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, ih, Lean.Grind.Semiring.pow_succ, alt, Quad.intCast_neg]; grind

theorem fib_error_val (n : Nat) : err golden (fib (n + 1)) (fib n) = -(alt n : Quad 5) * (golden - 1) ^ n := by
  have := congrArg ZPhi.val (fib_error n)
  rw [ZPhi.val_pow, show ZPhi.phi.conj.val = 1 - golden by decide +kernel, conj_pow] at this
  simp only [err, ZPhi.val, Quad.intCast_neg] at *; grind

theorem small_pow_pos (n : Nat) : 0 < (golden - 1) ^ n := Quad.pow_pos (by decide +kernel) n

/-- `|F(n) φ - F(n+1)| = (φ - 1)^n`, where `φ - 1 = 1/φ`. -/
theorem fib_error_abs (n : Nat) : Quad.abs (err golden (fib (n + 1)) (fib n)) = (golden - 1) ^ n := by
  have h := small_pow_pos n
  rw [fib_error_val]
  rcases alt_cases n with h1 | h1 <;> rw [h1]
  · rw [show (((1 : Int) : Quad 5)) = 1 from rfl]; unfold Quad.abs; grind
  · rw [Quad.intCast_neg, show (((1 : Int) : Quad 5)) = 1 from rfl]; unfold Quad.abs; grind

theorem inverse_pow (n : Nat) : (golden - 1) ^ n * golden ^ n = 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have := golden_sq
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]; grind

/-- `|F(n) φ - F(n+1)| = φ^(-n)`, written without a negative power. -/
theorem fib_error_exact (n : Nat) : Quad.abs (err golden (fib (n + 1)) (fib n)) * golden ^ n = 1 := by
  rw [fib_error_abs, inverse_pow]

/-- Binet's formula. -/
theorem binet (n : Nat) : Quad.root * (fib n : Quad 5) = golden ^ n - (1 - golden) ^ n ∧
    Quad.root * (fib (n + 1) : Quad 5) = golden ^ (n + 1) - (1 - golden) ^ (n + 1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := golden_sq
    simp only [fib_succ, Quad.intCast_add, Lean.Grind.Semiring.pow_succ] at *; grind

'''+s[b:]
a=s.index("/-- The Fibonacci fractions reach the constant")
s=s[:a]+'''/-- The Fibonacci fractions reach the constant `1/√5` in the limit:
`√5 F(n) |F(n) φ - F(n+1)| = 1 - (-1)^n φ^(-2n)`. -/
theorem fib_miss (n : Nat) :
    Quad.root * miss golden (fib (n + 1)) (fib n) = 1 - (alt n : Quad 5) * ((golden - 1) ^ n * (golden - 1) ^ n) := by
  have h1 := (binet n).1
  have h2 := inverse_pow n
  rw [conj_pow] at h1
  unfold miss; rw [fib_error_abs]; grind

/-! ## Pell numbers and `√2` -/

/-- The fractions `1/1, 3/2, 7/5, 17/12, ...` as pairs, starting with `1/0`. -/
def pell : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ((pell n).1 + 2 * (pell n).2, (pell n).1 + (pell n).2)

theorem pell_norm (n : Nat) : (pell n).1 * (pell n).1 - 2 * ((pell n).2 * (pell n).2) = alt n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pell, alt]; grind

theorem pell_large (n : Nat) : 1 ≤ (pell n).1 ∧ (n : Int) ≤ (pell n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pell]; omega

theorem root_two_sq : (Quad.root : Quad 2) * Quad.root = 2 := by decide +kernel

/-- `(q √2 - p)(q √2 + p) = -(-1)^n` for the Pell fractions. -/
theorem pell_error (n : Nat) :
    err Quad.root (pell n).1 (pell n).2 * (((pell n).2 : Quad 2) * Quad.root + ((pell n).1 : Quad 2)) = -(alt n : Quad 2) := by
  have h := congrArg (Int.cast (R := Quad 2)) (pell_norm n)
  have := root_two_sq
  rw [show (2 : Int) * ((pell n).2 * (pell n).2) = (pell n).2 * (pell n).2 + (pell n).2 * (pell n).2 by omega] at h
  simp only [Quad.intCast_sub, Quad.intCast_mul, Quad.intCast_add] at h
  unfold err; grind

theorem alt_double (k : Nat) : alt (2 * k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp only [alt]; omega

/-- Every second Pell fraction comes closer to `√2` than `1/(2√2)`, relative to `1/q²`. -/
theorem pell_miss (k : Nat) (hk : 0 < k) :
    2 * Quad.root * miss Quad.root (pell (2 * k)).1 (pell (2 * k)).2 < 1 := by
  have h1 := pell_error (2 * k)
  have h2 := pell_large (2 * k)
  rw [alt_double, show (((1 : Int) : Quad 2)) = 1 from rfl] at h1
  have hp : (0 : Quad 2) < ((pell (2 * k)).1 : Quad 2) := intCast_pos (by omega)
  have hq : (0 : Quad 2) < ((pell (2 * k)).2 : Quad 2) := intCast_pos (by omega)
  unfold miss
  unfold err at *
  generalize ((pell (2 * k)).1 : Quad 2) = p at *
  generalize ((pell (2 * k)).2 : Quad 2) = q at *
  have h3 := Quad.mul_pos hq (Quad.root_pos (d := 2))
  have h4 : q * Quad.root - p < 0 := by
    rcases Classical.em (q * Quad.root - p < 0) with h | h
    · exact h
    · have := Quad.mul_nonneg (x := q * Quad.root - p) (y := q * Quad.root + p) (by grind) (by grind); grind
  have h5 : Quad.abs (q * Quad.root - p) = p - q * Quad.root := by unfold Quad.abs; grind
  have h6 := Quad.mul_pos (x := p - q * Quad.root) (y := p - q * Quad.root) (by grind) (by grind)
  rw [h5]; grind

theorem root_two_conj_error (p q : Int) (hq : 0 < q) :
    1 ≤ Quad.abs (err Quad.root p q) * (Quad.abs (err Quad.root p q) + (q : Quad 2) * (2 * Quad.root)) := by
  have h0 := intCast_pos (d := 2) hq
  have h1 : p * p - 2 * (q * q) ≠ 0 := fun h => by
    have h1 : ((p * p : Int) : Rat) = ((2 * (q * q) : Int) : Rat) := Rat.intCast_inj.mpr (by omega)
    simp only [Rat.intCast_mul] at h1
    have := Rat.intCast_eq_zero_iff.mp (Nonsquare.no_root (d := 2) (p : Rat) (q : Rat) h1)
    omega
  have h2 := one_le_abs (d := 2) h1
  have h3 : ((p * p - 2 * (q * q) : Int) : Quad 2) =
      err Quad.root p q * (err Quad.root p q - (q : Quad 2) * (2 * Quad.root)) * -1 * -1 := by
    have := root_two_sq
    rw [show 2 * (q * q) = q * q + q * q by omega]
    simp only [err, Quad.intCast_add, Quad.intCast_sub, Quad.intCast_mul]; grind
  sorry

end PackingGyroFab
'''
open(p,'w').write(s)
p='PackingGyroFab/Basic.lean'
s=open(p).read()
s=s.replace('''/-! Division, so''','''theorem pow_pos [Nonsquare d] {x : Quad d} (h : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact mul_pos ih h

/-! Division, so''',1)
open(p,'w').write(s)
