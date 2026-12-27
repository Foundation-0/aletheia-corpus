p='PackingGyroFab/Golden.lean'
s=open(p).read()
a=s.index("/-! ## `φ` as a number"); 
head,tail=s[:a],s[a:]
import re
tail=re.sub(r'(?<!ZPhi\.)\bphi\b(?!_)','golden',tail)
tail=tail.replace("phi_sq","golden_sq").replace("phi_bounds","golden_bounds")
s=head+tail
s=s.replace('''    show ((-i : Int) : ZPhi) * x = -((i : ZPhi) * x)
    ext <;> simp
''','''    show ((-i : Int) : ZPhi) * x = -((i : ZPhi) * x)
    ext <;> simp <;> grind
''')
s=s.replace("x.conj.conj = x := by ext <;> simp [conj]","x.conj.conj = x := by ext <;> simp [conj] <;> omega")
s=s.replace("    exact Int.isUnit_iff.mp ⟨⟨x.norm, y.norm, h1.symm, by rw [Int.mul_comm]; exact h1.symm⟩, rfl⟩",'''    have h2 : x.norm.natAbs * y.norm.natAbs = 1 := by rw [← Int.natAbs_mul, ← h1]; rfl
    have h3 := Nat.eq_one_of_mul_eq_one_right h2
    omega''')
s=s.replace("    · simp [ZPhi.phi, ZPhi.conj, fib_succ]; omega\n    · simp [ZPhi.phi, ZPhi.conj, fib_succ]\n","    · simp [ZPhi.phi, ZPhi.conj, fib_succ]; omega\n    · simp [ZPhi.phi, ZPhi.conj]; omega\n")
a=s.index("theorem golden_conj_error")
s=s[:a]+'''theorem abs_sub_le {d : Nat} [Nonsquare d] {x y : Quad d} (hy : 0 ≤ y) : Quad.abs (x - y) ≤ Quad.abs x + y := by
  unfold Quad.abs; grind

theorem intCast_pos {d : Nat} {q : Int} (hq : 0 < q) : (0 : Quad d) < q := (Quad.intCast_lt (a := 0)).mpr hq

theorem golden_conj_error (p q : Int) (hq : 0 < q) :
    1 ≤ Quad.abs (q * golden - p) * (Quad.abs (q * golden - p) + q * Quad.root) := by
  have h0 := intCast_pos (d := 5) hq
  have h1 : (⟨p, -q⟩ : ZPhi).norm ≠ 0 := fun h => by
    have := congrArg ZPhi.b (ZPhi.norm_eq_zero h); simp at this; omega
  have h2 := one_le_abs (d := 5) h1
  have h3 : (((⟨p, -q⟩ : ZPhi).norm : Int) : Quad 5) = (q * golden - p) * (q * golden - p - q * Quad.root) := by
    have := golden_sq
    simp only [ZPhi.norm, Quad.intCast_add, Quad.intCast_sub, Quad.intCast_mul, Quad.intCast_neg, root_five]; grind
  rw [h3, Quad.abs_mul] at h2
  have h4 := abs_sub_le (x := q * golden - p) (Quad.mul_nonneg (Std.le_of_lt h0) (Std.le_of_lt Quad.root_pos))
  have h5 := Quad.mul_nonneg (Quad.abs_nonneg (q * golden - p)) (y := _ - _) (Quad.sub_nonneg.mpr h4)
  grind

/-- No fraction comes closer to `φ` than `(2 - φ)/q²`, about `0.382/q²`. -/
theorem golden_floor (p q : Int) (hq : 0 < q) : 2 - golden ≤ miss golden p q := by
  have h0 := intCast_pos (d := 5) hq
  have h1 : (1 : Quad 5) ≤ q := (Quad.intCast_le (a := 1)).mpr hq
  have h2 := golden_conj_error p q hq
  have he := Quad.abs_nonneg (q * golden - p)
  have hr := Quad.root_pos (d := 5)
  unfold miss
  generalize Quad.abs (q * golden - p) = e at *
  rcases Classical.em (2 - golden ≤ q * e) with h | h
  · exact h
  · -- then `e (e + q √5) < (2 - φ) (2 - φ + √5) = 1`
    have h3 : (2 - golden) * (2 - golden + Quad.root) = 1 := by decide +kernel
    have h4 : 0 ≤ (q - 1) * e := Quad.mul_nonneg (by grind) he
    have h5 : 0 < (2 - golden - q * e) * (2 - golden + Quad.root) := Quad.mul_pos (by grind) (by decide +kernel)
    have h6 : 0 ≤ (q * e) * (2 - golden - q * e) := Quad.mul_nonneg (Quad.mul_nonneg (by grind) he) (by grind)
    have h7 : 0 ≤ ((q - 1) * e) * e := Quad.mul_nonneg h4 he
    have h8 : 0 ≤ (2 - golden) * (2 - golden - q * e) := Quad.mul_nonneg (by decide +kernel) (by grind)
    grind

/-- The floor is reached at `2/1`, so the constant is the best one. -/
theorem golden_floor_sharp : miss golden 2 1 = 2 - golden := by decide +kernel

/-- Below `1/√5` only finitely many fractions are left: `q² (1 - c √5) ≤ c²`. -/
theorem golden_finitely_many {p q : Int} (hq : 0 < q) {c : Quad 5} (h : miss golden p q ≤ c) :
    q * q * (1 - c * Quad.root) ≤ c * c :=
  miss_core (intCast_pos hq) (Quad.abs_nonneg _) (Std.le_of_lt Quad.root_pos) (golden_conj_error p q hq) h

/-- The Fibonacci fractions reach the constant `1/√5` in the limit: `√5 F(n) |F(n) φ - F(n+1)| = 1 - (-1)^n (2 - φ)^n`. -/
theorem fib_miss (n : Nat) :
    Quad.root * miss golden (fib (n + 1)) (fib n) = 1 - alt n * (2 - golden) ^ n := by
  sorry

end PackingGyroFab
'''
open(p,'w').write(s)
