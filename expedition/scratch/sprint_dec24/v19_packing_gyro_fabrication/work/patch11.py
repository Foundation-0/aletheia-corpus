p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace('''  generalize Quad.abs (err golden p q) = e at *
  rcases Classical.em (2 - golden ≤ (q : Quad 5) * e) with h | h''','''  generalize Quad.abs (err golden p q) = e at *
  generalize (q : Quad 5) = q at *
  rcases Classical.em (2 - golden ≤ q * e) with h | h''')
a=s.index("theorem root_two_sq")
head,t=s[:a],s[a:]
t=t.replace("theorem root_two_sq : (Quad.root : Quad 2) * Quad.root = 2 := by decide +kernel",'''/-- `√2`. -/
def rootTwo : Quad 2 := Quad.root

theorem root_two_sq : rootTwo * rootTwo = 2 := by decide +kernel
theorem root_two_pos : 0 < rootTwo := by decide +kernel''',1)
i=t.index("/-- `(q √2")
t=t[:i]+t[i:].replace("Quad.root_pos (d := 2)","root_two_pos").replace("Quad.root","rootTwo")
j=t.index("  sorry\n")
t=t[:j]+'''  rw [h3] at h2
  have h4 : Quad.abs (err rootTwo p q * (err rootTwo p q - (q : Quad 2) * (2 * rootTwo)) * -1 * -1) =
      Quad.abs (err rootTwo p q) * Quad.abs (err rootTwo p q - (q : Quad 2) * (2 * rootTwo)) := by
    rw [← Quad.abs_mul]; congr 1; grind
  rw [h4] at h2
  have hr : 0 ≤ (q : Quad 2) * (2 * rootTwo) := Quad.mul_nonneg (Std.le_of_lt h0) (by decide +kernel)
  have h5 := Quad.mul_nonneg (Quad.abs_nonneg (err rootTwo p q)) (Quad.sub_nonneg.mpr (abs_sub_le (x := err rootTwo p q) hr))
  grind

/-- Below `1/(2√2)` only finitely many fractions are left for `√2`. -/
theorem root_two_finitely_many {p q : Int} (hq : 0 < q) {c : Quad 2} (h : miss rootTwo p q ≤ c) :
    (q : Quad 2) * (q : Quad 2) * (1 - c * (2 * rootTwo)) ≤ c * c :=
  miss_core (intCast_pos hq) (Quad.abs_nonneg _) (by decide +kernel) (root_two_conj_error p q hq) h

/-- The two limit constants are `1/√5` and `1/(2√2)`. Any fraction `c` between them separates the numbers: `√2` has
arbitrarily late fractions within `c/q²`, while for `φ` the inequality `q² (1 - 5c²) ≤ 2c²` leaves finitely many. -/
theorem golden_versus_root_two {c : Rat} (hc : 0 < c) (h1 : 1 ≤ 8 * (c * c)) :
    (∀ m : Nat, ∃ p q : Int, (m : Int) < q ∧ miss rootTwo p q < Quad.ofRat c) ∧
    (5 * (c * c) < 1 → ∀ p q : Int, 0 < q → miss golden p q ≤ Quad.ofRat c →
      (q : Rat) * q * (1 - 5 * (c * c)) ≤ 2 * (c * c)) := by
  constructor
  · intro m
    have h2 := pell_large (2 * (m + 1))
    refine ⟨_, _, ?_, ?_⟩
    · exact (pell (2 * (m + 1))).1
    · exact (pell (2 * (m + 1))).2
    · omega
    · have h3 := pell_miss (m + 1) (by omega)
      have hc' : (0 : Quad 2) < Quad.ofRat c := Quad.ofRat_lt.mpr hc
      -- `(2 √2 c)² = 8 c² ≥ 1`
      have h4 : 1 ≤ 2 * rootTwo * Quad.ofRat c := by
        rcases Classical.em (1 ≤ 2 * rootTwo * Quad.ofRat c) with h | h
        · exact h
        · have h5 : (1 : Quad 2) ≤ 8 * (Quad.ofRat c * Quad.ofRat c) := by
            have := (Quad.ofRat_le (d := 2)).mpr h1
            rw [Quad.ofRat_mul, Quad.ofRat_mul] at this; exact this
          have h6 := Quad.mul_pos (by decide +kernel : 0 < 2 * rootTwo) hc'
          have h7 := Quad.mul_pos (x := 1 - 2 * rootTwo * Quad.ofRat c) (y := 1 + 2 * rootTwo * Quad.ofRat c)
            (by grind) (by grind)
          have := root_two_sq
          grind
      rcases Classical.em (miss rootTwo (pell (2 * (m + 1))).1 (pell (2 * (m + 1))).2 < Quad.ofRat c) with h | h
      · exact h
      · have := Quad.mul_nonneg (x := 2 * rootTwo) (by decide +kernel) (Quad.sub_nonneg.mpr (Std.not_lt.mp h))
        grind
  · intro h2 p q hq h
    have h3 := golden_finitely_many hq h
    have hc' : (0 : Quad 5) < Quad.ofRat c := Quad.ofRat_lt.mpr hc
    have hr : (Quad.root : Quad 5) * Quad.root = 5 := by decide +kernel
    have h4 : Quad.ofRat c * Quad.root < 1 := by
      rcases Classical.em (Quad.ofRat c * Quad.root < 1) with h | h
      · exact h
      · have h5 : 5 * (Quad.ofRat c * Quad.ofRat c) < (1 : Quad 5) := by
          have := (Quad.ofRat_lt (d := 5)).mpr h2
          rw [Quad.ofRat_mul, Quad.ofRat_mul] at this; exact this
        have h6 := Quad.mul_nonneg (x := Quad.ofRat c * Quad.root - 1) (y := Quad.ofRat c * Quad.root + 1)
          (by grind) (by have := Quad.mul_pos hc' (Quad.root_pos (d := 5)); grind)
        grind
    have h5 := Quad.mul_pos hc' (Quad.root_pos (d := 5))
    have h6 := Quad.mul_nonneg (Quad.sub_nonneg.mpr h3) (y := 1 + Quad.ofRat c * Quad.root) (by grind)
    have h7 := Quad.mul_nonneg (Quad.mul_nonneg (Std.le_of_lt hc') (Std.le_of_lt hc'))
      (y := 1 - Quad.ofRat c * Quad.root) (by grind)
    have h8 : (q : Quad 5) * q * (1 - 5 * (Quad.ofRat c * Quad.ofRat c)) ≤ 2 * (Quad.ofRat c * Quad.ofRat c) := by grind
    apply (Quad.ofRat_le (d := 5)).mp
    have e : (Quad.ofRat ((q : Rat) * q * (1 - 5 * (c * c))) : Quad 5) =
        (q : Quad 5) * q * (1 - 5 * (Quad.ofRat c * Quad.ofRat c)) := by ext <;> simp <;> grind
    have e' : (Quad.ofRat (2 * (c * c)) : Quad 5) = 2 * (Quad.ofRat c * Quad.ofRat c) := by
      rw [Quad.ofRat_mul, Quad.ofRat_mul]; rfl
    rw [e, e']; exact h8

/-- A fraction has no floor at all: `a/b` is hit exactly at `q = b`. -/
theorem fraction_has_no_floor {d : Nat} [Nonsquare d] (a b : Int) (hb : 0 < b) :
    miss (Quad.ofRat (a / b) : Quad d) a b = 0 := by
  have h1 : (b : Rat) ≠ 0 := fun h => by have := Rat.intCast_eq_zero_iff.mp h; omega
  have h2 : err (Quad.ofRat (a / b) : Quad d) a b = 0 := by
    unfold err; ext <;> simp <;> grind
  unfold miss; rw [h2, Quad.abs_of_nonneg (Std.le_refl _)]; grind

end PackingGyroFab
'''
s=head+t
open(p,'w').write(s)
