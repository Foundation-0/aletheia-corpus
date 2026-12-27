p='PackingGyroFab/Golden.lean'
s=open(p).read()
a=s.index("  · intro h2 p q hq h\n"); b=s.index("/-- A fraction has no floor at all")
s=s[:a]+'''  · intro h2 p q hq h
    have h3 := golden_finitely_many hq h
    have h4 := golden_bound (Quad.ofRat_lt.mpr hc) (by
      have := (Quad.ofRat_lt (d := 5)).mpr h2
      rw [Quad.ofRat_mul, Quad.ofRat_mul] at this; exact this) h3
    apply (Quad.ofRat_le (d := 5)).mp
    have e : (Quad.ofRat ((q : Rat) * q * (1 - 5 * (c * c))) : Quad 5) =
        (q : Quad 5) * (q : Quad 5) * (1 - 5 * (Quad.ofRat c * Quad.ofRat c)) := by
      rw [Quad.ofRat_mul, Quad.ofRat_mul, show Quad.ofRat (1 - 5 * (c * c)) = 1 - 5 * (Quad.ofRat c * Quad.ofRat c : Quad 5) by
        rw [← Quad.ofRat_mul]; ext
        · rfl
        · show (0 : Rat) = 0 - (5 * 0 + 0 * (c * c)); grind]; rfl
    have e' : (Quad.ofRat (2 * (c * c)) : Quad 5) = 2 * (Quad.ofRat c * Quad.ofRat c) := by
      rw [Quad.ofRat_mul, Quad.ofRat_mul]; rfl
    rw [e, e']; exact h4

'''+s[b:]
s=s.replace('''/-- The two limit constants are''','''theorem golden_bound {q c : Quad 5} (hc : 0 < c) (h : 5 * (c * c) < 1) (h3 : q * q * (1 - c * Quad.root) ≤ c * c) :
    q * q * (1 - 5 * (c * c)) ≤ 2 * (c * c) := by
  have hr : (Quad.root : Quad 5) * Quad.root = 5 := by decide +kernel
  have h5 := Quad.mul_pos hc (Quad.root_pos (d := 5))
  have h4 : c * Quad.root < 1 := by
    rcases Classical.em (c * Quad.root < 1) with h | h
    · exact h
    · have h6 := Quad.mul_nonneg (x := c * Quad.root - 1) (y := c * Quad.root + 1) (by grind) (by grind)
      have h7 : (c * Quad.root - 1) * (c * Quad.root + 1) = 5 * (c * c) - 1 := by grind
      grind
  have h6 := Quad.mul_nonneg (Quad.sub_nonneg.mpr h3) (y := 1 + c * Quad.root) (by grind)
  have h7 := Quad.mul_nonneg (Quad.mul_nonneg (Std.le_of_lt hc) (Std.le_of_lt hc)) (y := 1 - c * Quad.root) (by grind)
  have h8 : (c * c - q * q * (1 - c * Quad.root)) * (1 + c * Quad.root) =
      c * c * (1 + c * Quad.root) - q * q * (1 - 5 * (c * c)) := by grind
  rw [h8] at h6; grind

/-- The two limit constants are''',1)
open(p,'w').write(s)
