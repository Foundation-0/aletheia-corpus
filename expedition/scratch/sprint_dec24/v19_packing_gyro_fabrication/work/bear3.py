p='PackingGyroFab/Bearing.lean'
s=open(p).read()
a=s.index("  -- three vectors of a plane are dependent"); b=s.index("omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in\n/-- On an edge the curvature")
s=s[:a]+'''  -- three vectors of a plane are dependent, so their Gram determinant is zero
  have gram : R * R * (R * R) * (R * R) + 2 * ((a * x + b * y) * (x * z + y * w) * (z * a + w * b)) -
      R * R * ((x * z + y * w) * (x * z + y * w)) - R * R * ((z * a + w * b) * (z * a + w * b)) -
      R * R * ((a * x + b * y) * (a * x + b * y)) = 0 := by
    have : (a * a + b * b) * (x * x + y * y) * (z * z + w * w) + 2 * ((a * x + b * y) * (x * z + y * w) * (z * a + w * b)) -
      (a * a + b * b) * ((x * z + y * w) * (x * z + y * w)) - (x * x + y * y) * ((z * a + w * b) * (z * a + w * b)) -
      (z * z + w * w) * ((a * x + b * y) * (a * x + b * y)) = 0 := by grind
    rwa [hp, hq, hs] at this
  have sq : ∀ X Y Z : K, (X + Y + Z) * (X + Y + Z) = X * X + Y * Y + Z * Z + 2 * (X * Y) + 2 * (Y * Z) + 2 * (Z * X) := by
    intro X Y Z; grind
  rw [e1, e2, e3, e4, sq, x1, x2, x3, y1, y2, y3]
  generalize a * x + b * y = A at *
  generalize x * z + y * w = B at *
  generalize z * a + w * b = C at *
  generalize R * R = S at *
  grind

'''+s[b:]
s=s.replace('''    have h5 : (0 : K) < 4 ^ k := OrderedRing.pos_pow_of_pos k (by grind)
''','''    have h5 : (0 : K) < 4 ^ k := by
      clear h2 h3 h4
      induction k with
      | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
      | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih (by have := OrderedRing.zero_lt_one (R := K); grind)
''')
open(p,'w').write(s)
