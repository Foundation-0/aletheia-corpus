p='PackingGyroFab/Bearing.lean'
s=open(p).read()
s=s.replace('''        (2 * S / (S - c) - 1) + (2 * S / (S - c') - 1) - 2 * (k / (S - c)) * (k' / (S - c')) := by grind
    rw [this]; grind
''','''        (2 * S / (S - c) - 1) + (2 * S / (S - c') - 1) - 2 * (k / (S - c)) * (k' / (S - c')) := by grind
    rw [this]
    have a1 : (2 * S / (S - c) - 1) + (2 * S / (S - c') - 1) - 2 * (k / (S - c)) * (k' / (S - c')) =
        (2 * S * (S - c') + 2 * S * (S - c) - 2 * ((S - c) * (S - c')) - 2 * (k * k')) * (1 / (S - c) * (1 / (S - c'))) := by
      grind
    have a2 : 2 * S * (S - c') + 2 * S * (S - c) - 2 * ((S - c) * (S - c')) - 2 * (k * k') = 2 * S * (S - g) := by grind
    have a3 : 2 * S / (S - c) * (2 * S / (S - c')) = 4 * S * S * (1 / (S - c) * (1 / (S - c'))) := by grind
    rw [a1, a2, a3]; grind
''')
s=s.replace('''            have h8 := (range q' hq').2
''','''            obtain ⟨h8', h8⟩ := range q' hq'
''')
s=s.replace('''              have := OrderedRing.mul_pos (a := (m + t) / (1 - m * t) - s') (by grind) p1; grind
''','''              have e1 : (m + t) / (1 - m * t) * (1 - m * t) = m + t := by grind
              have e2 := OrderedRing.mul_pos (a := (m + t) / (1 - m * t) - s') (b := 1 - m * t) (by grind) p1
              rw [← e1]; grind
''')
s=s.replace("(b := 1 + s' * t) (by grind) (by have := (range q' hq').1; grind)","(b := 1 + s' * t) (by grind) (by grind)")
s=s.replace('''    4 * (R * R) * (area2 p q s * area2 p q s) = dist2 p q * dist2 q s * dist2 s p := by
  sorry
''','''    4 * (R * R) * (area2 p q s * area2 p q s) = dist2 p q * dist2 q s * dist2 s p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := q
  obtain ⟨z, w⟩ := s
  simp only [dist2, area2] at *
  have e1 : (a - x) * (a - x) + (b - y) * (b - y) = 2 * (R * R - (a * x + b * y)) := by grind
  have e2 : (x - z) * (x - z) + (y - w) * (y - w) = 2 * (R * R - (x * z + y * w)) := by grind
  have e3 : (z - a) * (z - a) + (w - b) * (w - b) = 2 * (R * R - (z * a + w * b)) := by grind
  have e4 : (x - a) * (w - b) - (y - b) * (z - a) = (a * y - b * x) + (x * w - y * z) + (z * b - w * a) := by grind
  -- inner products `A, B, C` and cross products `X, Y, Z` of the three points
  have x1 : (a * y - b * x) * (a * y - b * x) = R * R * (R * R) - (a * x + b * y) * (a * x + b * y) := by
    have : R * R * (R * R) = (a * a + b * b) * (x * x + y * y) := by rw [hp, hq]
    rw [this]; grind
  have x2 : (x * w - y * z) * (x * w - y * z) = R * R * (R * R) - (x * z + y * w) * (x * z + y * w) := by
    have : R * R * (R * R) = (x * x + y * y) * (z * z + w * w) := by rw [hq, hs]
    rw [this]; grind
  have x3 : (z * b - w * a) * (z * b - w * a) = R * R * (R * R) - (z * a + w * b) * (z * a + w * b) := by
    have : R * R * (R * R) = (z * z + w * w) * (a * a + b * b) := by rw [hs, hp]
    rw [this]; grind
  have y1 : (a * y - b * x) * (x * w - y * z) = (a * x + b * y) * (x * z + y * w) - (z * a + w * b) * (R * R) := by
    rw [← hq]; grind
  have y2 : (x * w - y * z) * (z * b - w * a) = (x * z + y * w) * (z * a + w * b) - (a * x + b * y) * (R * R) := by
    rw [← hs]; grind
  have y3 : (z * b - w * a) * (a * y - b * x) = (z * a + w * b) * (a * x + b * y) - (x * z + y * w) * (R * R) := by
    rw [← hp]; grind
  -- three vectors of a plane are dependent
  have dep : R * R * ((a * y - b * x) * (x * w - y * z)) * 1 =
      R * R * ((a * x + b * y) * (x * z + y * w)) - R * R * (R * R) * (z * a + w * b) := by rw [y1]; grind
  have gram : (a * y - b * x) * (a * y - b * x) * ((x * w - y * z) * (x * w - y * z)) =
      ((a * x + b * y) * (x * z + y * w) - (z * a + w * b) * (R * R)) * ((a * x + b * y) * (x * z + y * w) - (z * a + w * b) * (R * R)) := by
    rw [← y1]; grind
  rw [x1, x2] at gram
  sorry
''')
s=s.replace('''theorem sagitta_halving {R s s' : K} (hs : 0 < s)''','''theorem sagitta_halving {R s s' : K} (hR0 : 0 < R) (hs : 0 < s)''')
a=s.index("    (h : s' * (2 * R - s') = R * s / 2) :"); b=s.index("/-- No number of halvings")
s=s[:a]+'''    (h : s' * (2 * R - s') = R * s / 2) : s / 4 < s' ∧ s' ≤ s / 2 := by
  have h1 := OrderedRing.mul_pos hR0 hs
  have h2 : s' ≠ 0 := by intro e; rw [e] at h; grind
  have h3 := self_mul_pos h2
  constructor
  · rcases Classical.em (s / 4 < s') with h4 | h4
    · exact h4
    · have := OrderedRing.mul_nonneg (a := s / 4 - s') (b := R) (by grind) (Std.le_of_lt hR0); grind
  · rcases Classical.em (s' ≤ s / 2) with h4 | h4
    · exact h4
    · have := OrderedRing.mul_pos (a := s' - s / 2) (b := R) (by grind) hR0
      have := OrderedRing.mul_nonneg (a := s') (b := R - s') hs' (by grind); grind

'''+s[b:]
s=s.replace('''0 < s k ∧ s 0 ≤ 4 ^ k * s k := by
  sorry
''','''0 < s k ∧ s 0 ≤ 4 ^ k * s k := by
  induction k with
  | zero => exact ⟨h0, by rw [Semiring.pow_zero]; grind⟩
  | succ k ih =>
    obtain ⟨h2, h3⟩ := ih
    have h4 := (sagitta_halving hR h2 (h1 (k + 1)).1 (h1 (k + 1)).2 (h k)).1
    have h5 : (0 : K) < 4 ^ k := OrderedRing.pos_pow_of_pos k (by grind)
    have h6 := OrderedRing.mul_pos h5 (b := 4 * s (k + 1) - s k) (by grind)
    exact ⟨by grind, by rw [Semiring.pow_succ]; grind⟩
''')
s=s.replace("/-- On an edge the curvature is zero. -/\n","omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in\n/-- On an edge the curvature is zero. -/\n")
open(p,'w').write(s)
