p='PackingGyroFab/Flip.lean'
s=open(p).read()
s=s.replace('''theorem bell_slope (u : K)''','''/-- Clears three denominators at once. -/
theorem clear_three {A B s r p q D E h n N : K} (h1 : A * E = p) (h2 : B * D = q) (h3 : s * (D * D) = n)
    (h4 : r * (E * (D * D)) = N) (hD : D ≠ 0) (hE : E ≠ 0)
    (h5 : p * (D * D) - q * (D * E) - h * n * E = N * (h * h)) : A - B - h * s = r * (h * h) := by
  have e : (A - B - h * s) * (E * (D * D)) = r * (h * h) * (E * (D * D)) := by
    have : (A - B - h * s) * (E * (D * D)) = A * E * (D * D) - B * D * (D * E) - h * (s * (D * D)) * E := by grind
    rw [this, h1, h2, h3, h5, ← h4]; grind
  have hne : E * (D * D) ≠ 0 := by grind
  grind

theorem bell_slope (u : K)''',1)
s=s.replace("    unfold bell; grind\n  have hh","    refine clear_three (p := 2 * (u + h)) (q := 2 * u) (n := 2 * (1 - u * u)) (D := 1 + u * u) (E := 1 + (u + h) * (u + h)) (N := 2 * (u * u * u) - 6 * u - 2 * h * (1 - u * u))\n      (by unfold bell; grind) (by unfold bell; grind) (by grind) (by grind) n0 n1 (by grind)\n  have hh")
s=s.replace("    unfold tilt; grind\n  have hh","    refine clear_three (p := (u + h) * (u + h) - 1) (q := u * u - 1) (n := 4 * u) (D := 1 + u * u) (E := 1 + (u + h) * (u + h)) (N := 2 - 6 * (u * u) - 4 * u * h)\n      (by unfold tilt; grind) (by unfold tilt; grind) (by grind) (by grind) n0 n1 (by grind)\n  have hh")
a=s.index("    have q1 := OrderedRing.mul_pos (OrderedRing.mul_pos hll u0) (b := 1 - u) (by grind)"); b=s.index("  have inv : tilt (1 / u) = -tilt u")
s=s[:a]+'''    have e2 : 2 * (l * l) * (1 + tilt u) * (1 + u * u) = d * u - d * (u * u) := by
      have : 2 * (l * l) * (1 + tilt u) * (1 + u * u) = 2 * (l * l) * ((1 + tilt u) * (1 + u * u)) := by grind
      rw [this, e]; grind
    have q1 := OrderedRing.mul_pos hd (b := 1 - u) (by grind)
    have q2 := OrderedRing.mul_pos hd huu
    rcases Classical.em (2 * (l * l) * (1 + tilt u) < d) with h | h
    · exact h
    · have q3 := OrderedRing.mul_nonneg (a := 2 * (l * l) * (1 + tilt u) - d) (b := 1 + u * u) (by grind) (by grind)
      have q4 : (2 * (l * l) * (1 + tilt u) - d) * (1 + u * u) = d * u - d * (u * u) - d * (1 + u * u) := by
        rw [← e2]; grind
      rw [q4] at q3; grind
'''+s[b:]
om="omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in\n"
s=s.replace("/-- The distance from the axis neither",om+"/-- The distance from the axis neither",1)
s=s.replace("/-- Spin about any principal axis stays",om+"/-- Spin about any principal axis stays",1)
s=s.replace("/-- Every body with ordered moments has a flip","omit [Std.LawfulOrderLT K] in\n/-- Every body with ordered moments has a flip",1)
s=s.replace('''¬ Realizes l ⟨1, 2, 4⟩ := fun h =>
  absurd (moments_triangle h).1 (by decide +kernel)''','''¬ Realizes l (⟨1, 2, 4⟩ : Body Rat) := fun h => by
  have h1 := (moments_triangle h).1
  exact absurd h1 (by decide +kernel)''')
a=s.index("  sorry\n")
s=s[:a]+'''  have hn := Quad.natCast_nonneg n
  have p0 : (0 : Rat) < 2 * n + 4 := by grind
  have range : ∀ n : Nat, (0 : Rat) < 2 * n + 4 := fun n => by have := Quad.natCast_nonneg n; grind
  have t1 : ∀ n : Nat, (1/2 : Rat) < 1/2 + 1 / (2 * n + 4) ∧ (1/2 : Rat) + 1 / (2 * n + 4) < 1 := fun n => by
    have h1 := range n
    have h2 : (0 : Rat) < 1 / (2 * n + 4) := (Rat.lt_div_iff h1).mpr (by grind)
    have h3 : (1 : Rat) / (2 * n + 4) < 1/2 := (Rat.div_lt_iff h1).mpr (by have := Quad.natCast_nonneg n; grind)
    grind
  have t2 : (1/2 : Rat) + 1 / (2 * (n + 1 : Nat) + 4) < 1/2 + 1 / (2 * n + 4) := by
    have h1 : (1 : Rat) / (2 * (n + 1 : Nat) + 4) < 1 / (2 * n + 4) := by
      refine (Rat.lt_div_iff p0).mpr ?_
      rw [show (1 : Rat) / (2 * (n + 1 : Nat) + 4) * (2 * n + 4) = (2 * n + 4) / (2 * (n + 1 : Nat) + 4) by grind]
      exact (Rat.div_lt_iff (range (n + 1))).mpr (by rw [Rat.natCast_add]; grind)
    grind
  have mono : ∀ x y : Rat, 1/2 < x → x < y → y < 1 → 4/5 < bell x ∧ bell x < bell y := by
    intro x y h1 h2 h3
    have hx : (0 : Rat) < 1 + x * x := by have := sq_nonneg x; grind
    have hy : (0 : Rat) < 1 + y * y := by have := sq_nonneg y; grind
    unfold bell
    constructor
    · refine (Rat.lt_div_iff hx).mpr ?_
      have := Rat.mul_pos (a := 2 * x - 1) (b := 2 - x) (by grind) (by grind); grind
    · refine (Rat.lt_div_iff hy).mpr ?_
      rw [show 2 * x / (1 + x * x) * (1 + y * y) = 2 * x * (1 + y * y) / (1 + x * x) by grind]
      refine (Rat.div_lt_iff hx).mpr ?_
      have h4 : x * y < 1 := by have := Rat.mul_pos (a := x) (b := 1 - y) (by grind) (by grind); grind
      have := Rat.mul_pos (a := y - x) (b := 1 - x * y) (by grind) (by grind); grind
  have energy : ∀ n, plate.major (slowLoss n) = 3/40 * (bell (1/2 + 1 / (2 * (n : Rat) + 4)) * bell (1/2 + 1 / (2 * n + 4))) := by
    intro n
    rw [major_eq, show plate.beta = 3/40 by decide +kernel]; simp only [slowLoss]; grind
  have level : ∀ n, momentum (slowLoss n) = 1 := by
    intro n
    have := bell_tilt ((1/2 : Rat) + 1 / (2 * n + 4))
    simp only [slowLoss, momentum, Vec3.dot]; grind
  obtain ⟨g1, g2⟩ := mono _ _ (t1 (n + 1)).1 t2 (t1 n).2
  have g3 := (mono _ _ (t1 n).1 (t1 n).2 (by decide +kernel : (0 : Rat) < 1) |>.elim fun a _ => a)
  sorry

end PackingGyroFab
'''
open(p,'w').write(s)
