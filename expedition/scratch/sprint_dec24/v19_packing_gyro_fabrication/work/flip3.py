p='PackingGyroFab/Flip.lean'
s=open(p).read()
s=s.replace('''/-- Clears three denominators at once. -/''','''theorem quotient_cancel {x y : K} (h : y ≠ 0) : x / y * y = x := by grind

/-- Clears three denominators at once. -/''',1)
s=s.replace("(by unfold bell; grind) (by unfold bell; grind) (by grind) (by grind) n0 n1 (by grind)","(quotient_cancel n1) (quotient_cancel n0) (quotient_cancel (by grind)) (quotient_cancel (by grind)) n0 n1 (by grind)")
s=s.replace("(by unfold tilt; grind) (by unfold tilt; grind) (by grind) (by grind) n0 n1 (by grind)","(quotient_cancel n1) (quotient_cancel n0) (quotient_cancel (by grind)) (quotient_cancel (by grind)) n0 n1 (by grind)")
a=s.index("/-- States of momentum 1 that lose energy")
s=s[:a]+'''/-- The parameters `3/4, 2/3, 5/8, ...`, falling towards `1/2`. -/
def fading (n : Nat) : Rat := 1/2 + 1 / (2 * (n : Rat) + 4)

/-- States of momentum 1 that lose energy at every step. -/
def slowLoss (n : Nat) : Vec3 Rat := ⟨0, bell (fading n), -tilt (fading n)⟩

theorem fading_range (n : Nat) : 1/2 < fading n ∧ fading n < 1 ∧ fading (n + 1) < fading n := by
  have hn := Quad.natCast_nonneg n
  have p0 : (0 : Rat) < 2 * (n : Rat) + 4 := by grind
  have p1 : (0 : Rat) < 2 * ((n : Rat) + 1) + 4 := by grind
  have h2 : (0 : Rat) < 1 / (2 * (n : Rat) + 4) := (Rat.lt_div_iff p0).mpr (by grind)
  have h3 : (1 : Rat) / (2 * (n : Rat) + 4) < 1/2 := (Rat.div_lt_iff p0).mpr (by grind)
  have h4 : (1 : Rat) / (2 * ((n : Rat) + 1) + 4) < 1 / (2 * (n : Rat) + 4) := by
    refine (Rat.lt_div_iff p0).mpr ?_
    rw [show (1 : Rat) / (2 * ((n : Rat) + 1) + 4) * (2 * (n : Rat) + 4) = (2 * (n : Rat) + 4) / (2 * ((n : Rat) + 1) + 4) by grind]
    exact (Rat.div_lt_iff p1).mpr (by grind)
  have h5 : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
  unfold fading
  rw [h5]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem bell_rises {x y : Rat} (h1 : 1/2 < x) (h2 : x < y) (h3 : y < 1) : 4/5 < bell x ∧ bell x < bell y := by
  have hx : (0 : Rat) < 1 + x * x := by have := self_mul_nonneg x; grind
  have hy : (0 : Rat) < 1 + y * y := by have := self_mul_nonneg y; grind
  unfold bell
  constructor
  · refine (Rat.lt_div_iff hx).mpr ?_
    have := Rat.mul_pos (a := 2 * x - 1) (b := 2 - x) (by grind) (by grind); grind
  · refine (Rat.lt_div_iff hy).mpr ?_
    have h5 : 2 * x / (1 + x * x) * (1 + y * y) = 2 * x * (1 + y * y) / (1 + x * x) := by
      simp only [Rat.div_def]; grind
    rw [h5]
    refine (Rat.div_lt_iff hx).mpr ?_
    have h4 : x * y < 1 := by have := Rat.mul_pos (a := x) (b := 1 - y) (by grind) (by grind); grind
    have := Rat.mul_pos (a := y - x) (b := 1 - x * y) (by grind) (by grind); grind

/-- "Losing energy at constant momentum leads to the third axis" fails: here the energy falls at every step, but
`2T - L²/I3` never goes below `6/125`. -/
theorem loss_is_not_enough (n : Nat) : momentum (slowLoss n) = 1 ∧ plate.energy (slowLoss (n + 1)) < plate.energy (slowLoss n) ∧
    6/125 < plate.major (slowLoss n) := by
  have level : ∀ n, momentum (slowLoss n) = 1 := by
    intro n
    have := bell_tilt (fading n)
    simp only [slowLoss, momentum, Vec3.dot]; grind
  have value : ∀ n, plate.major (slowLoss n) = 3/40 * (bell (fading n) * bell (fading n)) := by
    intro n
    rw [major_eq _ (by decide +kernel) (by decide +kernel), show plate.beta = 3/40 by decide +kernel]; simp only [slowLoss]; grind
  have split : ∀ n, plate.energy (slowLoss n) = plate.major (slowLoss n) + 1/8 := by
    intro n
    have h := level n
    simp only [Body.major, h]; simp only [plate]; grind
  obtain ⟨r1, r2, r3⟩ := fading_range n
  obtain ⟨q1, q2, q3⟩ := fading_range (n + 1)
  obtain ⟨g1, g2⟩ := bell_rises q1 r3 r2
  refine ⟨level n, ?_, ?_⟩
  · rw [split, split, value, value]
    have := Rat.mul_pos (a := bell (fading n) - bell (fading (n + 1))) (b := bell (fading n) + bell (fading (n + 1))) (by grind) (by grind)
    grind
  · rw [value]
    have := Rat.mul_pos (a := bell (fading n) - 4/5) (b := bell (fading n) + 4/5) (by grind) (by grind)
    grind

end PackingGyroFab
'''
open(p,'w').write(s)
