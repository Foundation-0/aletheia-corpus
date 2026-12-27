import re
p='PackingGyroFab/Rigid.lean'
s=open(p).read()
s=s.replace('''(b := y - x) (by grind)
  exact ⟨p1, by grind⟩''','''(b := y - x) (by grind)
  have p4 : 1 / y * (1 / x) * (y - x) = 1 / x - 1 / y := by grind
  exact ⟨p1, by grind⟩''')
om="omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in\n"
for t in ["/-- The plain explicit step","/-- The linear system meant above","/-- How far a motion can leave","/-- With friction `L²/I1 - 2T` grows"]:
    s=s.replace(t,om+t,1)
s=s.replace("(hq : 0 ≤ q) (hq1 : q ≤ 1)\n","(hq : 0 ≤ q)\n")
s=s.replace('''/-! ## The middle axis -/''','''/-- Conversely, two states of one level are always joined by one midpoint step of a suitable size, unless the midpoint
does not move. So midpoint steps reach the whole level. -/
theorem level_step {L L' : Vec3 K} (hl : b.Level L L') (hm : momentum (b.euler (mid L L')) ≠ 0) :
    ∃ h, b.Step 0 h L L' := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨((L'.add (L.smul (-1))).dot (b.euler (mid L L'))) / momentum (b.euler (mid L L')), ?_⟩
  unfold Body.Step; rw [field_zero]
  -- the difference `D` is orthogonal to `M` and to `ω`, hence parallel to `M × ω`
  have o1 : (L'.x - L.x) * (mid L L').x + (L'.y - L.y) * (mid L L').y + (L'.z - L.z) * (mid L L').z = 0 := by
    simp only [momentum, Vec3.dot, mid, Vec3.add, Vec3.smul] at *; grind
  have o2 : (L'.x - L.x) * (b.spin (mid L L')).x + (L'.y - L.y) * (b.spin (mid L L')).y +
      (L'.z - L.z) * (b.spin (mid L L')).z = 0 := by
    simp only [Body.energy, Body.spin, Vec3.dot, mid, Vec3.add, Vec3.smul] at *; grind
  simp only [Body.euler, momentum, Vec3.dot, Vec3.cross, Vec3.add, Vec3.smul] at *
  generalize (mid L L') = M at *
  generalize b.spin M = W at *
  have e1 : L'.x - L.x = L'.x + -1 * L.x := by grind
  have e2 : L'.y - L.y = L'.y + -1 * L.y := by grind
  have e3 : L'.z - L.z = L'.z + -1 * L.z := by grind
  rw [e1, e2, e3] at o1 o2
  have back : ∀ i i' : K, i' = i + (i' + -1 * i) := by intro i i'; grind
  have p1 := back L.x L'.x
  have p2 := back L.y L'.y
  have p3 := back L.z L'.z
  generalize L'.x + -1 * L.x = u at *
  generalize L'.y + -1 * L.y = v at *
  generalize L'.z + -1 * L.z = w at *
  have par : ∀ f g k : K, f = M.y * W.z - M.z * W.y → g = M.z * W.x - M.x * W.z → k = M.x * W.y - M.y * W.x →
      v * k = w * g ∧ w * f = u * k ∧ u * g = v * f := by
    intro f g k hf hg hk; subst hf hg hk; exact ⟨by grind, by grind, by grind⟩
  obtain ⟨q1, q2, q3⟩ := par _ _ _ rfl rfl rfl
  generalize M.y * W.z - M.z * W.y = f at *
  generalize M.z * W.x - M.x * W.z = g at *
  generalize M.x * W.y - M.y * W.x = k at *
  ext
  · rw [p1]; have : u = (u * f + v * g + w * k) / (f * f + g * g + k * k) * f := by grind
    simp only; rw [← this]
  · rw [p2]; have : v = (u * f + v * g + w * k) / (f * f + g * g + k * k) * g := by grind
    simp only; rw [← this]
  · rw [p3]; have : w = (u * f + v * g + w * k) / (f * f + g * g + k * k) * k := by grind
    simp only; rw [← this]

/-! ## The middle axis -/''',1)
open(p,'w').write(s)
