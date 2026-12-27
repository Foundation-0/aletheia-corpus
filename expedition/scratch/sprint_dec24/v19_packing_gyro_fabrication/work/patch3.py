p='PackingGyroFab/Basic.lean'
s=open(p).read()
a=s.index("    have h5 : (b * p) * (b * p) ≤ (a * q) * (a * q) := by")
b=s.index("    have h5 := abs_le (p := b * p) h3 h5")
s=s[:a]+'''    have h5 : (b * p) * (b * p) ≤ (a * q) * (a * q) := by
      rcases Std.lt_trichotomy (d : Rat) 0 with h' | h' | h'
      · grind
      · rw [h'] at h2
        have := sq_eq_zero (a := p) (by have := sq_nonneg p; grind)
        have := sq_nonneg (a * q)
        grind
      · exact le_of_mul_le h' (by grind)
'''+s[b:]
s=s.replace('''      · have : a * a = 0 := by have := sq_nonneg a; grind
        have := sq_eq_zero this
''','''      · rw [h'] at h1
        have := sq_eq_zero (a := a) (by have := sq_nonneg a; grind)
''')
s=s.replace('''    · show ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      exact Rat.natCast_add n 1
    · rfl''','''    · show ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      exact Rat.natCast_add n 1
    · show (0 : Rat) = 0 + 0
      rfl''')
s=s.replace('''  mul_one x := by ext <;> simp <;> grind
''','''  mul_one x := by ext <;> simp <;> grind
  one_mul x := by ext <;> simp <;> grind
  right_distrib x y z := by ext <;> simp <;> grind
  mul_zero x := by ext <;> simp <;> grind
''')
s=s.replace("show (0 : Quad d).norm = 0 from by simp [norm]","show (0 : Quad d).norm = 0 from norm_zero")
s=s.replace('''theorem ofRat_add''','''theorem norm_zero : (0 : Quad d).norm = 0 := by simp only [norm, re_zero, im_zero]; grind

theorem ofRat_add''',1)
s=s.replace("refine ⟨Or.inl ⟨by simp, by simp⟩, ?_⟩","refine ⟨zero_le.mpr (Or.inl ⟨by simp only [re_one]; decide, by simp only [im_one]; decide⟩), ?_⟩")
s=s.replace("rw [zero_le]; exact Or.inl ⟨by simp, by simp⟩","rw [zero_le]; exact Or.inl ⟨by simp only [re_root]; decide, by simp only [im_root]; decide⟩")
s=s.replace("  · rw [norm_eq_zero h]; ext <;> simp [inv, norm]","  · rw [norm_eq_zero h]; ext <;> simp only [inv, norm, re_zero, im_zero] <;> grind")
s=s.replace("show inv 0 = 0; ext <;> simp [inv]","show inv 0 = 0; ext <;> simp only [inv, norm, re_zero, im_zero] <;> grind")
s=s.replace("        ext <;> simp [inv, norm]","        ext <;> simp only [inv, norm] <;> grind")
s=s.replace('''  rw [re_ofNat]''','')
s=s.replace('''  have h1 := Rat.num_div_den a
''','''  have h1 : (a.num : Rat) / (a.den : Int) = a := by rw [← Rat.divInt_eq_div, Rat.num_divInt_den]
  rw [Rat.intCast_natCast] at h1
''')
s=s.replace('''theorem abs_mul [Nonsquare d] (x y : Quad d) : abs (x * y) = abs x * abs y := by
  have h1 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have h2 := abs_nonneg (x * y)
  rcases abs_eq x with h | h <;> rcases abs_eq y with h' | h' <;> rcases abs_eq (x * y) with h'' | h'' <;>
    rw [h, h', h''] at * <;> grind''','''theorem abs_mul [Nonsquare d] (x y : Quad d) : abs (x * y) = abs x * abs y := by
  have h1 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have h2 := abs_nonneg (x * y)
  generalize abs (x * y) = u at *
  sorry''')
open(p,'w').write(s)
