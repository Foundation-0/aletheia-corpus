p='PackingGyroFab/Basic.lean'
s=open(p).read()
s=s.replace('''@[simp] theorem re_ofNat (n : Nat) : (OfNat.ofNat n : Quad d).re = (n : Rat) := rfl
@[simp] theorem im_ofNat (n : Nat) : (OfNat.ofNat n : Quad d).im = 0 := rfl
''','''@[simp] theorem re_zero : (0 : Quad d).re = 0 := rfl
@[simp] theorem im_zero : (0 : Quad d).im = 0 := rfl
@[simp] theorem re_one : (1 : Quad d).re = 1 := rfl
@[simp] theorem im_one : (1 : Quad d).im = 0 := rfl
''')
s=s.replace('''  ofNat_succ n := by ext <;> simp <;> grind
''','''  ofNat_succ n := by
    ext
    · show ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      exact Rat.natCast_add n 1
    · rfl
''')
s=s.replace("simp only [re_ofNat, im_ofNat]","simp only [re_zero, im_zero]").replace("    rw [le_def]; simp only [re_zero, im_zero]; decide +revert","    rw [le_def]; simp only [re_zero, im_zero, re_one, im_one]\n    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> grind")
s=s.replace("inv, re_ofNat, im_ofNat]","inv, re_one, im_one]")
s=s.replace("show x.re - ((0 : Nat) : Rat) = x.re by grind","show x.re - 0 = x.re by grind")
s=s.replace("Rat.mul_den_eq_num","rat_mul_den")
s=s.replace('''theorem nonsquare_of_descent''','''theorem rat_mul_den (a : Rat) : a * a.den = a.num := by
  have h1 := Rat.num_div_den a
  have h2 : (a.den : Rat) ≠ 0 := fun h => a.den_nz (Rat.natCast_eq_zero_iff.mp h)
  grind

theorem nonsquare_of_descent''',1)
open(p,'w').write(s)
