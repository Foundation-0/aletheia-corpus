p='PackingGyroFab/Basic.lean'
s=open(p).read()
i=s.index("theorem pos_add {a b p q")
j=s.index("end Quad\n")
new='''theorem pos_add_re {a b p q : Rat} (ha : 0 ≤ a) (h1 : d * (b * b) ≤ a * a) (hp : 0 ≤ p)
    (h2 : d * (q * q) ≤ p * p) : d * ((b + q) * (b + q)) ≤ (a + p) * (a + p) := by
  have hd := natCast_nonneg d
  have h4 := mul_sq_le (Rat.mul_nonneg hd (sq_nonneg b)) (Rat.mul_nonneg hd (sq_nonneg q)) h1 h2
  have h5 := abs_le (p := d * (b * q)) (Rat.mul_nonneg ha hp) (by grind)
  grind

theorem pos_add_im {a b p q : Rat} (hb : 0 ≤ b) (h1 : a * a ≤ d * (b * b)) (hq : 0 ≤ q)
    (h2 : p * p ≤ d * (q * q)) : (a + p) * (a + p) ≤ d * ((b + q) * (b + q)) := by
  have hd := natCast_nonneg d
  have h4 := mul_sq_le (sq_nonneg a) (sq_nonneg p) h1 h2
  have h5 := abs_le (p := a * p) (Rat.mul_nonneg hd (Rat.mul_nonneg hb hq)) (by grind)
  grind

/-- Of `x`, `y` and `-(x + y)` two are governed by the same part, and then their sum is easy. -/
theorem pos_add [Nonsquare d] {a b p q : Rat} (h1 : Pos d a b) (h2 : Pos d p q) : Pos d (a + p) (b + q) := by
  have hx := h1
  have hy := h2
  rcases pos_neg (d := d) (a := a + p) (b := b + q) with hu | hw
  · exact hu
  rw [pos_iff] at h1 h2 hw
  have ex : a + p + -a = p := by grind
  have fin1 : Pos d (-a) (-b) → Pos d (a + p) (b + q) := fun h => by
    obtain ⟨h3, h4⟩ := pos_antisymm hx h
    subst h3 h4; rwa [Rat.zero_add, Rat.zero_add]
  have fin2 : Pos d (-p) (-q) → Pos d (a + p) (b + q) := fun h => by
    obtain ⟨h3, h4⟩ := pos_antisymm hy h
    subst h3 h4; rwa [Rat.add_zero, Rat.add_zero]
  have ea : -(a + p) + p = -a := by grind
  have eb : -(b + q) + q = -b := by grind
  have ep : -(a + p) + a = -p := by grind
  have eq : -(b + q) + b = -q := by grind
  rcases h1 with ⟨ha, h1⟩ | ⟨ha, h1⟩ <;> rcases h2 with ⟨hb, h2⟩ | ⟨hb, h2⟩
  · exact Or.inr (Or.inl ⟨by grind, pos_add_re ha h1 hb h2⟩)
  · rcases hw with ⟨hc, hw⟩ | ⟨hc, hw⟩
    · exact fin2 (Or.inr (Or.inl ⟨by grind, by have := pos_add_re hc hw ha h1; rwa [ep, eq] at this⟩))
    · exact fin1 (Or.inr (Or.inr ⟨by grind, by have := pos_add_im hc hw hb h2; rwa [ea, eb] at this⟩))
  · rcases hw with ⟨hc, hw⟩ | ⟨hc, hw⟩
    · exact fin1 (Or.inr (Or.inl ⟨by grind, by have := pos_add_re hc hw hb h2; rwa [ea, eb] at this⟩))
    · exact fin2 (Or.inr (Or.inr ⟨by grind, by have := pos_add_im hc hw ha h1; rwa [ep, eq] at this⟩))
  · exact Or.inr (Or.inr ⟨by grind, pos_add_im ha h1 hb h2⟩)

instance : Std.LawfulOrderLT (Quad d) := ⟨fun _ _ => Iff.rfl⟩

instance [Nonsquare d] : Std.IsLinearOrder (Quad d) where
  le_refl x := Or.inl ⟨by grind, by grind⟩
  le_trans x y z h1 h2 := by
    have := pos_add h1 h2
    rw [le_def]
    rwa [show y.re - x.re + (z.re - y.re) = z.re - x.re by grind,
      show y.im - x.im + (z.im - y.im) = z.im - x.im by grind] at this
  le_antisymm x y h1 h2 := by
    rw [le_def] at h1 h2
    rw [show x.re - y.re = -(y.re - x.re) by grind, show x.im - y.im = -(y.im - x.im) by grind] at h2
    obtain ⟨h3, h4⟩ := pos_antisymm h1 h2
    ext <;> grind
  le_total x y := by
    rw [le_def, le_def]
    rw [show x.re - y.re = -(y.re - x.re) by grind, show x.im - y.im = -(y.im - x.im) by grind]
    exact pos_neg

theorem zero_le {x : Quad d} : 0 ≤ x ↔ Pos d x.re x.im := by
  rw [le_def]; simp only [re_ofNat, im_ofNat]
  rw [show x.re - ((0 : Nat) : Rat) = x.re by grind, show x.im - 0 = x.im by grind]

instance [Nonsquare d] : Lean.Grind.OrderedAdd (Quad d) where
  add_le_left_iff {x y} z := by
    rw [le_def, le_def]; simp only [re_add, im_add]
    rw [show y.re + z.re - (x.re + z.re) = y.re - x.re by grind, show y.im + z.im - (x.im + z.im) = y.im - x.im by grind]

theorem norm_eq_zero [Nonsquare d] {x : Quad d} (h : x.norm = 0) : x = 0 := by
  have h1 := Nonsquare.no_root (d := d) x.re x.im (by unfold norm at h; grind)
  have h2 : x.re * x.re = 0 := by unfold norm at h; grind
  ext
  · rw [sq_eq_zero h2]; rfl
  · rw [h1]; rfl

theorem mul_nonneg {x y : Quad d} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [zero_le] at *; exact pos_mul hx hy

theorem mul_ne_zero [Nonsquare d] {x y : Quad d} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h1 := norm_mul x y
  rw [h, show (0 : Quad d).norm = 0 from by simp [norm]] at h1
  rcases mul_eq_zero h1.symm with h2 | h2
  · exact hx (norm_eq_zero h2)
  · exact hy (norm_eq_zero h2)

theorem mul_pos [Nonsquare d] {x y : Quad d} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have h1 : 0 ≤ x * y := mul_nonneg (by grind) (by grind)
  have h2 : x * y ≠ 0 := mul_ne_zero (by grind) (by grind)
  grind

instance [Nonsquare d] : Lean.Grind.OrderedRing (Quad d) where
  zero_lt_one := by
    refine ⟨Or.inl ⟨by simp, by simp⟩, ?_⟩
    rw [le_def]; simp only [re_ofNat, im_ofNat]; decide +revert
  mul_lt_mul_of_pos_left {x y z} h hz := by
    have := mul_pos (x := z) (y := y - x) hz (by grind); grind
  mul_lt_mul_of_pos_right {x y z} h hz := by
    have := mul_pos (x := y - x) (y := z) (by grind) hz; grind

theorem ofRat_le {a b : Rat} : (ofRat a : Quad d) ≤ ofRat b ↔ a ≤ b := by
  have hd := natCast_nonneg d
  rw [le_def]; simp only [re_ofRat, im_ofRat]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · grind
    · grind
    · have : (b - a) * (b - a) = 0 := by have := sq_nonneg (b - a); grind
      have := sq_eq_zero this; grind
  · intro h; exact Or.inl ⟨by grind, by grind⟩

theorem ofRat_lt {a b : Rat} : (ofRat a : Quad d) < ofRat b ↔ a < b := by
  show (_ ≤ _ ∧ ¬ _ ≤ _) ↔ _
  rw [ofRat_le, ofRat_le]; grind

theorem root_pos [Nonsquare d] : (0 : Quad d) < root := by
  have h1 : (0 : Quad d) ≤ root := by rw [zero_le]; exact Or.inl ⟨by simp, by simp⟩
  have h2 : (root : Quad d) ≠ 0 := fun h => by have := congrArg im h; simp at this
  grind

/-! Division, so that the numbers `a + b √d` form an ordered field. -/

def inv (x : Quad d) : Quad d := ⟨x.re / x.norm, -x.im / x.norm⟩

def zpow (x : Quad d) : Int → Quad d
  | .ofNat n => pow x n
  | .negSucc n => inv (pow x (n + 1))

instance : Inv (Quad d) := ⟨inv⟩
instance : Div (Quad d) := ⟨fun x y => x * inv y⟩
instance : HPow (Quad d) Int (Quad d) := ⟨zpow⟩

theorem inv_inv (x : Quad d) [Nonsquare d] : inv (inv x) = x := by
  rcases Classical.em (x.norm = 0) with h | h
  · rw [norm_eq_zero h]; ext <;> simp [inv, norm]
  · have h2 : (inv x).norm = 1 / x.norm := by simp only [norm, inv] at *; grind
    have h3 : 1 / x.norm ≠ 0 := by grind
    ext <;> simp only [inv] at * <;> rw [h2] <;> grind

instance [Nonsquare d] : Lean.Grind.Field (Quad d) where
  zpow := inferInstance
  div_eq_mul_inv x y := rfl
  zero_ne_one h := by have := congrArg re h; simp at this
  inv_zero := by show inv 0 = 0; ext <;> simp [inv]
  mul_inv_cancel {x} h := by
    have hn : x.norm ≠ 0 := fun h' => h (norm_eq_zero h')
    show x * inv x = 1
    ext <;> simp only [re_mul, im_mul, inv, re_ofNat, im_ofNat] <;> simp only [norm] at * <;> grind
  zpow_zero x := rfl
  zpow_succ x n := rfl
  zpow_neg x n := by
    show zpow x (-n) = inv (zpow x n)
    rcases n with n | n
    · rcases n with _ | n
      · show (⟨1, 0⟩ : Quad d) = inv ⟨1, 0⟩
        ext <;> simp [inv, norm]
      · rfl
    · show pow x (n + 1) = inv (inv (pow x (n + 1)))
      rw [inv_inv]

/-- The larger of a number and its negative. -/
def abs (x : Quad d) : Quad d := if 0 ≤ x then x else -x

theorem abs_nonneg [Nonsquare d] (x : Quad d) : 0 ≤ abs x := by unfold abs; grind
theorem abs_eq [Nonsquare d] (x : Quad d) : abs x = x ∨ abs x = -x := by unfold abs; grind
theorem abs_mul [Nonsquare d] (x y : Quad d) : abs (x * y) = abs x * abs y := by
  have h1 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have h2 := abs_nonneg (x * y)
  rcases abs_eq x with h | h <;> rcases abs_eq y with h' | h' <;> rcases abs_eq (x * y) with h'' | h'' <;>
    rw [h, h', h''] at * <;> grind

end Quad

/-! ## Square roots of 2, 3 and 5 are not fractions -/

/-- Descent: if a prime-like `p` divides `x` whenever it divides `x²`, then `x² = p y²` only for `y = 0`. -/
theorem descent (p : Nat) (hp : 1 < p) (h : ∀ x, p ∣ x * x → p ∣ x) (y : Nat) :
    ∀ x : Nat, x * x = p * (y * y) → y = 0 := by
  induction y using Nat.strongRecOn with
  | _ y ih =>
    intro x hx
    obtain ⟨k, rfl⟩ := h x ⟨_, hx⟩
    have h1 : p * (k * k) = y * y := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega); rw [← hx]; ac_rfl
    obtain ⟨j, rfl⟩ := h y ⟨_, h1.symm⟩
    have h2 : k * k = p * (j * j) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega); rw [h1]; ac_rfl
    rcases Nat.eq_zero_or_pos j with h3 | h3
    · subst h3; rfl
    · have h4 : j < p * j := by
        have := Nat.mul_lt_mul_of_pos_right hp h3; rwa [Nat.one_mul] at this
      have := ih j h4 k h2; omega

theorem nonsquare_of_descent (p : Nat) (hp : 1 < p) (h : ∀ x, p ∣ x * x → p ∣ x) : Nonsquare p := by
  refine ⟨fun a b hab => ?_⟩
  -- clear denominators: `(a.num b.den)² = p (b.num a.den)²`
  have ha := Rat.mul_den_eq_num a
  have hb := Rat.mul_den_eq_num b
  have h1 : (((a.num * b.den) * (a.num * b.den) : Int) : Rat) = ((p * ((b.num * a.den) * (b.num * a.den)) : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast, ← ha, ← hb]; grind
  have h2 := Rat.intCast_inj.mp h1
  have h3 := congrArg Int.natAbs h2
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h3
  have h4 := descent p hp h _ _ h3
  have h5 : b.num = 0 := by
    rcases Nat.mul_eq_zero.mp h4 with h5 | h5
    · omega
    · exact absurd h5 a.den_nz
  exact Rat.num_eq_zero.mp h5

theorem dvd_of_sq (p : Nat) (h : ∀ r : Fin p, p ∣ r.val * r.val → r.val = 0) (hp : 0 < p) (x : Nat)
    (hx : p ∣ x * x) : p ∣ x := by
  have h1 := h ⟨x % p, Nat.mod_lt _ hp⟩ (Nat.dvd_of_mod_eq_zero (by
    show (x % p) * (x % p) % p = 0
    rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hx))
  exact Nat.dvd_of_mod_eq_zero h1

instance : Nonsquare 2 := nonsquare_of_descent 2 (by decide) (dvd_of_sq 2 (by decide) (by decide))
instance : Nonsquare 3 := nonsquare_of_descent 3 (by decide) (dvd_of_sq 3 (by decide) (by decide))
instance : Nonsquare 5 := nonsquare_of_descent 5 (by decide) (dvd_of_sq 5 (by decide) (by decide))

/-- "Any two square roots differ by a fraction" and similar claims fail: the order test needs a nonsquare `d`.
For `d = 4` the numbers `2` and `√4` would be different and yet not comparable strictly. -/
theorem four_is_square : ¬ Nonsquare 4 := fun h => by
  have := h.no_root 2 1 (by decide +kernel); exact absurd this (by decide +kernel)

end PackingGyroFab
'''
s=s[:i]+new
s=s.replace('''  have : ((0 : Int) : Rat) ≤ ((n : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  simpa using this''','''  have : ((0 : Int) : Rat) ≤ ((n : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  rwa [Rat.intCast_natCast] at this''')
open(p,'w').write(s)
