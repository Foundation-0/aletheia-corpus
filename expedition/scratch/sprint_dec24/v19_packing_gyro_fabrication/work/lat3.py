p='PackingGyroFab/Lattice.lean'
s=open(p).read()
a=s.index("      · simp only [e, ite_true]\n"); b=s.index("      · simp only [e, ite_false]\n")
s=s[:a]+'''      · subst e
        have := sum_single j (fun k => w * (x j * x k))
        rw [ite_eq_left rfl, ← this]
        exact sum_congr fun k => by rcases Classical.em (k = j) with h | h <;> simp [h]
'''+s[b:]
i=s.rindex("end PackingGyroFab")
s=s[:i]+'''/-! ## Comparing densities

The factor `V²` is the same for two lattices of equal dimension, so these ratios are ratios of squared densities. -/

theorem hexagonal_over_square : densitySq a2 2 / densitySq z2 1 = 4/3 := by decide +kernel
theorem fcc_over_cubic : densitySq fcc 2 / densitySq z3 1 = 2 := by decide +kernel
theorem bcc_over_cubic : densitySq bcc 3 / densitySq z3 1 = 27/16 := by decide +kernel
theorem fcc_over_bcc : densitySq fcc 2 / densitySq bcc 3 = 32/27 := by decide +kernel
theorem d4_over_cubic : densitySq d4 2 / densitySq z4 1 = 4 := by decide +kernel

/-- Number of balls that touch a given ball in the lattice packing: 4 and 6 in the plane, 6, 8 and 12 in space, 24 in
dimension four. -/
theorem kissing_numbers : z2Vectors.length = 4 ∧ a2Vectors.length = 6 ∧ z3Vectors.length = 6 ∧ bccVectors.length = 8 ∧
    fccVectors.length = 12 ∧ d4Vectors.length = 24 := by decide +kernel

/-- "The denser lattice has more contacts" fails: `loose` is denser than `bcc` with six contacts against eight.
"The number of contacts fixes the density" fails: `prism` has eight contacts like `bcc` and density ratio `4/3`. -/
theorem contacts_do_not_order_density :
    (looseVectors.length = 6 ∧ bccVectors.length = 8 ∧ densitySq bcc 3 < densitySq loose 20) ∧
    (prismVectors.length = bccVectors.length ∧ densitySq prism 2 < densitySq bcc 3 ∧
      densitySq prism 2 / densitySq z3 1 = 4/3) := by decide +kernel

/-! ## No lattice of the plane is denser than the hexagonal one -/

/-- Lagrange's reduction: if `a x² + 2b xy + c y²` is at least `m` at every nonzero pair of whole numbers, then
`3 m² ≤ 4 (a c - b²)`. -/
theorem plane_bound (m : Int) (hm : 0 < m) (k : Nat) : ∀ a b c : Int, a.toNat ≤ k →
    (∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → m ≤ a * (x * x) + 2 * b * (x * y) + c * (y * y)) →
    3 * (m * m) ≤ 4 * (a * c - b * b) := by
  induction k with
  | zero =>
    intro a b c hk h
    have := h 1 0 (Or.inl (by decide)); omega
  | succ k ih =>
    intro a b c hk h
    have ha : m ≤ a := by have := h 1 0 (Or.inl (by decide)); omega
    -- shift the second basis vector by `t` copies of the first, so that `2 |b + t a| ≤ a`
    obtain ⟨t, h1, h2⟩ : ∃ t : Int, 2 * (b + t * a) ≤ a ∧ -a ≤ 2 * (b + t * a) := by
      refine ⟨-((2 * b + a) / (2 * a)), ?_⟩
      have e1 := Int.mul_ediv_add_emod (2 * b + a) (2 * a)
      have e2 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
      have e3 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
      generalize (2 * b + a) / (2 * a) = q at *
      generalize (2 * b + a) % (2 * a) = r at *
      have e4 : 2 * (b + -q * a) = r - a := by grind
      rw [e4]; omega
    have hc : a * (c + 2 * b * t + a * (t * t)) - (b + t * a) * (b + t * a) = a * c - b * b := by grind
    have hf : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) →
        m ≤ a * (x * x) + 2 * (b + t * a) * (x * y) + (c + 2 * b * t + a * (t * t)) * (y * y) := by
      intro x y hxy
      have := h (x + t * y) y (by rcases Classical.em (y = 0) with e | e <;> [(left; subst e; grind); exact Or.inr e])
      grind
    generalize b + t * a = b' at *
    generalize c + 2 * b * t + a * (t * t) = c' at *
    have hc0 := hf 0 1 (Or.inr (by decide))
    rw [← hc]
    rcases Int.lt_or_le c' a with h3 | h3
    · have := ih c' b' a (by omega) (fun x y hxy => by have := hf y x hxy.symm; grind)
      grind
    · have q1 : 0 ≤ (a - 2 * b') * (a + 2 * b') := Int.mul_nonneg (by omega) (by omega)
      have q2 : 0 ≤ a * (c' - a) := Int.mul_nonneg (by omega) (by omega)
      have q3 : 0 ≤ (a - m) * (a + m) := Int.mul_nonneg (by omega) (by omega)
      grind

/-- Among all lattices of the plane the hexagonal one has the largest density. -/
theorem hexagonal_densest (G : Gram 2) (hs : G 0 1 = G 1 0) {m : Int} {S : List (List Int)} (h : Shortest G m S)
    (hd : 0 < G.det) : densitySq G m ≤ densitySq a2 2 := by
  have e : ∀ x : Vec 2, formZ G x = G 0 0 * (x 0 * x 0) + 2 * G 0 1 * (x 0 * x 1) + G 1 1 * (x 1 * x 1) := by
    intro x
    show (_ + (_ + 0)) + ((_ + (_ + 0)) + 0) = _
    simp only [Fin.succ_zero_eq_one]; rw [← hs]; grind
  have h1 := plane_bound m h.positive _ (G 0 0) (G 0 1) (G 1 1) (Nat.le_refl _) (fun x y hxy => by
    have h2 := h.bound (fun i => if i = 0 then x else y) (by
      rcases hxy with h3 | h3
      · exact ⟨0, h3⟩
      · exact ⟨1, h3⟩)
    rw [e] at h2; exact h2)
  have h2 : G.det = ((G 0 0 * G 1 1 - G 0 1 * G 0 1 : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
    show (1 * (G 0 0 : Rat) * (1 * (G 1 1 : Rat) * 1 + 0) + (-1 * (G 0 1 : Rat) * (1 * (G 1 0 : Rat) * 1 + 0) + 0)) = _
    rw [← hs]; grind
  have h3 : (3 : Rat) * (m * m) ≤ 4 * G.det := by
    have := Rat.intCast_le_intCast.mpr h1
    rw [h2]; simp only [Rat.intCast_mul] at this; exact this
  have h4 : densitySq a2 2 = 1/12 := by decide +kernel
  rw [h4]; unfold densitySq
  rw [div_le_iff hd, show ((m : Rat) / 4) ^ 2 = m * m / 16 by grind]; grind

end PackingGyroFab
'''
open(p,'w').write(s)
