
/-! ## Part 4: Chiral instances of the side conditions -/

theorem chiralD_pos {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3) :
    0 < chiralDX m1 m2 m3 ∧ 0 < chiralDY m1 m2 m3 ∧ 0 < chiralDZ m1 m2 m3 ∧
    0 < chiralDC m1 m2 m3 ∧
    chiralDC m1 m2 m3 + chiralDX m1 m2 m3 + chiralDY m1 m2 m3 + chiralDZ m1 m2 m3 =
      Ceiling3D m1 m2 m3 := by
  have p23 : 4 ≤ m2 * m3 := by
    have := Int.mul_le_mul_of_nonneg_left hm3 (show 0 ≤ m2 by omega); omega
  have p31 : 4 ≤ m3 * m1 := by
    have := Int.mul_le_mul_of_nonneg_left hm1 (show 0 ≤ m3 by omega); omega
  have p12 : 4 ≤ m1 * m2 := by
    have := Int.mul_le_mul_of_nonneg_left hm2 (show 0 ≤ m1 by omega); omega
  have hA : 0 < 4 * m2 * m3 - 2 * m3 + 1 := by
    have : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
    have := Int.mul_le_mul_of_nonneg_left hm2 (show 0 ≤ m3 by omega)
    omega
  have hB : 0 < 4 * m3 * m1 - 2 * m1 + 1 := by
    have : 4 * m3 * m1 = 4 * (m3 * m1) := by grind
    have := Int.mul_le_mul_of_nonneg_left hm3 (show 0 ≤ m1 by omega)
    omega
  have hC : 0 < 4 * m1 * m2 - 2 * m2 + 1 := by
    have : 4 * m1 * m2 = 4 * (m1 * m2) := by grind
    have := Int.mul_le_mul_of_nonneg_left hm1 (show 0 ≤ m2 by omega)
    omega
  have hP : 0 < (2 * m1 - 1) * (2 * m2 - 1) := Int.mul_pos (by omega) (by omega)
  have hP3 : 2 ≤ (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) := by
    have h1 : 1 ≤ (2 * m1 - 1) * (2 * m2 - 1) := by omega
    have := Int.mul_le_mul h1 (show 3 ≤ 2 * m3 - 1 by omega) (by omega) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [chiralDX]; exact Int.mul_pos (by omega) hA
  · dsimp [chiralDY]; exact Int.mul_pos (by omega) hB
  · dsimp [chiralDZ]; exact Int.mul_pos (by omega) hC
  · have e : 2 * chiralDC m1 m2 m3 = (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) - 1 := by
      dsimp [chiralDC]; grind
    omega
  · dsimp [chiralDC, chiralDX, chiralDY, chiralDZ, Ceiling3D]; grind

/-- (H5) for a positive chiral tetrahedron: an in-box vector is never `∑ eᵢ vᵢ` with `∑ eᵢ = 2`. -/
theorem plus_H5 {m1 m2 m3 sx sy sz : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1)
    {v : Fin 5 → Int × Int × Int}
    (h0 : v 0 = (-sx * m1, sy * m2, -sz * m3)) (h1 : v 1 = (sx * (m1 - 1), sy * m2, sz * m3))
    (h2 : v 2 = (sx * m1, -sy * (m2 - 1), -sz * m3)) (h3 : v 3 = (-sx * m1, -sy * m2, sz * (m3 - 1)))
    (hb4 : InBox3 m1 m2 m3 (v 4).1 (v 4).2.1 (v 4).2.2) :
    ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False := by
  intro x hx hx4 hs
  obtain ⟨e1, e2, e3⟩ := hx
  dsimp [sum5] at e1 e2 e3 hs
  simp only [h0, h1, h2, h3, hx4] at e1 e2 e3
  have hx0 : x 0 = 2 - x 1 - x 2 - x 3 := by omega
  rw [hx0] at e1 e2 e3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb4
  have i1 : sx * (v 4).1 = 2 * (m1 * (x 1 + x 2 - 1)) - x 1 := by
    rcases hsx with rfl | rfl <;> grind
  have i2 : sy * (v 4).2.1 = -(2 * (m2 * (x 2 + x 3 - 1)) - x 2) := by
    rcases hsy with rfl | rfl <;> grind
  have i3 : sz * (v 4).2.2 = 2 * (m3 * (x 3 + x 1 - 1)) - x 3 := by
    rcases hsz with rfl | rfl <;> grind
  apply dio3 (α := x 1) (β := x 2) (γ := x 3) hm1 hm2 hm3
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega

/-- (H5) for a negative chiral tetrahedron. -/
theorem minus_H5 {m1 m2 m3 sx sy sz : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1)
    {v : Fin 5 → Int × Int × Int}
    (h0 : v 0 = (-sx * m1, sy * m2, -sz * m3)) (h1 : v 1 = (sx * (m1 - 1), -sy * m2, -sz * m3))
    (h2 : v 2 = (-sx * m1, -sy * (m2 - 1), sz * m3)) (h3 : v 3 = (sx * m1, sy * m2, sz * (m3 - 1)))
    (hb4 : InBox3 m1 m2 m3 (v 4).1 (v 4).2.1 (v 4).2.2) :
    ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False := by
  intro x hx hx4 hs
  obtain ⟨e1, e2, e3⟩ := hx
  dsimp [sum5] at e1 e2 e3 hs
  simp only [h0, h1, h2, h3, hx4] at e1 e2 e3
  have hx0 : x 0 = 2 - x 1 - x 2 - x 3 := by omega
  rw [hx0] at e1 e2 e3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb4
  have i1 : sx * (v 4).1 = 2 * (m1 * (x 1 + x 3 - 1)) - x 1 := by
    rcases hsx with rfl | rfl <;> grind
  have i2 : sy * (v 4).2.1 = -(2 * (m2 * (x 2 + x 1 - 1)) - x 2) := by
    rcases hsy with rfl | rfl <;> grind
  have i3 : sz * (v 4).2.2 = 2 * (m3 * (x 3 + x 2 - 1)) - x 3 := by
    rcases hsz with rfl | rfl <;> grind
  apply dio3 (m2 := m3) (m3 := m2) (α := x 1) (β := x 3) (γ := x 2) hm1 hm3 hm2
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega

/-- (H4): with `v₀,…,v₃` a chiral ceiling tuple and `v₄` outside it, every minimal zero-sum that
    misses one of `v₀,…,v₃` has length at most `C - 2`. -/
theorem chiral_H4 {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {vC vX vY vZ : Int × Int × Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j) (hnz : ∀ i, v i ≠ (0, 0, 0))
    (ht : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (h0 : v 0 = vC) (h1 : v 1 = vX) (h2 : v 2 = vY) (h3 : v 3 = vZ) :
    ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i) → 0 < sum5 b → ZeroSum5_3D v b → Minimal5_3D v b →
      (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0 ∨ b 3 = 0) → sum5 b ≤ Ceiling3D m1 m2 m3 - 2 := by
  intro b hbnn hbpos hzb hminb hzero
  have hm2' : 2 ≤ m2 := by omega
  have hm3' : 2 ≤ m3 := by omega
  have main : ∀ p : Fin 5, p ≠ 4 → b p = 0 → ∀ u1 u2 : Fin 5, u1 ≠ p → u2 ≠ p → u1 ≠ u2 →
      u1 ≠ 4 → u2 ≠ 4 → sum5 b ≤ Ceiling3D m1 m2 m3 - 2 := by
    intro p hp4 hbp u1 u2 hu1 hu2 hu12 hu14 hu24
    obtain ⟨hle, hlock, hgap⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hbnn hbpos hzb hminb hbp
    by_cases hc : sum5 b ≤ Ceiling3D m1 m2 m3 - 2
    · exact hc
    · exfalso
      obtain ⟨wC, wX, wY, wZ, ht', hmem⟩ := hlock (hgap (by omega))
      have memT : ∀ u : Fin 5, u ≠ 4 → v u = vC ∨ v u = vX ∨ v u = vY ∨ v u = vZ := by
        intro u hu
        rcases fin5_elim u with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
        · exact absurd rfl hu
      obtain ⟨eC, eX, eY, eZ⟩ := two_chiral_sharing_two_eq hm1 hm2' hm3' (hinj u1 u2 hu12) ht ht'
        (memT u1 hu14) (hmem u1 hu1) (memT u2 hu24) (hmem u2 hu2)
      have h4 := hmem 4 (Ne.symm hp4)
      rw [← eC, ← eX, ← eY, ← eZ, ← h0, ← h1, ← h2, ← h3] at h4
      rcases h4 with h | h | h | h
      · exact hinj 4 0 (by decide) h
      · exact hinj 4 1 (by decide) h
      · exact hinj 4 2 (by decide) h
      · exact hinj 4 3 (by decide) h
  rcases hzero with h | h | h | h
  · exact main 0 (by decide) h 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 1 (by decide) h 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 2 (by decide) h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 3 (by decide) h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
