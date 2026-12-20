
/-! ## Part 5: Normalised gap theorem and the decomposition step -/

theorem sign3_cases {sx sy sz : Int} (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hsz : sz = 1 ∨ sz = -1) : -(sx * sy * sz) = 1 ∨ -(sx * sy * sz) = -1 := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;> decide

/-- Normalised form: `v₀,…,v₃` is a chiral ceiling tuple in canonical order, `r` its circuit. -/
theorem normalized_gap {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int} {vC vX vY vZ : Int × Int × Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j) (hnz : ∀ i, v i ≠ (0, 0, 0))
    (ha : ∀ i, 0 < a i) (hza : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (hr4 : r 4 = 0) (hzr : ZeroSum5_3D v r) (hrs : sum5 r = Ceiling3D m1 m2 m3)
    (hbez : sum5 (fun i => ur i * r i) = 1)
    (ht : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (h0 : v 0 = vC) (h1 : v 1 = vX) (h2 : v 2 = vY) (h3 : v 3 = vZ) :
    sum5 a ≤ Ceiling3D m1 m2 m3 - 2 := by
  have H4 := chiral_H4 hm1 hm2 hm3 hb hinj hnz ht h0 h1 h2 h3
  rcases ht with ⟨sx, sy, sz, hsx, hsy, hsz, eC, eX, eY, eZ⟩ |
                 ⟨sx, sy, sz, hsx, hsy, hsz, eC, eX, eY, eZ⟩
  · have hd := det3_chiralPlus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    obtain ⟨d0, d1, d2, d3⟩ := hd
    obtain ⟨pX, pY, pZ, pC, hsum⟩ := chiralD_pos (m1 := m1) (m2 := m2) (m3 := m3)
      (by omega) (by omega) (by omega)
    have hε := sign3_cases hsx hsy hsz
    have hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDC m1 m2 m3 := by
      rw [h1, h2, h3, eX, eY, eZ]; exact d0
    have hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDX m1 m2 m3 := by
      rw [h0, h2, h3, eC, eY, eZ, Int.neg_mul]; exact congrArg Neg.neg d1
    have hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDY m1 m2 m3 := by
      rw [h0, h1, h3, eC, eX, eZ]; exact d2
    have hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = -(sx * sy * sz) * chiralDZ m1 m2 m3 := by
      rw [h0, h1, h2, eC, eX, eY, Int.neg_mul]; exact congrArg Neg.neg d3
    have hdet012 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
      intro h; rw [h] at hc3
      rcases hε with e | e <;> rw [e] at hc3 <;> omega
    have H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
        sum5 b ≤ Ceiling3D m1 m2 m3 - 1 :=
      fun b hbp hzb hmb => rank3_min5_det012_lt_ceiling hm1 hm2 hm3 hb hinj hbp hzb hmb hdet012
    have H5 := plus_H5 (by omega) (by omega) (by omega) hsx hsy hsz (h0.trans eC) (h1.trans eX)
      (h2.trans eY) (h3.trans eZ) (hb 4)
    exact core_level hε hc0 hc1 hc2 hc3 pC pX pY pZ (by omega) hr4 hzr hrs hbez ha hza hmin
      H4 H5 H6
  · have hd := det3_chiralMinus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    obtain ⟨d0, d1, d2, d3⟩ := hd
    obtain ⟨pX, pY, pZ, pC, hsum⟩ := chiralD_pos (m1 := m1) (m2 := m3) (m3 := m2)
      (by omega) (by omega) (by omega)
    have hceil : Ceiling3D m1 m3 m2 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; grind
    have hε := sign3_cases hsx hsy hsz
    have hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDC m1 m3 m2 := by
      rw [h1, h2, h3, eX, eY, eZ]; exact d0
    have hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDX m1 m3 m2 := by
      rw [h0, h2, h3, eC, eY, eZ, Int.neg_mul]; exact congrArg Neg.neg d1
    have hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDZ m1 m3 m2 := by
      rw [h0, h1, h3, eC, eX, eZ]; exact d2
    have hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = -(sx * sy * sz) * chiralDY m1 m3 m2 := by
      rw [h0, h1, h2, eC, eX, eY, Int.neg_mul]; exact congrArg Neg.neg d3
    have hdet012 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
      intro h; rw [h] at hc3
      rcases hε with e | e <;> rw [e] at hc3 <;> omega
    have H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
        sum5 b ≤ Ceiling3D m1 m2 m3 - 1 :=
      fun b hbp hzb hmb => rank3_min5_det012_lt_ceiling hm1 hm2 hm3 hb hinj hbp hzb hmb hdet012
    have H5 := minus_H5 (by omega) (by omega) (by omega) hsx hsy hsz (h0.trans eC) (h1.trans eX)
      (h2.trans eY) (h3.trans eZ) (hb 4)
    exact core_level hε hc0 hc1 hc2 hc3 pC pX pZ pY (by omega) hr4 hzr hrs hbez ha hza hmin
      H4 H5 H6
