import Conjectures.TriangularDnQuadruples.Forms
import Conjectures.TriangularDnQuadruples.Zone
import Conjectures.TriangularDnQuadruples.Large

/-!
# No solution of the Pell system with `l ≥ 5`

For a solution with `l ≥ 5` the integer forms of `Forms.lean` satisfy the hypotheses of
`window_real` (`q = p · Tp l · Sp j`, `p₁ = 4 n Z'`, `p₂ = p · Sp l · Tp j`, `M = Tp l ^ 2`),
and `q_le_of_large` supplies `q ≤ 157 M⁸`.  So `q` lies in Zone 2, which `zone_empty` excludes.
-/

namespace TriangularDnQuadruples

noncomputable section

/-- The only use of primality in Section 7: `2 I₀ ≡ Z' ≡ ±1 (mod p)`, so a positive `I₀`
has `2 I₀ ≥ p - 1`. -/
theorem two_mul_ge_of_dvd (p : ℕ) (hp : p.Prime) (I Z : ℤ) (hZ : (p : ℤ) ∣ Z ^ 2 - 1)
    (hI : (p : ℤ) ∣ 2 * I - Z) (hpos : 0 < I) : (p : ℤ) - 1 ≤ 2 * I := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  rw [show Z ^ 2 - 1 = (Z - 1) * (Z + 1) by ring] at hZ
  rcases hpi.dvd_or_dvd hZ with h | h
  · obtain ⟨m, hm⟩ := dvd_add hI h
    have hm' : 2 * I - 1 = p * m := by rw [← hm]; ring
    have : 0 < (p : ℤ) * m := by rw [← hm']; omega
    have : 0 < m := pos_of_mul_pos_right this (by omega)
    nlinarith
  · obtain ⟨m, hm⟩ := dvd_add hI h
    have hm' : 2 * I + 1 = p * m := by rw [← hm]; ring
    have : 0 < (p : ℤ) * m := by rw [← hm']; omega
    have : 0 < m := pos_of_mul_pos_right this (by omega)
    nlinarith

theorem Uy_add_two (l : ℕ) : 100 * Uy (l + 2) ≥ 3397 * Uy l := by
  have h1 : Uy (l + 2) = 6 * Vx l + 17 * Uy l := by
    rw [Uy_succ, Vx_succ, Uy_succ]; ring
  have hV := Vx_sq l
  have h2 : 1697 * Uy l ≤ 600 * Vx l := by
    by_contra h
    push Not at h
    have := Nat.mul_lt_mul'' h h
    nlinarith
  omega

theorem Uy_five_le (l : ℕ) (hl : 5 ≤ l) : 8239770 ≤ Uy l * Uy (l + 1) := by
  have h : Uy 5 * Uy 6 = 8239770 := by decide
  rw [← h]
  exact Nat.mul_le_mul (Uy_strictMono.monotone hl) (Uy_strictMono.monotone (by omega))

set_option maxHeartbeats 1000000 in
/-- **No solution with `l ≥ 5`.** -/
theorem no_large (p n c' d' Z' l j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' l j) (hl : 5 ≤ l) : False := by
  have hsol' := hsol
  obtain ⟨_, hlj, h1, h2, h3, h4, h5⟩ := hsol
  have hSl := Sp_sq l
  have hSj := Sp_sq j
  have hTl := Tp_sq l
  have hTj := Tp_sq j
  have ha5 := Uy_five_le l hl
  have hbj : Uy (l + 1) * Uy (l + 2) ≤ Uy j * Uy (j + 1) :=
    Nat.mul_le_mul (Uy_strictMono.monotone (by omega)) (Uy_strictMono.monotone (by omega))
  have hl2 := Uy_add_two l
  generalize hA : Uy l * Uy (l + 1) = a at *
  generalize hB : Uy j * Uy (j + 1) = b at *
  have ha : 2 * n * c' = a := by rw [← hA]; linarith
  have hb : 2 * n * d' = b := by rw [← hB]; linarith
  have hMl : Tp l ^ 2 = 8 * a + 1 := by rw [← hA]; linarith
  have hXj : Sp j ^ 2 = 4 * b + 1 := by rw [← hB]; linarith
  have hba : 3397 * a ≤ 100 * b := by
    have : 3397 * (Uy l * Uy (l + 1)) ≤ 100 * (Uy (l + 1) * Uy (l + 2)) := by nlinarith
    rw [hA] at this; omega
  have hM0 : 65918161 ≤ Tp l ^ 2 := by omega
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have hc : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · subst h; omega
    · exact h
  have hp3 : 3 ≤ p := by omega
  have hodd : n % 2 = 1 := by
    obtain ⟨t, r, hr, hpt⟩ : ∃ t r, (r = 3 ∨ r = 5) ∧ p = 8 * t + r :=
      ⟨p / 8, p % 8, hp8, (Nat.div_add_mod p 8).symm⟩
    have hn' := hn
    rw [hpt] at hn'
    rcases hr with rfl | rfl
    · have e : (8 * t + 3) ^ 2 = 64 * (t * t) + 48 * t + 9 := by ring
      have : n = 2 * (4 * (t * t) + 3 * t) + 1 := by omega
      exact Nat.odd_iff.mp ⟨_, this⟩
    · have e : (8 * t + 5) ^ 2 = 64 * (t * t) + 80 * t + 25 := by ring
      have : n = 2 * (4 * (t * t) + 5 * t + 1) + 1 := by omega
      exact Nat.odd_iff.mp ⟨_, this⟩
  have hna : n ∣ a := ⟨2 * c', by rw [← ha]; ring⟩
  have hnb : n ∣ b := ⟨2 * d', by rw [← hb]; ring⟩
  have h2n : 2 * n ≤ a := by rw [← ha]; exact Nat.le_mul_of_pos_right _ hc
  -- oddness
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨hSlo, hTlo⟩ := odd_of_pell (Sp l) (Tp l) hTl
  obtain ⟨hSjo, hTjo⟩ := odd_of_pell (Sp j) (Tp j) hTj
  -- real data
  have hqle := q_le_of_large p n c' d' Z' l j hn hsol' hM0
  set P : ℝ := (p : ℝ) with hP
  set N : ℝ := (n : ℝ) with hN
  set C : ℝ := (c' : ℝ) with hC
  set D : ℝ := (d' : ℝ) with hD
  set T : ℝ := (Tp l : ℝ) with hT
  set S : ℝ := (Sp l : ℝ) with hS
  set X : ℝ := (Sp j : ℝ) with hX
  set Y : ℝ := (Tp j : ℝ) with hY
  set Z : ℝ := (Z' : ℝ) with hZ
  set M : ℝ := T ^ 2 with hM
  have rn : P ^ 2 = 8 * N + 1 := by rw [hP, hN]; exact_mod_cast hn.symm
  have r1 : 8 * N * C + 1 = S ^ 2 := by rw [hN, hC, hS]; exact_mod_cast h1
  have r2 : 16 * N * C + 1 = M := by rw [hN, hC, hM, hT]; exact_mod_cast h2
  have r3 : 8 * N * D + 1 = X ^ 2 := by rw [hN, hD, hX]; exact_mod_cast h3
  have r4 : Y ^ 2 + 1 = 2 * X ^ 2 := by rw [hY, hX]; exact_mod_cast hTj
  have r5 : 8 * P ^ 2 * C * D + 1 = Z ^ 2 := by rw [hP, hC, hD, hZ]; exact_mod_cast h5
  have r6 : T ^ 2 + 1 = 2 * S ^ 2 := by rw [hT, hS]; exact_mod_cast hTl
  have rM : M = 8 * (a : ℝ) + 1 := by rw [hM, hT]; exact_mod_cast hMl
  have rX : X ^ 2 = 4 * (b : ℝ) + 1 := by rw [hX]; exact_mod_cast hXj
  have hP3 : (3 : ℝ) ≤ P := by rw [hP]; exact_mod_cast hp3
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn0
  have hC1 : (1 : ℝ) ≤ C := by rw [hC]; exact_mod_cast hc
  have hT0 : 0 < T := by
    rw [hT]; exact_mod_cast Nat.pos_of_ne_zero (by rintro h; rw [h] at hM0; norm_num at hM0)
  have hX0 : 0 < X := by
    rw [hX]; exact_mod_cast Nat.pos_of_ne_zero (by rintro h; rw [h] at hXj; omega)
  have hM0r : (65918161 : ℝ) ≤ M := by rw [hM, hT]; exact_mod_cast hM0
  have hMpos : 0 < M := by linarith
  set q : ℝ := P * T * X with hq
  set p₁ : ℝ := 4 * N * Z with hp₁
  set p₂ : ℝ := P * S * Y with hp₂
  have hq0 : 0 < q := by positivity
  have hqM : q ^ 2 = P ^ 2 * M * X ^ 2 := by rw [hq, hM]; ring
  have hba' : (3397 : ℝ) * a ≤ 100 * b := by exact_mod_cast hba
  have ha5' : (8239770 : ℝ) ≤ a := by exact_mod_cast ha5
  have hqlow : 16.98 * P ^ 2 * M ^ 2 ≤ q ^ 2 := by
    rw [hqM]
    have h16 : 16.98 * M ≤ X ^ 2 := by rw [rM, rX]; linarith only [hba', ha5']
    have hP2 : 0 ≤ P ^ 2 * M := by positivity
    have := mul_le_mul_of_nonneg_left h16 hP2
    linarith only [this]
  have hqhigh : q ≤ 157 * M ^ 8 := by
    have := hqle; push_cast at this; rw [hq, hM]; linarith
  have hθ₁ : Real.sqrt (1 - 1 / M) ^ 2 = 1 - 1 / M := Real.sq_sqrt (by
    rw [sub_nonneg, div_le_one hMpos]; linarith)
  have hθ₂ : Real.sqrt (1 + 1 / M) ^ 2 = 1 + 1 / M := Real.sq_sqrt (by positivity)
  have e₁ : (q * Real.sqrt (1 - 1 / M)) ^ 2 - p₁ ^ 2 = 16 * P ^ 2 * (N * C) - 16 * N ^ 2 := by
    rw [mul_pow, hθ₁]
    have : q ^ 2 * (1 - 1 / M) = P ^ 2 * X ^ 2 * (M - 1) := by
      rw [hqM]; field_simp
    rw [this, hp₁]
    linear_combination (P ^ 2 * (M - 1)) * r3.symm - 16 * N ^ 2 * r5.symm +
      (P ^ 2 * (8 * N * D + 1)) * r2.symm
  have e₂ : (q * Real.sqrt (1 + 1 / M)) ^ 2 - p₂ ^ 2 = P ^ 2 * (8 * (N * C) + 1) := by
    rw [mul_pow, hθ₂]
    have : q ^ 2 * (1 + 1 / M) = P ^ 2 * X ^ 2 * (M + 1) := by
      rw [hqM]; field_simp
    rw [this, hp₂]
    have hMS : M + 1 = 2 * S ^ 2 := by rw [hM]; linarith
    linear_combination (P ^ 2 * X ^ 2) * hMS - P ^ 2 * S ^ 2 * r4 - P ^ 2 * r1
  -- integers
  set qi : ℤ := p * Tp l * Sp j with hqi
  set p1i : ℤ := 4 * n * Z' with hp1i
  set p2i : ℤ := p * Sp l * Tp j with hp2i
  set Mi : ℤ := (Tp l : ℤ) ^ 2 with hMi
  have cq : q = (qi : ℝ) := by rw [hq, hqi]; push_cast; ring
  have cp1 : p₁ = (p1i : ℝ) := by rw [hp₁, hp1i]; push_cast; ring
  have cp2 : p₂ = (p2i : ℝ) := by rw [hp₂, hp2i]; push_cast; ring
  have cM : M = (Mi : ℝ) := by rw [hM, hMi]; push_cast; ring
  have int_pos : ∀ z : ℤ, (0 : ℝ) < z → (1 : ℝ) ≤ z := fun z hz => by
    have : (0 : ℤ) < z := by exact_mod_cast hz
    exact_mod_cast this
  have int_neg : ∀ z : ℤ, (z : ℝ) < 0 → (z : ℝ) ≤ -1 := fun z hz => by
    have : z < 0 := by exact_mod_cast hz
    have : z ≤ -1 := by omega
    exact_mod_cast this
  have hI0 : 0 < 2 * q - p₁ - p₂ → P - 1 ≤ 2 * (2 * q - p₁ - p₂) := by
    intro hpos
    rw [cq, cp1, cp2] at hpos ⊢
    have hpos' : (0 : ℤ) < 2 * qi - p1i - p2i := by exact_mod_cast hpos
    have hnZ : (8 * n + 1 : ℤ) = p ^ 2 := by exact_mod_cast hn
    have key := two_mul_ge_of_dvd p hp (2 * qi - p1i - p2i) Z'
      ⟨8 * p * c' * d', by have := congrArg (Nat.cast (R := ℤ)) h5; push_cast at this; linarith⟩
      ⟨4 * Tp l * Sp j - 2 * Sp l * Tp j - p * Z', by
        rw [hqi, hp1i, hp2i]; linear_combination (-(Z' : ℤ)) * hnZ⟩ hpos'
    rw [hP]
    exact_mod_cast key
  have hJ1 : 0 < T * (p₂ - p₁ - q / M) → 2 ≤ T * (p₂ - p₁ - q / M) := by
    have e : T * (p₂ - p₁ - q / M) = ((Tp l * p2i - Tp l * p1i - p * Sp j : ℤ) : ℝ) := by
      rw [hp1i, hp2i]; push_cast; rw [hp₁, hp₂, hq, hM]; field_simp; ring
    rw [e]
    intro hpos
    have hpos' : (0 : ℤ) < Tp l * p2i - Tp l * p1i - p * Sp j := by exact_mod_cast hpos
    have hev : Even ((Tp l : ℤ) * p2i - Tp l * p1i - p * Sp j) := by
      have o1 : Odd ((Tp l : ℤ) * p2i) := by
        rw [hp2i]
        refine Odd.mul ?_ (Odd.mul (Odd.mul ?_ ?_) ?_)
        · exact_mod_cast Nat.odd_iff.mpr hTlo
        · exact_mod_cast hpodd
        · exact_mod_cast Nat.odd_iff.mpr hSlo
        · exact_mod_cast Nat.odd_iff.mpr hTjo
      have o2 : Even ((Tp l : ℤ) * p1i) := by
        rw [hp1i]; exact (Even.mul_right (Even.mul_right (by decide) _) _).mul_left _
      have o3 : Odd ((p : ℤ) * Sp j) := by
        refine Odd.mul ?_ ?_
        · exact_mod_cast hpodd
        · exact_mod_cast Nat.odd_iff.mpr hSjo
      exact (o1.sub_even o2).sub_odd o3
    obtain ⟨r, hr⟩ := hev
    have : (2 : ℤ) ≤ Tp l * p2i - Tp l * p1i - p * Sp j := by omega
    exact_mod_cast this
  have hI1 : 0 < -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂ →
      1 ≤ -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂ := by
    rw [cq, cp1, cp2, cM]
    have := int_pos (-4 * qi + (1 - 2 * Mi) * p1i + (2 * Mi + 1) * p2i)
    push_cast at this; exact this
  have hI2 : (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ < 0 →
      (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ ≤ -1 := by
    rw [cq, cp1, cp2, cM]
    have := int_neg ((-64 * Mi ^ 2 - 40) * qi + (32 * Mi ^ 2 - 34 * Mi + 7) * p1i +
      (32 * Mi ^ 2 + 34 * Mi + 7) * p2i)
    push_cast at this; exact this
  have hI3 : 0 < (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂ →
      1 ≤ (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂ := by
    rw [cq, cp1, cp2, cM]
    have := int_pos ((-512 * Mi ^ 2 - 80) * qi + (-120 * Mi ^ 3 + 196 * Mi ^ 2 - 92 * Mi + 11) * p1i +
      (120 * Mi ^ 3 + 196 * Mi ^ 2 + 92 * Mi + 11) * p2i)
    push_cast at this; exact this
  have hK : N ≤ N * C := by nlinarith
  obtain ⟨w1, w2⟩ := window_real P N (N * C) M T q p₁ p₂ hP3 hN1 rn hK (by linarith) hM0r hT0
    rfl hq0 hqlow hqhigh (by positivity) (by positivity) e₁ e₂ hI0 hJ1 hI1 hI2 hI3
  -- back to the natural numbers
  have hPX : 0 < P * X := by positivity
  have Z1r : 961 * M ^ 4 < 4 * (P ^ 2 * X ^ 2) := by
    have h1' : 15.5 * M ^ 2 < P * X := by
      have : 15.5 * M ^ 2 * T < P * X * T := by rw [hq] at w1; linarith
      exact lt_of_mul_lt_mul_right this hT0.le
    have h2' : (15.5 * M ^ 2) ^ 2 < (P * X) ^ 2 := by gcongr
    nlinarith
  have Z2r : 1000000 * X ^ 2 < 251001 * P ^ 2 * M ^ 3 := by
    have h1' : T * X < 0.501 * P * M ^ 2 := by
      have : P * (T * X) < P * (0.501 * P * M ^ 2) := by rw [hq] at w2; linarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    have h2' : (T * X) ^ 2 < (0.501 * P * M ^ 2) ^ 2 := by gcongr
    have h3' : M * X ^ 2 < M * (0.251001 * P ^ 2 * M ^ 3) := by
      have e1' : (T * X) ^ 2 = M * X ^ 2 := by rw [hM]; ring
      have e2' : (0.501 * P * M ^ 2) ^ 2 = M * (0.251001 * P ^ 2 * M ^ 3) := by ring
      linarith
    have := lt_of_mul_lt_mul_left h3' hMpos.le
    linarith
  have Z1 : 961 * (8 * a + 1) ^ 4 < 4 * (8 * n + 1) * (4 * b + 1) := by
    rw [rM, rX, rn] at *
    have : (961 * (8 * a + 1) ^ 4 : ℝ) < 4 * (8 * n + 1) * (4 * b + 1) := by
      rw [rM, rn, rX] at Z1r; linarith
    exact_mod_cast this
  have Z2 : 1000000 * (4 * b + 1) < 251001 * (8 * n + 1) * (8 * a + 1) ^ 3 := by
    have : (1000000 * (4 * b + 1) : ℝ) < 251001 * (8 * n + 1) * (8 * a + 1) ^ 3 := by
      rw [rM, rn, rX] at Z2r; linarith
    exact_mod_cast this
  subst hA hB
  exact zone_empty n l j hl hlj (by omega) hodd hna hnb h2n Z1 Z2

end

end TriangularDnQuadruples
