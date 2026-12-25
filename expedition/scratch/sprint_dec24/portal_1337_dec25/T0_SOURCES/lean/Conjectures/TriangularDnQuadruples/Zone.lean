import Conjectures.TriangularDnQuadruples.Size

/-!
# The middle window (Section 8 of the written proof)

`zone_empty`: for `l ≥ 5`, `l < j`, an odd `n ≥ 1` dividing `a = Uy l · Uy (l+1)` and
`b = Uy j · Uy (j+1)` with `2n ≤ a`, the two inequalities

* `961 (8a+1)^4 < 4 (8n+1) (4b+1)` and
* `10^6 (4b+1) < 251001 (8n+1) (8a+1)^3`

cannot both hold.  (With `M = 8a + 1 = T'^2`, `X'^2 = 4b + 1`, `p^2 = 8n + 1` they say
`p X' > 15.5 M^2` and `T' X' < 0.501 p M^2`.)
-/

namespace TriangularDnQuadruples

/-! ### Sums of two divisors -/

theorem two_mul_le_of_dvd {x N : ℕ} (hN : 0 < N) (hx : x ∣ N) (hxN : x < N) : 2 * x ≤ N := by
  obtain ⟨k, rfl⟩ := hx
  rcases k with _ | _ | k
  · simp at hN
  · simp at hxN
  · nlinarith

theorem three_mul_le_of_dvd {x N : ℕ} (hN : Odd N) (hx : x ∣ N) (hxN : x < N) : 3 * x ≤ N := by
  obtain ⟨k, rfl⟩ := hx
  have hk := (Nat.odd_mul.mp hN).2
  rcases k with _ | _ | _ | k
  · simp at hk
  · simp at hxN
  · exact absurd hk (by decide)
  · nlinarith

theorem odd_of_dvd_odd {x N : ℕ} (hN : Odd N) (hx : x ∣ N) : Odd x := by
  obtain ⟨k, rfl⟩ := hx
  exact (Nat.odd_mul.mp hN).1

theorem sum_le_even {x y N : ℕ} (hN : 0 < N) (hxy : x * y ∣ N) (hx : x < N) (hy : y < N) :
    2 * (x + y) ≤ N + 4 := by
  have h1 := two_mul_le_of_dvd hN (dvd_of_mul_right_dvd hxy) hx
  have h2 := two_mul_le_of_dvd hN (dvd_of_mul_left_dvd hxy) hy
  have h3 := Nat.le_of_dvd hN hxy
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy; omega
  have hy0 : y ≠ 0 := by rintro rfl; simp at hxy; omega
  rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
  · omega
  rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | hy2
  · omega
  nlinarith

theorem sum_le_odd {x y N : ℕ} (hN : Odd N) (hxy : x * y ∣ N) (hx : x < N) (hy : y < N) :
    3 * (x + y) ≤ N + 9 := by
  have hN0 : 0 < N := hN.pos
  have h1 := three_mul_le_of_dvd hN (dvd_of_mul_right_dvd hxy) hx
  have h2 := three_mul_le_of_dvd hN (dvd_of_mul_left_dvd hxy) hy
  have h3 := Nat.le_of_dvd hN0 hxy
  have ox := odd_of_dvd_odd hN (dvd_of_mul_right_dvd hxy)
  have oy := odd_of_dvd_odd hN (dvd_of_mul_left_dvd hxy)
  rcases (show x = 1 ∨ 3 ≤ x by obtain ⟨t, rfl⟩ := ox; omega) with rfl | hx3
  · omega
  rcases (show y = 1 ∨ 3 ≤ y by obtain ⟨t, rfl⟩ := oy; omega) with rfl | hy3
  · omega
  nlinarith

/-- The sum of the four index gcds. -/
def gsum (l j : ℕ) : ℕ := Nat.gcd l j + Nat.gcd l (j + 1) + Nat.gcd (l + 1) j + Nat.gcd (l + 1) (j + 1)

/-- Cases A–E of Section 8: the exponent inequalities leave only `(l, j) = (6, 21)`. -/
theorem gsum_cases (l j : ℕ) (hl : 5 ≤ l) (h3 : 3 * l + 3 ≤ j) (h4 : j + 1 ≤ 4 * l)
    (h1 : 8 * l + 7 ≤ gsum l j + 2 * j) (h2 : 2 * j + 3 ≤ gsum l j + 6 * l) : l = 6 ∧ j = 21 := by
  by_cases hsmall : l ≤ 9
  · have key : ∀ l < 10, ∀ j < 40, (5 ≤ l ∧ 3 * l + 3 ≤ j ∧ j + 1 ≤ 4 * l ∧
        8 * l + 7 ≤ gsum l j + 2 * j ∧ 2 * j + 3 ≤ gsum l j + 6 * l) → l = 6 ∧ j = 21 := by
      unfold gsum; decide
    exact key l (by omega) j (by omega) ⟨hl, h3, h4, h1, h2⟩
  unfold gsum at h1 h2
  set g1 := Nat.gcd l j
  set g2 := Nat.gcd l (j + 1)
  set g3 := Nat.gcd (l + 1) j
  set g4 := Nat.gcd (l + 1) (j + 1)
  have d1l : g1 ∣ l := Nat.gcd_dvd_left _ _
  have d2l : g2 ∣ l := Nat.gcd_dvd_left _ _
  have d3l : g3 ∣ l + 1 := Nat.gcd_dvd_left _ _
  have d4l : g4 ∣ l + 1 := Nat.gcd_dvd_left _ _
  have d1j : g1 ∣ j := Nat.gcd_dvd_right _ _
  have d2j : g2 ∣ j + 1 := Nat.gcd_dvd_right _ _
  have d3j : g3 ∣ j := Nat.gcd_dvd_right _ _
  have d4j : g4 ∣ j + 1 := Nat.gcd_dvd_right _ _
  have hjj : Nat.Coprime j (j + 1) := by simp
  have c12 : Nat.Coprime g1 g2 := (hjj.coprime_dvd_left d1j).coprime_dvd_right d2j
  have c34 : Nat.Coprime g3 g4 := (hjj.coprime_dvd_left d3j).coprime_dvd_right d4j
  have p12 : g1 * g2 ∣ l := c12.mul_dvd_of_dvd_of_dvd d1l d2l
  have p34 : g3 * g4 ∣ l + 1 := c34.mul_dvd_of_dvd_of_dvd d3l d4l
  have le1 := Nat.le_of_dvd (by omega) d1l
  have le2 := Nat.le_of_dvd (by omega) d2l
  have le3 := Nat.le_of_dvd (by omega) d3l
  have le4 := Nat.le_of_dvd (by omega) d4l
  -- Case B
  rcases eq_or_lt_of_le le1 with e1 | e1
  · rw [e1] at d1j
    obtain ⟨k, hk⟩ := d1j
    have : 3 < k := by by_contra hc; push Not at hc; nlinarith
    have : k < 4 := by by_contra hc; push Not at hc; nlinarith
    omega
  -- Case C
  rcases eq_or_lt_of_le le4 with e4 | e4
  · rw [e4] at d4j
    obtain ⟨k, hk⟩ := d4j
    have : 3 < k := by by_contra hc; push Not at hc; nlinarith
    have : k < 4 := by by_contra hc; push Not at hc; nlinarith
    omega
  -- Case D
  rcases eq_or_lt_of_le le2 with e2 | e2
  · have d2j' := d2j
    rw [e2] at d2j'
    obtain ⟨k, hk⟩ := d2j'
    have : 3 < k := by by_contra hc; push Not at hc; nlinarith
    have : k < 5 := by by_contra hc; push Not at hc; nlinarith
    have hk4 : k = 4 := by omega
    subst hk4
    have a1 : g1 ∣ 1 := by
      have := Nat.dvd_sub (dvd_mul_of_dvd_right d1l 4) d1j
      rwa [show 4 * l - j = 1 by omega] at this
    have a3 : g3 ∣ 5 := by
      have := Nat.dvd_sub (dvd_mul_of_dvd_right d3l 4) d3j
      rwa [show 4 * (l + 1) - j = 5 by omega] at this
    have a4 : g4 ∣ 4 := by
      have := Nat.dvd_sub (dvd_mul_of_dvd_right d4l 4) d4j
      rwa [show 4 * (l + 1) - (j + 1) = 4 by omega] at this
    have := Nat.le_of_dvd (by norm_num) a1
    have := Nat.le_of_dvd (by norm_num) a3
    have := Nat.le_of_dvd (by norm_num) a4
    omega
  -- Case E
  rcases eq_or_lt_of_le le3 with e3 | e3
  · have d3j' := d3j
    rw [e3] at d3j'
    obtain ⟨k, hk⟩ := d3j'
    have : 2 < k := by by_contra hc; push Not at hc; nlinarith
    have : k < 4 := by by_contra hc; push Not at hc; nlinarith
    have hk3 : k = 3 := by omega
    subst hk3
    have a1 : g1 ∣ 3 := by
      have := Nat.dvd_sub d1j (dvd_mul_of_dvd_right d1l 3)
      rwa [show j - 3 * l = 3 by omega] at this
    have a2 : g2 ∣ 4 := by
      have := Nat.dvd_sub d2j (dvd_mul_of_dvd_right d2l 3)
      rwa [show j + 1 - 3 * l = 4 by omega] at this
    have a4 : g4 ∣ 1 := by
      have := Nat.dvd_sub d4j (dvd_mul_of_dvd_right d4l 3)
      rwa [show j + 1 - 3 * (l + 1) = 1 by omega] at this
    have := Nat.le_of_dvd (by norm_num) a1
    have := Nat.le_of_dvd (by norm_num) a2
    have := Nat.le_of_dvd (by norm_num) a4
    omega
  -- Case A
  rcases Nat.even_or_odd l with he | ho
  · have s1 := sum_le_even (by omega) p12 e1 e2
    have s2 := sum_le_odd (Even.add_one he) p34 e3 e4
    omega
  · have s1 := sum_le_odd ho p12 e1 e2
    have s2 := sum_le_even (by omega) p34 e3 e4
    omega

/-! ### Size comparisons -/

noncomputable section

theorem β_pow_ge (m : ℕ) (hm : 11 ≤ m) : (10 : ℝ) ^ 8 ≤ β ^ m := by
  calc (10 : ℝ) ^ 8 ≤ (5.8284 : ℝ) ^ 11 := by norm_num
    _ ≤ β ^ 11 := pow_le_pow_left₀ (by norm_num) β_gt.le _
    _ ≤ β ^ m := pow_le_pow_right₀ one_lt_β.le hm

theorem Uy_mul_ge (l : ℕ) (hl : 5 ≤ l) : 100 ≤ Uy l * Uy (l + 1) := by
  have h1 : Uy 5 ≤ Uy l := Uy_strictMono.monotone hl
  have h2 : Uy 6 ≤ Uy (l + 1) := Uy_strictMono.monotone (by omega)
  have : Uy 5 * Uy 6 = 8239770 := by decide
  nlinarith

theorem Uy_pos {r : ℕ} (hr : 0 < r) : 0 < Uy r := by
  have := Uy_strictMono hr; simpa using this

/-- `n` divides the product of the four `Uy` values at the index gcds, which is below `β ^ gsum`. -/
theorem n_lt_β_pow (n l j : ℕ) (hl : 0 < l) (hna : n ∣ Uy l * Uy (l + 1))
    (hnb : n ∣ Uy j * Uy (j + 1)) : 1024 * (n : ℝ) < β ^ gsum l j := by
  have hd := dvd_prod_Uy n l j hna hnb
  have hpos : 0 < Uy (Nat.gcd l j) * Uy (Nat.gcd l (j + 1)) * Uy (Nat.gcd (l + 1) j) *
      Uy (Nat.gcd (l + 1) (j + 1)) := by
    have := fun a b : ℕ => (Uy_pos (Nat.gcd_pos_of_pos_left b (show 0 < a + l by omega)))
    have h1 := this 0 j; have h2 := this 0 (j + 1); have h3 := this 1 j; have h4 := this 1 (j + 1)
    simp only [zero_add] at h1 h2
    rw [add_comm] at h3 h4
    positivity
  have hle := Nat.le_of_dvd hpos hd
  have hs4 : (4 * s2) ^ 4 = 1024 := by
    have := s2_sq; nlinarith
  have h0 : ∀ r, (0 : ℝ) ≤ 4 * s2 * Uy r := fun r => by positivity
  calc 1024 * (n : ℝ) ≤ 1024 * ((Uy (Nat.gcd l j) * Uy (Nat.gcd l (j + 1)) * Uy (Nat.gcd (l + 1) j) *
        Uy (Nat.gcd (l + 1) (j + 1)) : ℕ) : ℝ) := by gcongr
    _ = (4 * s2 * Uy (Nat.gcd l j)) * (4 * s2 * Uy (Nat.gcd l (j + 1))) *
        (4 * s2 * Uy (Nat.gcd (l + 1) j)) * (4 * s2 * Uy (Nat.gcd (l + 1) (j + 1))) := by
        rw [← hs4]; push_cast; try ring
    _ < β ^ Nat.gcd l j * β ^ Nat.gcd l (j + 1) * β ^ Nat.gcd (l + 1) j *
        β ^ Nat.gcd (l + 1) (j + 1) := by
        apply mul_lt_mul'' _ (four_sqrt_two_Uy_lt _) (by positivity) (h0 _)
        apply mul_lt_mul'' _ (four_sqrt_two_Uy_lt _) (by positivity) (h0 _)
        exact mul_lt_mul'' (four_sqrt_two_Uy_lt _) (four_sqrt_two_Uy_lt _) (h0 _) (h0 _)
    _ = β ^ gsum l j := by unfold gsum; rw [← pow_add, ← pow_add, ← pow_add]

/-- **Section 8.** The middle window contains no solution. -/
theorem zone_empty (n l j : ℕ) (hl : 5 ≤ l) (hlj : l < j) (hn : 0 < n) (hodd : n % 2 = 1)
    (hna : n ∣ Uy l * Uy (l + 1)) (hnb : n ∣ Uy j * Uy (j + 1)) (h2n : 2 * n ≤ Uy l * Uy (l + 1))
    (Z1 : 961 * (8 * (Uy l * Uy (l + 1)) + 1) ^ 4 < 4 * (8 * n + 1) * (4 * (Uy j * Uy (j + 1)) + 1))
    (Z2 : 1000000 * (4 * (Uy j * Uy (j + 1)) + 1) <
      251001 * (8 * n + 1) * (8 * (Uy l * Uy (l + 1)) + 1) ^ 3) : False := by
  have hz := n_lt_β_pow n l j (by omega) hna hnb
  have ha100 := Uy_mul_ge l hl
  have hb100 := Uy_mul_ge j (by omega)
  have hxa := thirtytwo_Uy_mul_gt l
  have hxb := thirtytwo_Uy_mul_lt l
  have hya := thirtytwo_Uy_mul_gt j
  have hyb := thirtytwo_Uy_mul_lt j
  have hx8 := β_pow_ge (2 * l + 1) (by omega)
  have hy8 := β_pow_ge (2 * j + 1) (by omega)
  rw [← Nat.cast_mul] at hxa hxb hya hyb
  generalize ha : Uy l * Uy (l + 1) = a at *
  generalize hb : Uy j * Uy (j + 1) = b at *
  set S := gsum l j
  set x := β ^ (2 * l + 1) with hx
  set y := β ^ (2 * j + 1) with hy
  set z := β ^ S with hzdef
  have hA : (100 : ℝ) ≤ a := by exact_mod_cast ha100
  have hB : (100 : ℝ) ≤ b := by exact_mod_cast hb100
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNA : 2 * (n : ℝ) ≤ a := by exact_mod_cast h2n
  have hz0 : 0 < z := pow_pos β_pos S
  -- the two window inequalities in real form
  have R1 : 27000 * (a : ℝ) ^ 4 < n * b := by
    have h := (Nat.cast_lt (α := ℝ)).mpr Z1
    push_cast at h
    have e1 : (8 * (a : ℝ)) ^ 4 ≤ (8 * a + 1) ^ 4 := by gcongr; linarith
    have e2 : (8 * (n : ℝ) + 1) * (4 * b + 1) ≤ (9 * n) * (4.01 * b) := by
      gcongr <;> linarith
    linarith
  have R2 : (b : ℝ) < 291 * n * a ^ 3 := by
    have h := (Nat.cast_lt (α := ℝ)).mpr Z2
    push_cast at h
    have e1 : (8 * (a : ℝ) + 1) ^ 3 ≤ (8.01 * a) ^ 3 := by gcongr; linarith
    have e2 : (8 * (n : ℝ) + 1) * (8 * a + 1) ^ 3 ≤ (9 * n) * (8.01 * a) ^ 3 := by
      gcongr; linarith
    linarith
  have hxa' : 0.99 * x < 32 * a := by linarith
  have hya' : 0.99 * y < 32 * b := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  -- (iii) `j ≥ 3l + 3`
  have c3 : 3 * l + 3 ≤ j := by
    have hb3 : 54000 * (a : ℝ) ^ 3 < b := by
      have h1 : (n : ℝ) * b ≤ a / 2 * b := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (a : ℝ) * (54000 * a ^ 3) < a * b := by linarith
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have : 40 * x ^ 3 < y := by
      have : (0.99 * x) ^ 3 < (32 * a) ^ 3 := by gcongr
      linarith
    have hlt : β ^ (6 * l + 5) < β ^ (2 * j + 1) := by
      calc β ^ (6 * l + 5) = x ^ 3 * β ^ 2 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
        _ < x ^ 3 * 40 := by gcongr; linarith [β_sq_lt]
        _ < y := by linarith
    have := lt_of_pow_lt hlt
    omega
  -- (iv) `j ≤ 4l - 1`
  have c4 : j + 1 ≤ 4 * l := by
    by_contra hc
    push Not at hc
    have hy1 : β ^ (8 * l + 1) ≤ y := pow_le_pow_right₀ one_lt_β.le (by omega)
    have hx4 : x ^ 4 < 198 * y := by
      calc x ^ 4 = β ^ (8 * l + 1) * β ^ 3 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
        _ < β ^ (8 * l + 1) * 198 := by gcongr; exact β_cube_lt
        _ ≤ 198 * y := by linarith
    have hb4 : (b : ℝ) < 145.5 * a ^ 4 := by
      have : (n : ℝ) * a ^ 3 ≤ a / 2 * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have : (32 * a) ^ 4 < x ^ 4 := by gcongr
    linarith
  -- (i) `S ≥ 8l - 2j + 7`
  have c1 : 8 * l + 7 ≤ S + 2 * j := by
    have : 500 * x ^ 4 < z * y := by
      have hzb : 1024 * n * b ≤ z * b := mul_le_mul_of_nonneg_right hz.le (by linarith)
      have h2 : (0.99 * x) ^ 4 < (32 * a) ^ 4 := by gcongr
      have h3 : z * (32 * b) < z * y := mul_lt_mul_of_pos_left hyb hz0
      have := pow_pos hx0 4
      linarith
    have hlt : β ^ (8 * l + 7) < β ^ (S + (2 * j + 1)) := by
      calc β ^ (8 * l + 7) = x ^ 4 * β ^ 3 := by rw [hx, ← pow_mul, ← pow_add]; ring_nf
        _ < x ^ 4 * 500 := by gcongr; linarith [β_cube_lt]
        _ < z * y := by linarith
        _ = β ^ (S + (2 * j + 1)) := by rw [pow_add]
    have := lt_of_pow_lt hlt
    omega
  -- (ii) `S ≥ 2j - 6l + 3`
  have c2 : 2 * j + 3 ≤ S + 6 * l := by
    have : 3000 * y < z * x ^ 3 := by
      have h1 : 1024 * n * (291 * a ^ 3) ≤ z * (291 * a ^ 3) :=
        mul_le_mul_of_nonneg_right hz.le (by positivity)
      have h2 : (32 * (a : ℝ)) ^ 3 < x ^ 3 := by gcongr
      have h3 : z * (32768 * a ^ 3) ≤ z * x ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hz0.le
      linarith
    have hlt : β ^ (2 * j + 5) < β ^ (S + 3 * (2 * l + 1)) := by
      calc β ^ (2 * j + 5) = y * β ^ 4 := by rw [hy, ← pow_add]
        _ < y * 3000 := by gcongr; linarith [β_four_lt]
        _ < z * x ^ 3 := by linarith
        _ = β ^ (S + 3 * (2 * l + 1)) := by rw [hx, ← pow_mul, pow_add, mul_comm (2 * l + 1)]
    have := lt_of_pow_lt hlt
    omega
  obtain ⟨rfl, rfl⟩ := gsum_cases l j hl c3 c4 c1 c2
  -- the case `(l, j) = (6, 21)`
  have ea : a = 279909630 := by rw [← ha]; decide
  have eb : b = 25915462312639421574674587932330 := by rw [← hb]; decide
  have hg : n ∣ 8482110 := by
    have := Nat.dvd_gcd hna hnb
    rwa [ea, eb] at this
  have hg' : n ∣ 4241055 := by
    have hc : Nat.Coprime n 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
    exact hc.dvd_of_dvd_mul_left (by simpa using hg)
  have := Nat.le_of_dvd (by norm_num) hg'
  have R1' : 27000 * a ^ 4 < n * b := by exact_mod_cast R1
  rw [ea, eb] at R1'
  omega

end

end TriangularDnQuadruples
