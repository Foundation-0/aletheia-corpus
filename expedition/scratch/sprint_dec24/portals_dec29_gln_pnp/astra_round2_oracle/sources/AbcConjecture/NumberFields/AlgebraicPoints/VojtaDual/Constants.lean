import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements

namespace AbcNumberFields.Points.VojtaDual
open AbcNumberFields.V AbcNumberFields.V.Four
open AbcVojtaHyperbolicity (tower)

private theorem pow_le_two_pow_mul (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem closed_le_tower (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      tower 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        pow_le_two_pow_mul _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (pow_le_two_pow_mul _ _)
    _ = tower 2 (2918 * (g + 12)) := by simp [tower, mul_comm]

private theorem tower_mono (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => simpa [tower] using hxy
  | succ h ih => simpa [tower] using Nat.pow_le_pow_right (by norm_num) ih

private theorem mul_tower_le {c Y : ℕ} (hc : c ≤ tower 2 Y) :
    c * tower 3 Y ≤ tower 3 (Y + 1) := by
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have h3' : tower 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [tower]
  have h2 : tower 2 Y = 2 ^ 2 ^ Y := by simp [tower]
  rw [h3, h3']
  calc c * 2 ^ tower 2 Y ≤ 2 ^ c * 2 ^ tower 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + tower 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem inner_le (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h60 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [tower]
  omega

private theorem const_le_tower {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := inner_le g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ tower 3 Y := by
    have : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
    have := Nat.lt_two_pow_self (n := tower 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * tower 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((mul_tower_le hc).trans (tower_mono 3 hY))

private theorem levels_le (hFL : PolyDominatingIterateLaws) (g : ℕ) : g ≤ (fair (g + 1))^[9 ^ (2 + 1)] g ∧
    (fair (g + 1))^[9 ^ (2 + 1)] g ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (fair (g + 1))^[9 ^ (2 + 1)] ((fair (g + 1))^[9 ^ (2 + 1)] g) ≤
        tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨hfair, hclosed, hlaws⟩ := hFL (g + 1)
  obtain ⟨hiter, -⟩ := hlaws (fair (g + 1)) hfair
  obtain ⟨-, hWY, -, -⟩ := inner_le g
  have hSS : (fair (g + 1))^[9 ^ (2 + 1)] ((fair (g + 1))^[9 ^ (2 + 1)] g) ≤
      tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((closed_le_tower g).trans (tower_mono 2 hWY))
  have hgS := hiter 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := hiter 0 (9 ^ (2 + 1)) ((fair (g + 1))^[9 ^ (2 + 1)] g)
    ((fair (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at hgS hS2
  exact ⟨hgS, hS2.trans hSS, hSS⟩

private theorem towers_le (g : ℕ) :
    tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := inner_le g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have h2Y : tower 2 Y < tower 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have h3Y : tower 3 Y + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := const_le_tower (g := g) (m := 0) (R := tower 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ tower 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (tower_mono 3 hXY) 1, h3Y⟩
theorem numbers_le (hFL : PolyDominatingIterateLaws) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (fair (g + 1))^[9 ^ (2 + 1)] g ∧
      (fair (g + 1))^[9 ^ (2 + 1)] ((fair (g + 1))^[9 ^ (2 + 1)] g) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (fair (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hgS, hSY, hSS⟩ := levels_le hFL g
  obtain ⟨h2T, hE', h3T⟩ := towers_le g
  refine ⟨hgS, hSS.trans (by omega), hE'.trans h3T, fun R hR => const_le_tower hm ?_ hE'⟩
  have h3 : tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [tower]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) hSY)

end AbcNumberFields.Points.VojtaDual
