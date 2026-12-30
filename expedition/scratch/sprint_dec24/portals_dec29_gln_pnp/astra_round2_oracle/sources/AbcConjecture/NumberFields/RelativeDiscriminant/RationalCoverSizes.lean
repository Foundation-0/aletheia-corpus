import AbcConjecture.NumberFields.RelativeDiscriminant.RationalProductFormula

namespace AbcNumberFields.Relative
open AbcNumberFields.V.Four

section Powers
variable {M x y i j : ℕ}

private theorem pow_add_le (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem pow_mul_le (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_pow_le (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end Powers

section Levels
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le_apply (hG : IsMonotoneDominating a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h100 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h100)
    _ ≤ G b := hG.2 b

private theorem le_level (hG : IsMonotoneDominating a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_apply hG hE hx

private theorem level_mono (hG : IsMonotoneDominating a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_level hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem apply_level (hG : IsMonotoneDominating a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem base_le {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_base_le {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem base_le_of_le_a {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem small_le_sq {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end Levels

theorem rationalLevels : RationalLevels := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : IsMonotoneDominating a G := hS.1
  have mono := level_mono (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0 : k ≤ G^[0] s := hk
  have hsa1 : s + a ≤ G^[1] s :=
    le_level hG 0 (by norm_num) (pow_add_le (by omega) (base_le hs0) (base_le_of_le_a le_rfl))
  have hgS1 : s + n * k ≤ G^[1] s :=
    le_level hG 0 (by norm_num) (pow_add_le (by omega) (base_le hs0)
      (pow_mul_le (base_le_of_le_a hn) (base_le hk0)))
  have hGsa2 : G (s + a) ≤ G^[2] s := apply_level hG hsa1
  have hGleIterTwo : G (s + n * k) ≤ G^[2] s := apply_level hG hgS1
  have hsa2 : s + a ≤ G^[2] s := hsa1.trans (mono (by norm_num))
  have hk2 : k ≤ G^[2] s := hk0.trans (mono (by norm_num))
  have B2 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := base_le (a := a) hsa2
  have pS1 := succ_base_le (a := a) hsa2
  have pG := base_le (a := a) hGsa2
  have ta := pow_mul_le pG (pow_pow_le pS1 2)
  have tc := pow_add_le B2 (pow_add_le B2 p1 ta) (pow_mul_le pS pS1)
  have te := pow_add_le B2 (pow_mul_le pS1 tc) ta
  have hq3 : V.EffectiveHeightInequalities.Gate.BoundedAssemblyReduction.quotBound G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_level hG 2 (by norm_num) (pow_add_le B2 (pow_add_le B2 te pS)
      (pow_mul_le (base_le_of_le_a hn) (base_le hk2)))
  have hgI3 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_level hG 2 (by norm_num) (pow_add_le B2 (base_le hGleIterTwo) pS)
  have hN4 : N ≤ G^[4] s := hN.trans (apply_level hG hq3)
  have hGGleIterFour : G (G (s + n * k) + (s + a)) ≤ G^[4] s := apply_level hG hgI3
  have hsa4 : s + a ≤ G^[4] s := hsa1.trans (mono (by norm_num))
  have hGleIterFour : G (s + n * k) ≤ G^[4] s := hGleIterTwo.trans (mono (by norm_num))
  have hs4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hc4 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have B4 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have rS1 := succ_base_le (a := a) hsa4
  have rN := base_le (a := a) hN4
  have hin5 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_level hG 4 (by norm_num) (pow_add_le B4 (pow_add_le B4 (pow_add_le B4
      (pow_add_le B4 (base_le hGGleIterFour) rN) (pow_pow_le rS1 4)) (base_le hGleIterFour))
      (pow_mul_le eight_le_cube (pow_pow_le rS1 2)))
  have htl5 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_level hG 4 (by norm_num) (pow_add_le B4 (pow_add_le B4 (pow_add_le B4 (base_le hc4)
      (small_le_sq (by norm_num))) (pow_mul_le (pow_add_le B4
        (pow_mul_le (small_le_sq (by norm_num)) rN) r1) (base_le hs4))) r1)
  have hGin6 := apply_level hG hin5
  have htl6 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := htl5.trans (mono (by norm_num))
  have h7 := le_level hG 6 (by norm_num) (pow_add_le (by omega) (base_le hGin6) (base_le htl6))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end AbcNumberFields.Relative
