module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Descent

@[expose] public section

namespace AbcNumberFields.V.Four

private theorem tower_three (x : ℕ) : AbcVojtaHyperbolicity.tower 3 x = 2 ^ 2 ^ 2 ^ x := rfl

private theorem two_pow_two_pow_mono {s t : ℕ} (h : s ≤ t) : 2 ^ 2 ^ s ≤ 2 ^ 2 ^ t :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem leastDominatingBound_le {l t b : ℕ} (hl : 3 ≤ l) (ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t)
    (hb : b ≤ 2 ^ 2 ^ t) : fair (2 ^ (l + 1)) b ≤ 2 ^ 2 ^ (t + (2 * l + 5)) := by
  have h16 : 2 ^ 4 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h10 : 2 ^ (l + 1) + 10 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
  have hsum : 2 ^ (l + 1) + b + 2 ≤ 2 ^ (2 ^ t + 1) := by rw [pow_succ]; omega
  have hexp : (2 ^ (l + 1) + 10) ^ 2 ≤ 2 ^ (2 * l + 4) :=
    calc (2 ^ (l + 1) + 10) ^ 2 ≤ (2 ^ (l + 2)) ^ 2 := Nat.pow_le_pow_left h10 2
      _ = 2 ^ (2 * l + 4) := by rw [← pow_mul]; ring_nf
  have ht : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
    have := Nat.one_le_two_pow (n := t)
    rw [pow_succ]; omega
  unfold fair
  calc (2 ^ (l + 1) + b + 2) ^ (2 ^ (l + 1) + 10) ^ 2
      ≤ (2 ^ (2 ^ t + 1)) ^ (2 ^ (l + 1) + 10) ^ 2 := Nat.pow_le_pow_left hsum _
    _ ≤ (2 ^ (2 ^ t + 1)) ^ 2 ^ (2 * l + 4) := Nat.pow_le_pow_right (by positivity) hexp
    _ = 2 ^ ((2 ^ t + 1) * 2 ^ (2 * l + 4)) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (t + 1) * 2 ^ (2 * l + 4)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ht)
    _ = 2 ^ 2 ^ (t + (2 * l + 5)) := by rw [← pow_add]; congr 2; omega

private theorem iterate_leastDominatingBound_le {l : ℕ} (hl : 3 ≤ l) : ∀ n t b : ℕ, 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t →
    b ≤ 2 ^ 2 ^ t → (fair (2 ^ (l + 1)))^[n] b ≤ 2 ^ 2 ^ (t + n * (2 * l + 5))
  | 0, t, b, _, hb => by simpa using hb
  | n + 1, t, b, ha, hb => by
    rw [Function.iterate_succ_apply]
    calc _ ≤ 2 ^ 2 ^ (t + (2 * l + 5) + n * (2 * l + 5)) :=
          iterate_leastDominatingBound_le hl n _ _ (ha.trans (two_pow_two_pow_mono (by omega))) (leastDominatingBound_le hl ha hb)
      _ = _ := by congr 2; ring

private theorem exponent_le (g : ℕ) :
    20000 * (g + 1) ^ 4 + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) + (2 * g + 5)
      ≤ 10 ^ 15 * (g + 1) ^ 5 := by
  have hq : (g + 1) ^ 4 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hu : g + 1 ≤ (g + 1) ^ 5 := by
    calc g + 1 = (g + 1) ^ 1 := (pow_one _).symm
      _ ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hone : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hprod : (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ 6 * 40005 * (g + 1) ^ 5 := by
    calc (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ (6 * (g + 1)) * (40005 * (g + 1) ^ 4) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * 40005 * (g + 1) ^ 5 := by ring
  have norms_le_uniformBound : 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤
      9 ^ 9 * (6 * 40005 * (g + 1) ^ 5) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hprod
  linarith

theorem towerNumbers : TowerNumbers := by
  intro g
  dsimp only
  have hE := exponent_le g
  have hl : 3 ≤ 20000 * (g + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (g + 1) (by omega); omega
  generalize 20000 * (g + 1) ^ 4 = l at hl hE ⊢
  have ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ (l + g + 3) := by
    have h2 : 2 ≤ 2 ^ (l + 1) := Nat.le_self_pow (by omega) 2
    have hlt : l + 2 ≤ 2 ^ (l + g + 3) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2 ^ (l + 1) + 2 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
      _ ≤ 2 ^ 2 ^ (l + g + 3) := Nat.pow_le_pow_right (by norm_num) hlt
  have hb : 2 * 2 ^ 2 ^ g ≤ 2 ^ 2 ^ (l + g + 3) := by
    have hg : 2 ^ g + 1 ≤ 2 ^ (g + 1) := by
      have := Nat.one_le_two_pow (n := g)
      rw [pow_succ]; omega
    calc 2 * 2 ^ 2 ^ g = 2 ^ (2 ^ g + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ (g + 1) := Nat.pow_le_pow_right (by norm_num) hg
      _ ≤ 2 ^ 2 ^ (l + g + 3) := two_pow_two_pow_mono (by omega)
  have hZ := iterate_leastDominatingBound_le hl (9 ^ 9 * (3 * (g + 1) + 3)) _ _ ha hb
  rw [Function.iterate_mul] at hZ
  generalize ((fair (2 ^ (l + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hZ ⊢
  generalize l + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * l + 5) = T at hZ hE
  have hpow : Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ (T + (2 * g + 5)) :=
    calc Z ^ (2 * g + 5) ≤ (2 ^ 2 ^ T) ^ (2 * g + 5) := Nat.pow_le_pow_left hZ _
      _ = 2 ^ (2 ^ T * (2 * g + 5)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ T * 2 ^ (2 * g + 5)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2 ^ 2 ^ (T + (2 * g + 5)) := by rw [← pow_add]
  rw [tower_three]
  calc 2 ^ Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ 2 ^ (T + (2 * g + 5)) := Nat.pow_le_pow_right (by norm_num) hpow
    _ ≤ 2 ^ 2 ^ 2 ^ (10 ^ 15 * (g + 1) ^ 5) :=
        two_pow_two_pow_mono (Nat.pow_le_pow_right (by norm_num) hE)

end AbcNumberFields.V.Four
