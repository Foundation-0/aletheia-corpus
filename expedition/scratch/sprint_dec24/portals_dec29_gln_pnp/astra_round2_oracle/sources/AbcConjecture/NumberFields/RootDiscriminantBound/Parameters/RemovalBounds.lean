import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open NumberField

namespace AbcNumberFields.DegreeFree.Layer.Bounded

private theorem zero_le_logRootDisc (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem count_le {n Q V a b : ℕ} (hn : 0 < n) (hnQ : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hnQ 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem removalFitsOf : RemovalFitsOf := by
  intro hPre hUnits hBase hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hQVU, hrU, -⟩, -⟩ := hPre h
  obtain ⟨⟨hQ, hn, hnQ, hV, htU⟩, ⟨-, hpU, -⟩, hcount, -, ⟨hH, hds, hfL, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hcount G.r G.r_le
  have hcnt : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (count_le hn hnQ hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hcnt
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have hU1 : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hQVU
  have hUlarge : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hQVU
  have hU4t : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ hU1 (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ hU1 (by norm_num)).trans hU4t
  have ht : (100 : ℝ) ≤ t := hUlarge.trans hUt
  have hK : 4 ≤ E.LiftsS.linearOrder n * 530 := by
    unfold E.LiftsS.linearOrder
    omega
  have ht4J : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hfL0 : 0 ≤ fieldLoss A.F := (zero_le_logRootDisc A.F).trans hfL
  have hT0 : 0 ≤ flagLoss A.F n := by unfold flagLoss; positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hV8 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJ0 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans ht4J
  have hVJ0 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hT0, ?_, hds⟩, ⟨?_, hcnt⟩, hBase h _ ?_, fun i hi => ?_⟩
  ·
    have hn5 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnQ) 5
    have hQ5 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ hQ1 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have hQ51 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hQ1
    have hX : 0 ≤ differentSize A.F + fieldLoss A.F + flagLoss A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n ≤
        2 * (Q : ℝ) ^ 5 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right hn5 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right hQ5 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hrU
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold baseSizes
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hrU' : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrU
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hℓi : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have ht2 : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) ht2
    have hpt : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) ht2]
    have ht3 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hV8 hJ0
    have hprod : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hi0
    refine hInt (mkLift S V U J t) (hUnits h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => hBase h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold baseSizes
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end AbcNumberFields.DegreeFree.Layer.Bounded
