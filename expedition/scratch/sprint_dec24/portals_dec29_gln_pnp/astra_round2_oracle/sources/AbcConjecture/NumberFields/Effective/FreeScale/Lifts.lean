import AbcConjecture.NumberFields.Effective.FreeScale.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale.FreeScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem scaleSumLifts_holds : ScaleSumLifts := by
  intro A d n W j z hz hz'
  have hB := W.hBig
  have h20 : (20 : ℝ) ≤ W.t := by
    have := hB.t_ge.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have hCt := mul_le_mul_of_nonneg_right hB.t_ge.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have hJ0 : (0 : ℝ) ≤ W.J := by linarith [hB.J_ge]
  have hz0 : 0 ≤ z := by nlinarith
  exact W.tiled.exists_isSumLift W.hA j hC hz' (JetTheory.hasSize_sized hJ0 hz0 0)

theorem lifts_key {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h16 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem lifts_kap {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < eta t ∧ eta t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ JetTheory.hi (eta t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ kap t Λ ∧ kap t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hη0, hη1⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ JetTheory.lo (eta t) l ∧ JetTheory.lo (eta t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold JetTheory.hi at h1
    unfold JetTheory.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hwd : 0 ≤ JetTheory.wd (eta t) ∧ JetTheory.wd (eta t) ≤ 1 := by
    unfold JetTheory.wd
    have hpos : 0 < 1 - eta t / 4 := by linarith
    have hr1 : 1 ≤ (1 + eta t / 2) / (1 - eta t / 4) := by
      rw [one_le_div hpos]; linarith
    have hr2 : (1 + eta t / 2) / (1 - eta t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + eta t / 2) / (1 - eta t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hwd.1, ?_⟩
  calc kap t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hwd.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem lifts_height {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hJ : 20 ≤ J) (hz0 : 0 ≤ z)
    (hz : z ≤ 2 * J) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (hpC : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h9 : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h9
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hκ0 (by positivity)
  have e3 := mul_le_mul e2 hz hz0 (by positivity)
  have e4 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left hpC (by positivity)
  have e5 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add e4 e5) (by positivity)
  have i1 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have i2 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have k1 := mul_le_mul_of_nonneg_right (lifts_key ht hpb (2 * b + 3) (by omega)) hJ0
  have k2 := mul_le_mul_of_nonneg_right (lifts_key ht hpb (b + 2) (by omega)) hJ0
  have k3 := lifts_key ht hpb (2 * b + 14) (by omega)
  have hJJ : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem lifts_markov (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (MostPrimes.half_le_log P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem lifts_count {c J : ℝ} (hJ : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem lifts_hat {J t z : ℝ} {n p : ℕ} (hJ : 20 ≤ J) (hlog : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJ0 : 0 < J := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexpJ : Real.exp (Real.log J) = J := Real.exp_log hJ0
  have hPn : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h2J : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h2J n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, hexpJ]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) hlog (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem lifts_red {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have ht0 : 0 < t := by linarith
  have hb5 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have k4 := lifts_key ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hJ : 1 ≤ J := by linarith
  have hJJ : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hsq1 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hb5]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem levLiftsOf : LevLiftsOf := by
  intro hLW A d n W j z hz hz'
  obtain ⟨y, bad, err, ⟨fin, lab⟩, sl⟩ := hLW W j z hz hz'
  have hB := W.hBig
  simp only [FreeScaleData.hLW, FreeScaleData.aLW, FreeScaleData.eLW, FreeScaleData.ρLW]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht20 : (20 : ℝ) ≤ W.t := by linarith [hB.t_ge.2.1]
  have hJ0 : 0 < W.J := by linarith [hB.J_ge]
  have hz0 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ kap W.t W.Λ ∧ kap W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    lifts_kap (by linarith) (eta_mem W.tiled.large) W.tiled.mem W.tiled.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.t_ge.2.1]
  have hH := lifts_height ht20 hB.b_ge hB.J_ge hz0 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.t_ge.2.2
    hB.pow_C hB.pow_b
  have hD := d.D_nonneg fin
  have hsum : ∑ P ∈ windowPrimes W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (windowPrimes W.J)]
  have hM2 := lifts_count hJ0 (lifts_markov (windowPrimes W.J) err sl.err_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((windowPrimes W.J).filter fun P : Nat.Primes => P.1 ∈ bad).card : ℝ) ≤ bad.card := by
    have hsub : ((windowPrimes W.J).filter fun P : Nat.Primes => P.1 ∈ bad).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        bad := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (windowPrimes W.J).filter fun P => P.1 ∈ bad ∨ W.J⁻¹ ^ 2 < err P, fin, lab, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q1 : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have q2 : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [q1, q2] at h0
    exact h0
  · have hsub : ((windowPrimes W.J).filter fun P => P.1 ∈ bad ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((windowPrimes W.J).filter fun P : Nat.Primes => P.1 ∈ bad) ∪ ((windowPrimes W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((windowPrimes W.J).filter fun P => P.1 ∈ bad ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((windowPrimes W.J).filter fun P : Nat.Primes => P.1 ∈ bad).card : ℝ) +
          (((windowPrimes W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.bad_le]
  · intro P hP hPB
    have hnot : ¬ (P.1 ∈ bad ∨ W.J⁻¹ ^ 2 < err P) := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have hPI := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 hPI.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 hPI.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, hEu, hEp⟩ := exists_hat_sized z ((P : ℕ) ^ n)
    have hhat := (hEp hz0).trans (lifts_hat hB.J_ge hB.log_le hB.t_ge.2.1 hz h2)
    refine ⟨E, by unfold HatAt; exact ⟨hEu, hhat⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E hEu hhat).trans
      (lifts_red ht20 hB.b_ge hB.pow_b (sl.err_nonneg P) hnot.2)

end AbcNumberFields.E.FreeScale.FreeScaleData
