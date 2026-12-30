import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (qT homogenisationEta kap scH homogenisingTowerWeight tau' iQ homogenizationDegree MaxSupportWeight)

private lemma pow_exponent_le_house_lt_pow_succ (hH : HouseLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ expo q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (expo q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold expo
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma logHouse_natCast_pow (hH : HouseLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    lh ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [lh, hh, max_eq_right h1, Real.log_pow]

private lemma maxWeight_X_eq_weight {ι : Type} (w : ι → ℕ) (l : ι) : MaxSupportWeight w (X l : MvPolynomial ι ℤ) = w l := by
  simp [MaxSupportWeight, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem quotientTowerValuesSmall_holds : QuotientTowerValuesSmall := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJ hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < scH k := by simp only [scH]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := pow_exponent_le_house_lt_pow_succ hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hlhx : lh (z (u j)) = Real.log (house (z (u j) : F)) := by rw [lh, max_eq_right h1]
  have hilog : (expo q (z (u j)) : ℝ) * Real.log q ≤ lh (z (u j)) := by
    rw [hlhx, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : lh (z (u j)) - expo q (z (u j)) * Real.log q < Real.log q := by
    rw [hlhx]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨hzl, hτ0, hτ4⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [homogenisedDenominatorExp, homogenisedWeights, tau', homogenisedNumerators, qT, placePoly, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (scH k : ℝ)) * (scH k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (lh (z (u j)) - expo q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ scH k * J := hQ
  · simp only [homogenisedDenominatorExp, homogenisedWeights, tau', homogenisedNumerators, qT, placePoly, Matrix.cons_val_one, Matrix.cons_val_zero, maxWeight_X_eq_weight]
    have hR : (0 : ℝ) < homogenizationDegree n k := by simp only [homogenizationDegree]; push_cast; positivity
    have hiQ : J / (homogenizationDegree n k * Real.log q) ≤ iQ n k q J := Nat.le_ceil _
    have hiQ' : (iQ n k q J : ℝ) < J / (homogenizationDegree n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hkap : (homogenizationDegree n k : ℝ) * τ (u j) ≤ kap n k τ (u j) := Nat.le_ceil _
    have hdiv : J / (homogenizationDegree n k * Real.log q) * Real.log q = J / homogenizationDegree n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (kap n k τ (u j) : ℝ) * homogenisingTowerWeight n k * (scH k * J) =
          kap n k τ (u j) * (J / homogenizationDegree n k + homogenisationEta k * J) := by
        unfold homogenisingTowerWeight; field_simp
      have hb : (iQ n k q J : ℝ) * Real.log q ≤ J / homogenizationDegree n k + homogenisationEta k * J := by
        have := mul_lt_mul_of_pos_right hiQ' hlq
        rw [add_mul, hdiv, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (iQ n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [logHouse_natCast_pow hH hq.one_lt.le]
      have hτJ : τ (u j) * J ≤ kap n k τ (u j) * (iQ n k q J * Real.log q) := by
        have h3 : J / homogenizationDegree n k ≤ iQ n k q J * Real.log q := by
          rw [← hdiv]; exact mul_le_mul_of_nonneg_right hiQ hlq.le
        have h4 : τ (u j) * J = (homogenizationDegree n k * τ (u j)) * (J / homogenizationDegree n k) := by field_simp
        rw [h4]
        exact mul_le_mul hkap h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (expo q (z (u j)) : ℝ) * Real.log q - ((iQ n k q J * kap n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((expo q (z (u j)) : ℝ) * Real.log q - ((iQ n k q J * kap n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ scH k * J := by positivity

end AbcNumberFields.DegreeFree.Homog
