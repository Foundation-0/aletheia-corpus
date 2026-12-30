import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements

namespace AbcNumberFields.D

theorem le_fieldConst_mul (c1 c3 c5 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) ∧
    Q ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) ∧
    (c3 a N d + c5 a N d) * (c1 a N d + 1) ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) ∧
    2 * (2 * n0 a N + 1) * c1 a N d ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) := by
  unfold fieldConst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (c3 a N d + c5 a N d) * (c1 a N d + 1) ≤ (c3 a N d + c5 a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (c3 a N d + c5 a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * n0 a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * n0 a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * n0 a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem degree_constant_lower_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * kD a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * kD a N d := by
  unfold kD kP
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ n0 a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hmax1 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (n0 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (n0 a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (n0 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (n0 a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem heightNumbers (c1 c3 c5 : ℕ → ℕ → ℕ → ℕ) : HeightNumbers c1 c3 c5 := by
  intro a N d J₀ Q ha hN hd X h lx lE hX norms_le_uniformBound hlo hup hlE
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := le_fieldConst_mul c1 c3 c5 a N d J₀ Q
  obtain ⟨s1, s2⟩ := degree_constant_lower_bounds ha hN hd
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hX0) norms_le_uniformBound
  have e1 := below _ k1
  have e2 := below _ k2
  have e3 := below _ k3
  have e4 := below _ k4
  have e5 := below _ k5
  have e6 := below _ k6
  push_cast at e1 e2 e3 e4 e5 e6
  have hma : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have hmd : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have hkpos : 0 < kD a N d := by unfold kD kP; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (kD a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (kD a N d : ℝ) := by
    exact_mod_cast s2
  have rma : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast hma
  have rmd : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast hmd
  have ra : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have rd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) < (kD a N d : ℝ) := by exact_mod_cast hkpos
  have hn1 : ((n0 a N + 1 : ℕ) : ℝ) = (n0 a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (kD a N d : ℝ)
  set n : ℝ := (n0 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hcX0 : 0 ≤ c * X := mul_nonneg hc0 hX0
  have hcX : c * X + X < h := by linarith
  have hh0 : 0 < h := by linarith
  have hm10 : 10 ≤ m := by linarith
  have hJ : 0 < m * h := mul_pos (by linarith) hh0
  have hmh : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right hm10 hh0.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hJ, ?_, ?_, ?_, div_nonneg (by linarith) hJ.le, div_mul_cancel₀ _ hJ.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ hJ]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right rma hh0.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right rmd hh0.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left e6.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have key2 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hk0 hJ]
      have := mul_le_mul_of_nonneg_right key hk0.le
      have := mul_le_mul_of_nonneg_right r1 hh0.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((c3 a N d : ℝ) + c5 a N d) * (1 + c * X) ≤ ((c3 a N d : ℝ) + c5 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have f3 := mul_le_mul_of_nonneg_right r2 hh0.le
    linarith

end AbcNumberFields.D
