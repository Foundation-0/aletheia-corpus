import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar estimates for the spectral theorem

The two constants `α`, `β` of the convex splitting: `σ(1-σ)^5 ≤ α^5` on `[0, s]`, a bound
`β^5` for the interpolation term, and `α + β ≤ 11/8`.
-/

namespace Green12Spectral

/-- The Hilbert–Schmidt constant, as a function of `C` and `s`. -/
noncomputable def Mf (C s : ℝ) : ℝ := by
  classical
  exact if C ≤ 2 then 1 else (C - 1) * (1 + (C - 2) * s)

theorem hmax (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : σ * (1 - σ) ^ 5 ≤ (59 / 100 : ℝ) ^ 5 := by
  nlinarith [sq_nonneg (σ - 1 / 6), mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (σ ^ 2 - 1 / 36),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (σ - 1 / 6)), pow_nonneg h0 3,
    pow_nonneg (sub_nonneg.2 h1) 3]

theorem hmono (σ t : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ t) (h2 : t ≤ 1 / 6) :
    σ * (1 - σ) ^ 5 ≤ t * (1 - t) ^ 5 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ, 0 ≤ p ∧ t = 1 / 6 - p := ⟨1 / 6 - t, by linarith, by ring⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ σ = 1 / 6 - q := ⟨1 / 6 - σ, by linarith, by ring⟩
  have hpq : p ≤ q := by linarith
  have key : (1 / 6 - p) * (1 - (1 / 6 - p)) ^ 5 - (1 / 6 - q) * (1 - (1 / 6 - q)) ^ 5 =
      (q - p) * (p ^ 5 + p ^ 4 * q + 4 * p ^ 4 + p ^ 3 * q ^ 2 + 4 * p ^ 3 * q + 25 / 4 * p ^ 3 +
        p ^ 2 * q ^ 3 + 4 * p ^ 2 * q ^ 2 + 25 / 4 * p ^ 2 * q + 125 / 27 * p ^ 2 +
        p * q ^ 4 + 4 * p * q ^ 3 + 25 / 4 * p * q ^ 2 + 125 / 27 * p * q + 625 / 432 * p +
        q ^ 5 + 4 * q ^ 4 + 25 / 4 * q ^ 3 + 125 / 27 * q ^ 2 + 625 / 432 * q) := by ring
  have : 0 ≤ (q - p) * (p ^ 5 + p ^ 4 * q + 4 * p ^ 4 + p ^ 3 * q ^ 2 + 4 * p ^ 3 * q +
      25 / 4 * p ^ 3 + p ^ 2 * q ^ 3 + 4 * p ^ 2 * q ^ 2 + 25 / 4 * p ^ 2 * q + 125 / 27 * p ^ 2 +
      p * q ^ 4 + 4 * p * q ^ 3 + 25 / 4 * p * q ^ 2 + 125 / 27 * p * q + 625 / 432 * p +
      q ^ 5 + 4 * q ^ 4 + 25 / 4 * q ^ 3 + 125 / 27 * q ^ 2 + 625 / 432 * q) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- The bound for the interpolation term, for `C > 2`. -/
noncomputable def Bf (s : ℝ) : ℝ := 343 / 1000 * (7 / 10 - s) * (17 / 10 - 2 * s)

theorem hb_big (C s : ℝ) (hC : 2 < C) (hs : 0 ≤ s) (hCs : C * s ≤ 7 / 10) :
    (C * s) ^ 3 * Mf C s * s ≤ Bf s := by
  have h2 : ¬ C ≤ 2 := not_le.mpr hC
  have hMf : Mf C s = (C - 1) * (1 + (C - 2) * s) := by simp [Mf, h2]
  rw [hMf]
  have hs35 : s ≤ 35 / 100 := by nlinarith
  have hP : 0 ≤ C * s - s := by nlinarith
  have e : (C * s) ^ 3 * ((C - 1) * (1 + (C - 2) * s)) * s =
      (C * s) ^ 3 * ((C * s - s) * (1 + C * s - 2 * s)) := by ring
  rw [e]
  have h1 : (C * s) ^ 3 ≤ (7 / 10) ^ 3 := pow_le_pow_left₀ (by positivity) hCs 3
  have h3 : (C * s - s) * (1 + C * s - 2 * s) ≤ (7 / 10 - s) * (17 / 10 - 2 * s) := by
    nlinarith
  have h4 : 0 ≤ (C * s - s) * (1 + C * s - 2 * s) := mul_nonneg hP (by linarith)
  unfold Bf
  calc (C * s) ^ 3 * ((C * s - s) * (1 + C * s - 2 * s))
      ≤ (7 / 10) ^ 3 * ((7 / 10 - s) * (17 / 10 - 2 * s)) :=
        mul_le_mul h1 h3 h4 (by norm_num)
    _ = _ := by ring

theorem Bf_anti (t s : ℝ) (h1 : t ≤ s) (h2 : s ≤ 35 / 100) : Bf s ≤ Bf t := by
  unfold Bf; nlinarith

/-- Data for one interval of `s`. -/
theorem interval (C s t0 t1 α β : ℝ) (hC : 2 < C) (hs : 0 ≤ s) (hCs : C * s ≤ 7 / 10)
    (h0 : t0 ≤ s) (h1 : s ≤ t1) (_ht0 : 0 ≤ t0) (ht1 : t1 ≤ 1 / 6)
    (hα : t1 * (1 - t1) ^ 5 ≤ α ^ 5) (hβ : Bf t0 ≤ β ^ 5) :
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ s → σ * (1 - σ) ^ 5 ≤ α ^ 5) ∧
      (C * s) ^ 3 * Mf C s * s ≤ β ^ 5 := by
  have hs35 : s ≤ 35 / 100 := by nlinarith
  refine ⟨fun σ hσ hσs => ?_, ?_⟩
  · exact (hmono σ t1 hσ (hσs.trans h1) ht1).trans hα
  · exact (hb_big C s hC hs hCs).trans ((Bf_anti t0 s h0 hs35).trans hβ)

/-- The scalar data used in the spectral theorem. -/
theorem scalar_data (C s : ℝ) (hC : 1 ≤ C) (hs : 0 ≤ s) (hCs : C * s ≤ 7 / 10) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β ≤ 11 / 8 ∧
      (∀ σ : ℝ, 0 ≤ σ → σ ≤ s → σ * (1 - σ) ^ 5 ≤ α ^ 5) ∧
      (C * s) ^ 3 * Mf C s * s ≤ β ^ 5 := by
  have hs7 : s ≤ 7 / 10 := by nlinarith
  by_cases hC2 : C ≤ 2
  · refine ⟨59 / 100, 76 / 100, by norm_num, by norm_num, by norm_num,
      fun σ h0 h1 => hmax σ h0 (by linarith), ?_⟩
    have hM : Mf C s = 1 := by simp [Mf, hC2]
    rw [hM]
    have h1 : (C * s) ^ 3 ≤ (7 / 10) ^ 3 := pow_le_pow_left₀ (by positivity) hCs 3
    nlinarith [mul_le_mul h1 hs7 hs (by norm_num : (0 : ℝ) ≤ (7 / 10) ^ 3)]
  · have hC' : 2 < C := not_le.mp hC2
    have hs35 : s ≤ 35 / 100 := by nlinarith
    by_cases hsa : s ≤ 1 / 50
    · obtain ⟨a, b⟩ := interval C s 0 (1 / 50) (449 / 1000) (209 / 250) hC' hs hCs hs hsa
        le_rfl (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨449 / 1000, 209 / 250, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsb : s ≤ 2 / 50
    · obtain ⟨a, b⟩ := interval C s (1 / 50) (2 / 50) (101 / 200) (207 / 250) hC' hs hCs
        (by linarith) hsb (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨101 / 200, 207 / 250, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsc : s ≤ 3 / 50
    · obtain ⟨a, b⟩ := interval C s (2 / 50) (3 / 50) (67 / 125) (819 / 1000) hC' hs hCs
        (by linarith) hsc (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨67 / 125, 819 / 1000, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsd : s ≤ 4 / 50
    · obtain ⟨a, b⟩ := interval C s (3 / 50) (4 / 50) (139 / 250) (81 / 100) hC' hs hCs
        (by linarith) hsd (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨139 / 250, 81 / 100, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hse : s ≤ 5 / 50
    · obtain ⟨a, b⟩ := interval C s (4 / 50) (5 / 50) (71 / 125) (4 / 5) hC' hs hCs
        (by linarith) hse (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨71 / 125, 4 / 5, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsf : s ≤ 6 / 50
    · obtain ⟨a, b⟩ := interval C s (5 / 50) (6 / 50) (72 / 125) (791 / 1000) hC' hs hCs
        (by linarith) hsf (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨72 / 125, 791 / 1000, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsg : s ≤ 7 / 50
    · obtain ⟨a, b⟩ := interval C s (6 / 50) (7 / 50) (581 / 1000) (781 / 1000) hC' hs hCs
        (by linarith) hsg (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨581 / 1000, 781 / 1000, by norm_num, by norm_num, by norm_num, a, b⟩
    by_cases hsh : s ≤ 1 / 6
    · obtain ⟨a, b⟩ := interval C s (7 / 50) (1 / 6) (583 / 1000) (193 / 250) hC' hs hCs
        (by linarith) hsh (by norm_num) (by norm_num) (by norm_num) (by unfold Bf; norm_num)
      exact ⟨583 / 1000, 193 / 250, by norm_num, by norm_num, by norm_num, a, b⟩
    · refine ⟨59 / 100, 76 / 100, by norm_num, by norm_num, by norm_num,
        fun σ h0 h1 => hmax σ h0 (by linarith), ?_⟩
      have := hb_big C s hC' hs hCs
      have h2 : Bf s ≤ Bf (1 / 6) := Bf_anti _ _ (by linarith) hs35
      refine this.trans (h2.trans ?_)
      unfold Bf; norm_num

end Green12Spectral
