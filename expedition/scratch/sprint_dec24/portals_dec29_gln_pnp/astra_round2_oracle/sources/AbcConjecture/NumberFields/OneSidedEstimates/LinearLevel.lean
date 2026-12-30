import AbcConjecture.NumberFields.OneSidedEstimates.Main
import AbcConjecture.NumberFields.Effective.FreeScale.Main

noncomputable section
namespace AbcNumberFields.OneSided
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone E E.FreeScale E.LiftsS

theorem big_of_linear {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJ : t ^ (linearOrder n * 530) ≤ J)
    (hlog : Real.log J ≤ t) : Big n (linearOrder n) (linearOrder n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ mW 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mW 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have m2 : 2000 ≤ mW 2000 n := le_max_right _ _
  have cube : (mW 2000 n : ℝ) + 1 ≤ ((mW 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have pw : ∀ k ≤ linearOrder n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJ
  have tJ : t ≤ J := by simpa using pw 1 (by unfold linearOrder; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (linearOrder n * 530) ≤ J := hJ
  have Ct : ((linearOrder n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((linearOrder n * 530 : ℕ) : ℝ) ≤ (linearOrder n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (linearOrder n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hlog
  exact ⟨hlog, by linarith, by unfold linearOrder; omega, ⟨Ct, by linarith, by nlinarith⟩, hC,
    pw _ (by unfold linearOrder; omega)⟩

theorem log_le_of_depth {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJ : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ mW 2000 n := Nat.cast_nonneg _
  have cube : (1 : ℝ) ≤ ((mW 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have l0 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJ)
  have pw : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem linearLevelOf : LinearLevelOf := by
  intro hL A d hc n J t 𝔖 hn hT hJ hdep h𝔖 card
  have hB := big_of_linear hT hJ (log_le_of_depth hn hT hJ hdep)
  have t20 : (20 : ℝ) ≤ t := by linarith [hB.t_ge.2.1, Nat.cast_nonneg (α := ℝ) n]
  have pw : ∀ k ≤ linearOrder n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJ
  have lifts := hL d hc n J t hn hT hB.pow_C hdep
  have small : 3 * FreeScale.eta t < 1 - 1 / 2 := by
    have : FreeScale.eta t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t20) 2
    linarith
  obtain ⟨ζ, ζ', tiled, beside⟩ := exists_tiled_beside (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_ge])
    (by linarith) small (pw _ (by unfold linearOrder; omega)) (by linarith [hB.J_ge]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := FreeScale.FreeScaleData.existsLevOf (AbcNumberFields.E.ScaleData.IntervalPrimes.levWinOf AbcNumberFields.E.ScaleData.IntervalPrimes.winCard)
    (FreeScale.FreeScaleData.levLiftsOf FreeScale.FreeScaleData.scaleSumLifts_holds) (FreeScale.FreeScaleData.levCbOf AbcNumberFields.E.ScaleData.curveTile)
    FreeScale.FreeScaleData.levZeta FreeScale.FreeScaleData.KappaBounds.kapNum
    ⟨linearOrder n, linearOrder n * 530, 2000, J, t, hc, hB, ζ, ζ', tiled, beside⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end AbcNumberFields.OneSided
