import AbcConjecture.NumberFields.Effective.FreeScale.KappaBounds
import AbcConjecture.NumberFields.Effective.FreeScale.Lifts
import AbcConjecture.NumberFields.Effective.FreeScale.CurveBound
import AbcConjecture.NumberFields.Effective.FreeScale.ZetaLaws
import AbcConjecture.NumberFields.Effective.FreeScale.LevelExistence
import AbcConjecture.NumberFields.Effective.ScaleStructure.CurveBound
import AbcConjecture.NumberFields.Effective.ScaleStructure.IntervalPrimes

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem big_of {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ ExponentBound₂ M n ≤ J) (hlog : Real.log J ≤ t) :
    Big n (bW M n) (ScaleConstant₂ M n) c₀ J t ∧ ∀ k ≤ ExponentBound₂ M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ mW M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mW M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have m3 : (M : ℝ) ≤ mW M n := Nat.cast_le.2 (le_max_right _ _)
  have cube : (mW M n : ℝ) + 1 ≤ ((mW M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mW M n : ℝ) + 1) ≤ t := by linarith
  have t20 : (20 : ℝ) ≤ t := by linarith
  have pw : ∀ k ≤ ExponentBound₂ M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ ScaleConstant₂ M n ≤ J := pw _ (by unfold ExponentBound₂; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have Ct : (ScaleConstant₂ M n : ℝ) ≤ t :=
    calc (ScaleConstant₂ M n : ℝ) ≤ ScaleConstant₂ M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ ScaleConstant₂ M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hlog
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨hlog, t20.trans (by simpa using pw 1 (by unfold ExponentBound₂; omega)), by unfold bW; omega,
    ⟨Ct, by linarith, by nlinarith⟩, hC, pw _ (by unfold ExponentBound₂; omega)⟩, pw⟩

theorem exists_lev {A : Arith} (d : Degree A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.HeightLaws c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((mW M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ ExponentBound₂ M n ≤ J) (hlog : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : Lev d n, Num S (bW M n) J t ∧ Big n (bW M n) (ScaleConstant₂ M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, pw⟩ := big_of hM hT hK hlog
  have m1 : n ≤ mW M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m2 : 10 ≤ mW M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have m4 : (2 : ℝ) ≤ (mW M n : ℝ) := by exact_mod_cast (show 2 ≤ mW M n by omega)
  have m5 : c₀ ≤ (mW M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have t20 : (20 : ℝ) ≤ t := by linarith [hB.t_ge.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := AbcNumberFields.LiftsT.liftsAt d hc (b := bW M n) (c := cW n) le_rfl m1 m2 m4 m5 le_rfl le_rfl hT
    (pw _ (by unfold ExponentBound₂; omega)) hlog
  have small : 3 * eta t < 1 - 1 / 2 := by
    have : eta t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t20) 2
    linarith
  obtain ⟨ζ, ζ', tiled, beside⟩ := exists_tiled_beside (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_ge])
    (by linarith) small (pw _ (by unfold ExponentBound₂; omega)) (by linarith [hB.J_ge]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := FreeScaleData.existsLevOf (AbcNumberFields.E.ScaleData.IntervalPrimes.levWinOf AbcNumberFields.E.ScaleData.IntervalPrimes.winCard)
    (FreeScaleData.levLiftsOf FreeScaleData.scaleSumLifts_holds) (FreeScaleData.levCbOf AbcNumberFields.E.ScaleData.curveTile) FreeScaleData.levZeta FreeScaleData.KappaBounds.kapNum
    ⟨bW M n, ScaleConstant₂ M n, c₀, J, t, hc, hB, ζ, ζ', tiled, beside⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end AbcNumberFields.E.FreeScale
