import Ising.Shared.Strips.Slices.StripLayers
import Ising.Shared.DifferentialEquations.Linear.WronskianDvd
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Analysis.PowerSeries.LogSubstMul

/-!
# The increments of `log Z` of a strip stabilise coefficientwise
-/

namespace Ising3D

/-- The strip vector has constant coefficient `1` at `∅`. -/
theorem constantCoeff_stripVec_empty (W W' L : ℕ) :
    MvPolynomial.constantCoeff (stripVec W W' L ∅) = 1 := by
  rw [← htPolynomial_box_eq_stripVec]
  exact constantCoeff_htPolynomial _

/-- Off the empty layer `S = ∅`, the transfer kernel is divisible by `X₀`. -/
theorem X_dvd_transferKernel (W W' : ℕ) (S' S : Finset Site) (hS : S ≠ ∅) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ∣ transferKernel W W' S' S :=
  (dvd_pow_self _ (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hS))).mul_left _

/-- The defining recursion of the strip vector. -/
theorem stripVec_succ_eq_sum (W W' L : ℕ) (S' : Finset Site) :
    stripVec W W' (L + 1) S' =
      ∑ S ∈ (crossSection W W').powerset, transferKernel W W' S' S * stripVec W W' L S := by
  rw [stripVec]

/-- Cross products of consecutive strip vectors are divisible by `X₀ ^ L`. -/
theorem X_pow_dvd_stripVec_cross (W W' L : ℕ) (S S' : Finset Site) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ L ∣
      stripVec W W' (L + 1) S * stripVec W W' L S' -
        stripVec W W' L S * stripVec W W' (L + 1) S' := by
  classical
  exact pow_dvd_wronskian (crossSection W W').powerset ∅ _ (transferKernel W W')
    (fun i j _ hj ↦ X_dvd_transferKernel W W' i j hj) (stripVec W W')
    (fun L i ↦ stripVec_succ_eq_sum W W' L i) L S S'

/-- `Z_{L+2} Z_L - Z_{L+1}²` is divisible by `X₀ ^ (L + 1)`. -/
theorem X_pow_succ_dvd_stripVec_sq (W W' L : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ (L + 1) ∣
      stripVec W W' (L + 2) ∅ * stripVec W W' L ∅ - stripVec W W' (L + 1) ∅ ^ 2 := by
  classical
  exact pow_succ_dvd_sq_sub (crossSection W W').powerset ∅ _ (transferKernel W W')
    (fun i j _ hj ↦ X_dvd_transferKernel W W' i j hj) (stripVec W W')
    (fun L i ↦ stripVec_succ_eq_sum W W' L i) L

/-- If `X_s ^ N ∣ Y` with `N > 0`, then `log (1 + Y)` has no monomial of `X_s`-degree
below `N`. -/
theorem coeff_log_subst_eq_zero_of_X_pow_dvd {σ : Type*} (s : σ) {Y : MvPowerSeries σ ℚ}
    {N : ℕ} (hN : 0 < N) (hY : (MvPowerSeries.X s : MvPowerSeries σ ℚ) ^ N ∣ Y)
    (n : σ →₀ ℕ) (hn : n s < N) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst Y) = 0 := by
  have hY0 : MvPowerSeries.constantCoeff Y = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact MvPowerSeries.X_pow_dvd_iff.mp hY 0 (by simpa using hN)
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY0)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [MvPowerSeries.X_pow_dvd_iff.mp (hY.trans (dvd_pow_self Y hd.ne')) n hn, smul_zero]

/-- The second difference in the length of `log Z` of a strip vanishes at every monomial of
`X₀`-degree at most `L`. -/
theorem coeff_htLog_strip_second_difference (W W' L : ℕ) (n : Fin 3 →₀ ℕ) (hn : n 0 ≤ L) :
    MvPowerSeries.coeff n (htLog (box ![L + 2, W, W'])) +
        MvPowerSeries.coeff n (htLog (box ![L, W, W'])) =
      2 * MvPowerSeries.coeff n (htLog (box ![L + 1, W, W'])) := by
  let φ : MvPolynomial (Fin 3) ℤ →+* MvPowerSeries (Fin 3) ℚ :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom ℚ))
  have hZ : ∀ i, htLog (box ![i, W, W']) =
      (PowerSeries.log ℚ).subst (φ (stripVec W W' i ∅) - 1) := by
    intro i
    rw [htLog, htPolynomial_box_eq_stripVec]
    rfl
  have hc : ∀ i, MvPowerSeries.constantCoeff (φ (stripVec W W' i ∅)) = 1 := by
    intro i
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [φ, ← MvPolynomial.constantCoeff_eq, constantCoeff_stripVec_empty]
  have hX : φ (MvPolynomial.X 0) = MvPowerSeries.X 0 := by simp [φ]
  obtain ⟨q, hq⟩ := X_pow_succ_dvd_stripVec_sq W W' L
  have hq' := congrArg φ hq
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hX] at hq'
  rw [hZ, hZ, hZ]
  have hA := hc (L + 1)
  have hB := hc (L + 2)
  have hC := hc L
  generalize φ (stripVec W W' (L + 1) ∅) = A at hq' hA ⊢
  generalize φ (stripVec W W' (L + 2) ∅) = B at hq' hB ⊢
  generalize φ (stripVec W W' L ∅) = C at hq' hC ⊢
  generalize φ q = Q at hq'
  have hAA : MvPowerSeries.constantCoeff (A * A) = 1 := by rw [map_mul, hA, one_mul]
  have hAA0 : MvPowerSeries.constantCoeff (A * A) ≠ 0 := by rw [hAA]; exact one_ne_zero
  have hBC : B * C = A * A * (B * C * (A * A)⁻¹) := by
    rw [mul_comm (A * A), mul_assoc, MvPowerSeries.inv_mul_cancel _ hAA0, mul_one]
  have hE1 : B * C * (A * A)⁻¹ - 1 = MvPowerSeries.X 0 ^ (L + 1) * (Q * (A * A)⁻¹) := by
    rw [← mul_assoc, ← hq', sub_mul, sq, MvPowerSeries.mul_inv_cancel _ hAA0]
  have hE : MvPowerSeries.constantCoeff (B * C * (A * A)⁻¹) = 1 := by
    rw [map_mul, map_mul, hB, hC, MvPowerSeries.constantCoeff_inv, hAA]
    simp
  have key := log_subst_mul B C hB hC
  rw [hBC, log_subst_mul _ _ hAA hE, log_subst_mul A A hA hA] at key
  have h0 := coeff_log_subst_eq_zero_of_X_pow_dvd 0 (Nat.succ_pos L) ⟨_, hE1⟩ n
    (Nat.lt_succ_of_le hn)
  rw [← map_add, ← key, map_add, map_add, h0]
  ring

end Ising3D
