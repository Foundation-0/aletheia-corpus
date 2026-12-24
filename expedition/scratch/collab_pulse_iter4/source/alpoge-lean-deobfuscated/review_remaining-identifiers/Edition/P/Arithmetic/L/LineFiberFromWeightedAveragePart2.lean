/- Reading edition
Combines a rational model for weighted combinations with the line average estimate and
absorbs the remaining errors into the induction error bound.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex shiftedStep)
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow residueRatio)

namespace fiberApproxOfModelAndAverage

theorem half_le_lo {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem normalization_error_le_half {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ inductionError t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_le_lo t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ inductionError t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [inductionError, pow_succ, div_eq_mul_inv]
    gcongr
  have hPowLe : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have hSmall : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have hThirtyOne : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end fiberApproxOfModelAndAverage

open fiberApproxOfModelAndAverage in
theorem approximate_fibre : fiberApproxOfModelAndAverage := by
  intro hWidthParams hSaturated hProjBound K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hFAux hj hQ hLogLt he₁ he₂ hDBound hNondeg
  obtain ⟨h, hhSpec, good⟩ := hSaturated U hA hW hj hQ hLogLt he₁ he₂ hDBound hNondeg
  obtain ⟨hT, hOkSecond, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tOfScale s := (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans hT
  have hl : tOfScale s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hOkSecond
  have hLamOne : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (etaOfScale s) s.lam := half_le_lo (by linarith) (by linarith)
  have hTwoLe : (2 : ℝ) ≤ total_layout_size_le (tOfScale s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + ceilSeventhPower (tOfScale s) / 2)
  have hLoPos : (0 : ℝ) < lo (etaOfScale s) s.lam := by linarith
  have hOneLeProd : 1 ≤ (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam := by nlinarith
  have coe : (((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le]
  have hProdNe : total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ • h,
    (hhSpec.smul hA (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hOneLeProd)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := hProjBound (𝒮 p) (Q : ℤ) (hWidthParams hW p) (hFAux p) hj (U.exists_uniform_multiplier_of_lifts p)
    have hSizeNe : total_layout_size_le (tOfScale s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hTwoLe
      linarith
    set Z := fiberInterpInt p.1 (negatedNodeIndex (ceilSeventhPower (tOfScale s) + 2)) (fun v => exists_rounded_average v • U.x p v) Q
    set b := (𝒮 p).T.interpolated j 1 (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : total_layout_size_le (tOfScale s) • joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).pushforward b = (total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam)⁻¹ • (𝒮 p).pushforward ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b) := by
      rw [TowerTransport.pushforward_smul, smul_smul, inv_mul_cancel₀ hProdNe, one_smul]
    have d2 : dist ((𝒮 p).pushforward Z) ((𝒮 p).pushforward ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b)) ≤
        total_layout_size_le (tOfScale s) * (3 * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) + (tOfScale s)⁻¹ ^ 8)) := by
      rw [← e0, TowerTransport.dist_pushforward]
      calc dist Z _ = dist (total_layout_size_le (tOfScale s) • (total_layout_size_le (tOfScale s))⁻¹ • Z) (total_layout_size_le (tOfScale s) • joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hSizeNe, one_smul]
        _ = total_layout_size_le (tOfScale s) * dist ((total_layout_size_le (tOfScale s))⁻¹ • Z) (joinedRays (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := MetricCone.dist_smul_smul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := normalization_error_le_half ht hl
    have hEtaEq : etaOfScale s = (tOfScale s)⁻¹ ^ 2 := rfl
    rw [← hEtaEq] at key
    rw [ArithmeticModel.reduce_smul, e1, MetricCone.dist_smul_smul, coe]
    have hTri := dist_triangle (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z) ((𝒮 p).pushforward ((total_layout_size_le (tOfScale s) * lowerScaleNN (etaOfScale s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have hFourteen : 14 = lo (etaOfScale s) s.lam * (14 / lo (etaOfScale s) s.lam) := by field_simp
    have hSizePos : (0 : ℝ) < total_layout_size_le (tOfScale s) := by linarith
    have hsum : dist (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z) + total_layout_size_le (tOfScale s) * (3 * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) + (tOfScale s)⁻¹ ^ 8)) ≤
        (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (ε₁ + ε₂ + 7 / 2 * inductionError (tOfScale s)) := by
      have hp' : dist (A.reduceFiltration p.1 h) ((𝒮 p).pushforward Z) ≤ total_layout_size_le (tOfScale s) * (lo (etaOfScale s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [hFourteen] at hp'
      have : (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (14 / lo (etaOfScale s) s.lam + 3 * (tOfScale s)⁻¹ ^ 8) ≤
          (total_layout_size_le (tOfScale s) : ℝ) * lo (etaOfScale s) s.lam * (inductionError (tOfScale s) / 2) := by gcongr
      nlinarith
    linarith

end ArithmeticCore.E.PrimeLifting
