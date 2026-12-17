/- Reading edition
Bounds the combined four-point error terms by 777n³ log(2n) for n = 3R0 + R1 and assembles
the four-point abc bound.
-/

module

public import P.Auxiliary.C.CubicLogarithmicConstantBound
public import P.Auxiliary.T.ThreeBranchUnimodularInterpolationSetup
public import P.Auxiliary.F.FourPointHeightHypotheses
public import P.Auxiliary.I.IntegerStepCodimensionProfiles
public import P.Auxiliary.G.GeometricRowVolumeBound
public import P.ZeroEstimates.P.ProductSectionEvaluationBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem four_point_error_le_cubic_log {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + sizeLogCost (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * sizeLogCost (4 * R₀ + 3)) +
        3 * sizeLogCost ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have hFourLeN : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hFourLeN
  have hOneLeRZero2 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hOneLeROne2 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have hLogTwoRNonneg : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_double_product_le_twice_log (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := FourPointHeights.eventually_error_le_mul_scale (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have hErrorRadius := FourPointHeights.eventually_error_le_mul_scale (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have hErrorN := FourPointHeights.eventually_error_le_mul_scale (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have hLogTwoNNonneg : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans hLogTwoNonneg hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have hLogCostLeA : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hLogTwoNNonneg
    linarith
  have hLogCostLeB : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hLogTwoNNonneg
    linarith
  have hRadiusCostLe : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * sizeLogCost (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have hCostLe : 160 * (R₀ : ℝ) ^ 2 * X + 3 * sizeLogCost (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at hErrorRadius; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX hLogTwoRNonneg (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hCostLe (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have hNSqLeNCube : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hLogTwoNNonneg
    linarith
  push_cast at m1 hErrorN
  nlinarith

theorem fourPointAbcBound_of_le {C : ℝ} (hC : 777 ≤ C) : d.FourPointAbcBound C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : FourPointHeights.FourPointHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have hTotalRadius := h.degree2
  have hcAux8 := h.threeBranch_totalRadius
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hOneLeA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have hIntZero : LocalModels.IsIntegerStep (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have hHeightBound := DegreeEstimates2.degree_tower_le d (hfin 0) hIntZero hca
  have hLogAbsDiv : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [hLogAbsDiv] at hHeightBound
  have hb := h.le_ack_five_factorial_add d hHeightBound
  have hab' := h.four_point_height_bound d (disjointPrimeEvaluationBound_of_ge d (le_refl 200))
  have hg := SupportReduction.adjustedDegree_sections_large_degree h.threeBranchSupportData d ν (show 2 * h.threeBranchSupportData.degree2 ≤ 2 * E.degree2 by rw [hcAux8, hTotalRadius]; omega)
  have hH : h.threeBranchSupportData.H = 1 := rfl
  have h3 : ∑ v, -d.adjustedD ν (h.threeBranchSupportData.z v) = -(d.adjustedD ν (E.z 0) + d.adjustedD ν (E.z 1) + d.adjustedD ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := four_point_error_le_cubic_log hR₀ hR₁ hTotalRadius
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have hLogCMulBound : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.degree2 : ℝ) ^ 3 * Real.log (2 * E.degree2) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.degree2 : ℝ)) = ((2 * E.degree2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have hMulLogLe := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end ZeroEstimates.BoxEstimates
