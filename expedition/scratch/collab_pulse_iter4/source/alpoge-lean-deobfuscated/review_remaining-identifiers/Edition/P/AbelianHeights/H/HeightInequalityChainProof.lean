/- Reading edition
Proves elementary polynomial comparisons in s, g and k such as g·k ≤ (s+1)² and uses them
to verify the real height inequality chain by linear arithmetic.
-/

module
public import P.AbelianHeights.H.HeightGapAuxiliaryStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open ArithmeticCore.V.Vojta

private theorem succ_pow_bounds {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ (s + 1) ^ 2 ∧ 1 ≤ (s + 1) ^ 3 ∧ s + 1 ≤ (s + 1) ^ 3 ∧
    s ^ 2 ≤ (s + 1) ^ 3 ∧ s ^ 3 ≤ (s + 1) ^ 3 := by
  have h1 : 1 ≤ s + 1 := by linarith
  have h2 : s ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact ⟨le_self_pow₀ h1 (by norm_num), one_le_pow₀ h1, le_self_pow₀ h1 (by norm_num), h2.trans h3,
    pow_le_pow_left₀ hs (by linarith) 3⟩

private theorem auxiliary_square_bounds {g k s : ℝ} (hk : 0 ≤ k) (hkLeG2 : k ≤ g) (hgs : g ≤ s) :
    g * k ≤ (s + 1) ^ 2 ∧ g * s ≤ (s + 1) ^ 2 ∧ g ≤ (s + 1) ^ 2 ∧ g * (1 + g - k) ≤ (g + 1) ^ 2 ∧
      g ≤ (g + 1) ^ 2 ∧ g + 2 ≤ 2 * (g + 1) ^ 2 ∧ g * s ^ 2 ≤ s ^ 3 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
public theorem height_inequality_chain_holds : heightInequalityChain := by
  intro s baseChangeSubmodule g n k k₁ m c e d' X projectorPairDet crossTerm hπ hG hD hW hkLeG2 hgs hns hsK hc he hd hX hDEstimate h1 h2 h3 h4 h5 hValArchBounds
  have hkLeReal : (k : ℝ) ≤ g := by exact_mod_cast hkLeG2
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast hgs
  have hnLeS : (n : ℝ) ≤ s := by exact_mod_cast hns
  have hCubeLe6 : 8 * ((s : ℝ) + 1) ^ 3 ≤ baseChangeSubmodule := by exact_mod_cast hsK
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set ε : ℝ := 1 / (goodConditionParameter g n + 1 : ℝ) with hε
  set u : ℝ := 1 / (n + 1 : ℝ) with hu
  have hε0 : 0 < ε := by positivity
  have hu0 : 0 < u := by positivity
  set δ : ℝ := 1 / (baseChangeSubmodule + 1 : ℝ) with hδ
  have hDeltaPos : 0 < δ := by positivity
  obtain ⟨hgk, hgBound, hg2, hgg, hgg', hGapBound3, hFirstBound⟩ := auxiliary_square_bounds hkNonneg hkLeReal hgs'
  obtain ⟨hsq, hSecondBound, hBBound, hTagCapacity, hFirstIndexCard⟩ := succ_pow_bounds (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have hEpsMul : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 1 := by
    rw [hε]; unfold goodConditionParameter; push_cast; field_simp
  have hDeltaMul : δ * (baseChangeSubmodule + 1) = 1 := by rw [hδ]; field_simp
  have hum : u * (n + 1) = 1 := by rw [hu]; field_simp
  have h2' : hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + crossTerm) * δ + c := by
    rw [hδ, mul_one_div]; exact h2
  have hHGBound : hG ≤ ((m + 1 + δ) * X + projectorPairDet + c) * e := (div_le_iff₀ (by linarith)).1 h3
  have hEpsSmall : ε * (g + 1) ^ 2 * (n + 1) ≤ 1 / 100 := by
    have e2 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 100 * (ε * (g + 1) ^ 2 * (n + 1)) + ε := by ring
    linarith
  have hEpsBound13 : ε * (g + 1) ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_right hEpsSmall hu0.le
    have e1 : ε * (g + 1) ^ 2 * (n + 1) * u = ε * (g + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have hDeltaCube : δ * (8 * ((s : ℝ) + 1) ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hCubeLe6 hDeltaPos.le
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s + 1 := by linarith
  have hDeltaSq : δ * ((s : ℝ) + 1) ^ 2 ≤ u / 8 := by
    have a : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ 1 / 8 := by
      have b : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ δ * ((s : ℝ) + 1) ^ 2 * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : δ * ((s : ℝ) + 1) ^ 2 * (s + 1) = δ * (8 * ((s : ℝ) + 1) ^ 3) / 8 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right a hu0.le
    have e1 : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) * u = δ * ((s : ℝ) + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hDeltaLin : δ * ((s : ℝ) + 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq hDeltaPos.le
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 hDeltaPos.le
    linarith
  have hsDeltaLe : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hDeltaPos.le
  have hsδ : (s : ℝ) * δ ≤ 1 / 8 := by linarith
  have hKDelta : (k : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonneg_right (hkLeReal.trans hgs') hDeltaPos.le
  have hkDeltaLe : (k : ℝ) * δ ≤ 1 / 8 := by linarith
  have hEpsGLe : ε * (g + 2) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left hGapBound3 hε0.le
    linarith
  have hEpsGkLe : ε * (1 + g - k) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + g - k ≤ g + 2) hε0.le
    linarith
  have hε2 : ε ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ g + 2) hε0.le
    linarith
  have s1 : 2 * hπ ≤ e * X * (2 * k + k * δ + ε) + k * e * projectorPairDet + k * e * c + c * d' := by
    have := mul_le_mul_of_nonneg_left hHGBound hkNonneg
    linarith
  have s2 : (k + 2 - ε * (1 + g - k)) * (e * X) ≤ hπ + (hπ + e * X + crossTerm) * δ + c + (1 + g - k) * s * d' := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ g - k)
    linarith
  have hMainIneq : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X ≤ ((1 + δ) * k + 2 * δ * s) * projectorPairDet + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
    have a := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have b := mul_le_mul_of_nonneg_left hValArchBounds hDeltaPos.le
    have hcd : c * d' ≤ c * s := mul_le_mul_of_nonneg_left hd hc
    have hcdLe : (1 + δ) * (c * d') ≤ (1 + δ) * (c * s) := mul_le_mul_of_nonneg_left hcd (by linarith)
    have hGsdLe : (1 + g - k) * s * d' ≤ (1 + g) * s * s := by
      have : (1 + g - k) * s * d' ≤ (1 + g - k) * s * s :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Nat.cast_nonneg s))
      have h2 : ((1 : ℝ) + g - k) * s * s ≤ (1 + g) * s * s := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + g - k ≤ 1 + g) (by positivity : (0 : ℝ) ≤ s * s)
        linarith
      linarith
    have key : e * ((4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X) ≤ e * (((1 + δ) * k + 2 * δ * s) * projectorPairDet + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s)) := by
      have hDeltaXLe : 2 * δ * s * X ≤ 2 * δ * s * (e * X) := by
        have : X ≤ e * X := by have := mul_le_mul_of_nonneg_right he hX; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hDeltaProjLe : 2 * δ * s * projectorPairDet ≤ 2 * δ * s * (e * projectorPairDet) := by
        have : projectorPairDet ≤ e * projectorPairDet := by have := mul_le_mul_of_nonneg_right he hDEstimate; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hSumBound24 : (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s ≤
          e * ((1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
        have : 0 ≤ (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s := by positivity
        have := mul_le_mul_of_nonneg_right he this
        linarith
      linarith
    exact le_of_mul_le_mul_left key (by linarith)
  have hMixedLe : (1 + δ) * (k * δ + ε) ≤ 9 / 8 * (1 / 8 + 1 / 50) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hThreeLe5 : 3 ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have f1 : (g : ℝ) * (ε * (1 + g - k)) ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg hε0.le
    linarith
  have hgEpsLe : (g : ℝ) * ε ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg' hε0.le
    linarith
  have f2 : (g : ℝ) * (k * δ) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgk hDeltaPos.le
    linarith
  have hgDeltaLe : (g : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg2 hDeltaPos.le
    linarith
  have hgDeltaSLe : (g : ℝ) * (δ * s) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgBound hDeltaPos.le
    linarith
  have hgMixedLe : (g : ℝ) * ((1 + δ) * (k * δ + ε)) ≤ 9 / 8 * (g * (k * δ) + g * ε) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 9 / 8)
      (by positivity : (0 : ℝ) ≤ g * (k * δ + ε))
    linarith
  have hsDeltaSqLe : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hDeltaPos.le
    linarith
  have hMulU := mul_le_mul_of_nonneg_left hThreeLe5 hu0.le
  have hCoeffIneq : 2 * ((1 + δ) * k + 2 * δ * s) ≤ ((g : ℝ) / 2 + u) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    linarith only [hkLeReal, f1, f2, hgDeltaLe, hgDeltaSLe, hgEpsLe, hgMixedLe, hsDeltaSqLe, hMulU, hDeltaSq, hKDelta, hu0]
  have hK1 : 0 ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by positivity
  have hRK : 2 * ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    have a : ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by
      have hkcLe : (k : ℝ) * c ≤ s * c := mul_le_mul_of_nonneg_right (hkLeReal.trans hgs') hc
      have hKCSumLe : (1 + δ) * (k * c + c * s) ≤ 9 / 8 * (2 * (s * c)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have hscLe : (s : ℝ) * c ≤ ((s : ℝ) + 1) ^ 3 * c := mul_le_mul_of_nonneg_right (by linarith [hBBound]) hc
      have hcLeCube : c ≤ ((s : ℝ) + 1) ^ 3 * c := by
        have := mul_le_mul_of_nonneg_right hSecondBound hc; linarith
      have hDeltaSLe : δ * s ≤ 1 / 8 := by linarith
      linarith only [hkcLe, hKCSumLe, hTagCapacity, hFirstIndexCard, hscLe, hcLeCube, hFirstBound, hSecondBound, hDeltaSLe, hc]
    have := mul_le_mul_of_nonneg_left hThreeLe5 hK1
    linarith only [a, this, hK1]
  have hP0 : 0 < (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have fin : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (2 * X) ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (((g : ℝ) / 2 + u) * projectorPairDet + (10 * ((s : ℝ) + 1) ^ 3 * (c + 1))) := by
    have := mul_le_mul_of_nonneg_right hCoeffIneq hDEstimate
    linarith only [hMainIneq, this, hRK]
  exact le_of_mul_le_mul_left fin hP0

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
