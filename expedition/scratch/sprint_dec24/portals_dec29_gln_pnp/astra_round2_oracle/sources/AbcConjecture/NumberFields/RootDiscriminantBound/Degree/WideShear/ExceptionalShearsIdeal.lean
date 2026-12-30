import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.WideShear.ExceptionalShearsElement
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.WideShear.LatticeCount
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.WideShear.UnitBoxVolume

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace AbcNumberFields.DegreeFree

variable {F : Type*} [Field F] [NumberField F]

def shearBadSet (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}

private theorem mem_ball_zero_iff_forall_normAtPlace_lt {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

private theorem volume_ball_zero {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLT_const_eq_ball (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]

theorem exists_forall_two_mul_volume_shearBadSet_lt {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (shearBadSet I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hd_def
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with hN_def
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with hK_def
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρK : (6 * ρ) ^ d = K := by
    rw [hρ_def, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := exists_ncard_mul_le_volume hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hεle => ?_⟩
  set R : ℝ := ρ / ε with hR_def
  have hRpos : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hεle
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hcount⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with hA_def
  have hερ : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with hB_def
  set FO := fundamentalDomain (latticeBasis F) with hFO_def
  set T := hfin.toFinset.erase 0 with hT_def
  have hsub : shearBadSet I ε ∩ FO ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ FO) := by
    rintro x ⟨⟨a, haI, ha0, b, hbI, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← hK_def, ← hρK] at h
      have h6 := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, hbI, ?_⟩, hxF⟩
    · rw [hR_def, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [mem_ball_zero_iff_forall_normAtPlace_lt]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (shearBadSet I ε ∩ FO) with hm_def
  have hstep : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ FO)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ FO) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haA⟩ := Finset.mem_erase.mp ha
          exact volume_setOf_exists_add_mul_mem_inter_mul_le hI (hfin.mem_toFinset.mp haA).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with hc_def
  have hmain : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume FO) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume FO)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume FO) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume FO)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [hB_def, volume_ball_zero hερ]
  have hFOeq := volume_fundamentalDomain_latticeBasis F
  have hFOtop : volume FO ≠ ⊤ := by rw [hFO_def, hFOeq]; finiteness
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hFOtop (measure_mono Set.inter_subset_right)
  set VR := (volume FO).toReal with hVR_def
  have hVR : VR = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [hVR_def, hFO_def, hFOeq]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hVRpos : 0 < VR := by rw [hVR]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hVRsq : VR ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hVR, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hreal := ENNReal.toReal_mono (by finiteness) hmain
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hερ.le, ENNReal.toReal_ofReal hRpos.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hreal
  rw [← hVR_def] at hreal
  set mR := m.toReal with hmR_def
  have hmR : 0 ≤ mR := ENNReal.toReal_nonneg
  have hεR : ε * ρ * R = ρ ^ 2 := by rw [hR_def]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hρK
    rw [hK_def, mul_pow] at this
    have h36 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h36, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hεR, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hreal
  have hnum := four_mul_convexBodyLTFactor_sq_mul_lt F
  rw [← hc_def, ← hd_def] at hnum
  have hkey : mR * VR * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have h36pos : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hreal h36pos.le]
  have hkey' : mR * VR * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right hkey (by positivity)
  have hfinal : 2 * mR < VR := by
    have h36pos : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * mR * VR * 36 ^ d < VR * VR * 36 ^ d := by
      rw [← hVRsq] at hkey'
      have hV2 : 0 < VR ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * mR) * (VR * 36 ^ d) < VR * (VR * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have h2m : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmtop
  rw [← ENNReal.toReal_lt_toReal h2m hFOtop, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hfinal

end AbcNumberFields.DegreeFree
