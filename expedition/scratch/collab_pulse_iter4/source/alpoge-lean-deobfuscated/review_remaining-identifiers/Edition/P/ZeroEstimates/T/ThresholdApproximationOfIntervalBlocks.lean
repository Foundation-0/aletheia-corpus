/- Reading edition
Combines three clipped threshold iterations to approximate an interval indicator across
successive layers, bounding the total squared logarithmic error by 3jδ.
-/

module
public import P.ZeroEstimates.T.ThresholdIterateBasicProperties
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.ZeroEstimates.C.ClippedSumAndBoundaryIntegralBounds

@[expose] public section

open MeasureTheory
noncomputable section
namespace ZeroEstimates.PrimePowerApproximation

def thresholdGain (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def matrixBlock (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def intervalBlockApprox (j : ℕ) (de e baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (ThresholdIteration.thresholdIterate (thresholdGain baseLeft baseRight μ) e ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * ThresholdIteration.thresholdIterate (thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * ThresholdIteration.thresholdIterate (thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem gain_le_one_of_nonneg {t lam μ : ℝ} (hLamLowerBound : 0 < lam) (hμ : 0 ≤ μ) : thresholdGain t lam μ ≤ 1 := by
  unfold thresholdGain
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hLamLowerBound.le
  linarith

theorem measurable_gain (t lam : ℝ) : Measurable (thresholdGain t lam) := by
  unfold thresholdGain
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem gain_le_neg_one_of_nonpos {t lam μ : ℝ} (ht : 0 < t) (hTLeLam : t ≤ lam) (hμ : μ ≤ 0) : thresholdGain t lam μ ≤ -1 := by
  unfold thresholdGain
  have hLamLowerBound : 0 < lam := ht.trans_le hTLeLam
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht hLamLowerBound]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem gain_le_one2 {t lam : ℝ} (ht : 0 < t) (hTLeLam : t ≤ lam) (μ : ℝ) : thresholdGain t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact gain_le_one_of_nonneg (ht.trans_le hTLeLam) hμ
  · linarith [gain_le_neg_one_of_nonpos ht hTLeLam hμ]

theorem gain_ge_one_sub_inv_four_mul {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (htLeLo : t ≤ lo)
    (hLamLowerBound : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ thresholdGain t lam μ := by
  obtain ⟨hμ1, hMuUpper⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have hLamPos7 : 0 < lam := by nlinarith
  have hMinEqOne : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold thresholdGain
  rw [hMinEqOne]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ hLamPos7 (by positivity)]
    nlinarith
  linarith

theorem upper_cutoff_gain_bounds {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (htLeLo : t ≤ lo)
    (hLamLowerBound : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → thresholdGain t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ thresholdGain t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [hLamLowerBound]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold thresholdGain
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, hMuUpper⟩ := hμ
    have hMinEqOne : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold thresholdGain
    rw [hMinEqOne, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem lower_cutoff_gain_bounds {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hPrimeFactorsEq : de ≤ 1 / 10)
    (ht : 0 < t) (hTLeLam : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (hLamLowerBound : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → thresholdGain t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ thresholdGain t lam μ := by
  have hLamPos7 : 0 < lam := ht.trans hTLeLam
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold thresholdGain
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, hMuUpper⟩ := hμ
    unfold thresholdGain
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ hLamPos7]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem gain_iterate_le_unit_iterate {t lam e : ℝ} (ht : 0 < t) (hTLeLam : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    ThresholdIteration.thresholdIterate (thresholdGain t lam μ) e N i ≤ ThresholdIteration.thresholdIterate 1 0 N i := by
  rcases le_total 0 (thresholdGain t lam μ) with hγ | hγ
  · have h1 := (ThresholdIteration.iterate_between_scaled_bounds hγ he N i).2
    have h2 := gain_le_one2 ht hTLeLam μ
    have h3 := ThresholdIteration.iterate_nonneg 1 0 N i
    nlinarith
  · rw [ThresholdIteration.iterate_eq_zero_of_gain_nonpos hγ he N]
    exact ThresholdIteration.iterate_nonneg 1 0 N i

theorem iterate_eq_zero_of_nonpos_gain {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : ThresholdIteration.thresholdIterate γ e N i = 0 := by
  rw [ThresholdIteration.iterate_eq_zero_of_gain_nonpos hγ he N]
  rfl

theorem measurable_interval_block_approx (j : ℕ) (de e baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ) (i : ℕ) :
    Measurable fun μ => intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ := by
  have hH := ThresholdIteration.measurable_iterate (measurable_gain baseLeft baseRight) e ((4 * j + 2) ^ 3) i
  have hU := ThresholdIteration.measurable_iterate (measurable_gain upperLeft upperRight) e ((4 * j + 2) ^ 3) i
  have hL := ThresholdIteration.measurable_iterate (measurable_gain lowerLeft lL) e ((4 * j + 2) ^ 3) i
  simp only [intervalBlockApprox]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_interval_block (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => matrixBlock j lo hi i μ := by
  unfold matrixBlock
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem interval_block_mem_unit_interval (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ matrixBlock j lo hi i μ ∧ matrixBlock j lo hi i μ ≤ 1 := by
  unfold matrixBlock
  split_ifs <;> norm_num

theorem interval_block_approx_eq_clipped_sum (j : ℕ) (de e baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ) (i : ℕ) (μ : ℝ) :
    intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ = clippedExcess (4 * (ThresholdIteration.thresholdIterate (thresholdGain baseLeft baseRight μ) e ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * ThresholdIteration.thresholdIterate (thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i) (20 / de * ThresholdIteration.thresholdIterate (thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem interval_block_approx_error_bound {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hPrimeFactorsEq : de ≤ 1 / 10)
    (he : 0 ≤ e) (hOneLeE4 : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ}
    (hH : 0 < baseLeft ∧ baseLeft ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ baseRight) (hU : 0 < upperLeft ∧ upperLeft ≤ lo ∧ upperRight = 2 * hi)
    (hL : 0 < lowerLeft ∧ lowerLeft < lL ∧ 2 * lo * (1 / lowerLeft - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ ∧ intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ ≤ matrixBlock j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨htH, hHMiddle, hlH⟩ := hH
  obtain ⟨htU, hUMiddle, hUEq⟩ := hU
  obtain ⟨htBound, hLMiddle, heqL, hlLeL⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have hCubePos : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hFirstPairLe : baseLeft ≤ baseRight := by nlinarith
  have hSecondPairLe : upperLeft ≤ upperRight := by rw [hUEq]; linarith
  have hw0 : ∀ k, 0 ≤ ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) k := fun k => ThresholdIteration.iterate_nonneg 1 0 _ k
  have hwa : Antitone (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3)) := ThresholdIteration.iterate_antitone le_rfl _
  have hwq : ∀ k, ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => ThresholdIteration.iterateBound_le_quarter le_rfl le_rfl _ k
  have hIterateDrop : ∀ i < j, 1 / 2 ≤ ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => ThresholdIteration.half_le_gap_of_lt j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 hOneLeE4
    nlinarith
  have hWeightBounds : ∀ i μ, 0 ≤ intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ ∧ intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ ≤ matrixBlock j lo hi i μ := by
    intro i μ
    rw [interval_block_approx_eq_clipped_sum]
    refine ⟨clipped_sum_nonneg _ _ _, ?_⟩
    unfold matrixBlock
    split_ifs with hc
    · exact clipped_sum_le_one _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (lower_cutoff_gain_bounds hlo hlh hde hPrimeFactorsEq htBound hLMiddle heqL hlLeL).1 μ h0 h
            refine clipped_sum_le_zero_of_third_nonpos _ _ ?_
            rw [iterate_eq_zero_of_nonpos_gain hg he, mul_zero]
          · have hg := gain_le_neg_one_of_nonpos htBound hLMiddle.le h0
            refine clipped_sum_le_zero_of_third_nonpos _ _ ?_
            rw [iterate_eq_zero_of_nonpos_gain (by linarith) he, mul_zero]
        · have hg := (upper_cutoff_gain_bounds (de := de) hlo hlh htU hUMiddle hUEq).1 μ h
          refine clipped_sum_le_zero_of_second_nonpos _ ?_ _
          rw [iterate_eq_zero_of_nonpos_gain hg he, mul_zero]
      · have h1 := gain_iterate_le_unit_iterate htH hFirstPairLe he ((4 * j + 2) ^ 3) i μ
        have h2 : ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i ≤ ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine clipped_sum_le_zero_of_first_nonpos ?_ _ _
        linarith
  have hWeightEqOneOnIcc : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, hMuUpper⟩ := hμ
    have hLoLeMu : lo ≤ μ := by nlinarith
    have hMuLeHi : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i := by
      have := hIterateDrop i hij
      have := hw0 (i + 1)
      linarith
    rw [interval_block_approx_eq_clipped_sum]
    apply clipped_sum_eq_one_of_one_le
    · have hγ := gain_ge_one_sub_inv_four_mul (N := (4 * j + 2) ^ 3) (by positivity) hlo htH hHMiddle hlH ⟨hLoLeMu, hMuLeHi⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hValueNonneg2 : 0 ≤ thresholdGain baseLeft baseRight μ := by linarith
      have hr := (ThresholdIteration.iterate_between_scaled_bounds hValueNonneg2 he ((4 * j + 2) ^ 3) i).1
      have hIterateJLeSucc : ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j ≤ ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := hIterateDrop i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i ≤
          thresholdGain baseLeft baseRight μ * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i =
          ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have hIterateDivLe : ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (upper_cutoff_gain_bounds (de := de) hlo hlh htU hUMiddle hUEq).2 μ ⟨hLoLeMu, hMuUpper⟩
      have hValueNonneg2 : 0 ≤ thresholdGain upperLeft upperRight μ := by linarith
      have hr := (ThresholdIteration.iterate_between_scaled_bounds hValueNonneg2 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i ≤ thresholdGain upperLeft upperRight μ * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * ThresholdIteration.thresholdIterate (thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i = 20 * ThresholdIteration.thresholdIterate (thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (lower_cutoff_gain_bounds hlo hlh hde hPrimeFactorsEq htBound hLMiddle heqL hlLeL).2 μ ⟨hμ1, hMuLeHi⟩
      have hValueNonneg2 : 0 ≤ thresholdGain lowerLeft lL μ := by linarith
      have hr := (ThresholdIteration.iterate_between_scaled_bounds hValueNonneg2 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i ≤ thresholdGain lowerLeft lL μ * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * ThresholdIteration.thresholdIterate (thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i = 20 * ThresholdIteration.thresholdIterate (thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have hSqDiffIntegrable : ∀ i, IntegrableOn (fun μ => (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine boundary_log_integral_le (f := fun μ => (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2) hlo hlh hde hPrimeFactorsEq
      (((measurable_interval_block_approx j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i).sub (measurable_interval_block j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := hWeightBounds i μ
      obtain ⟨hBlockNonneg, hBlockLeOne⟩ := interval_block_mem_unit_interval j lo hi i μ
      have hBlockSubWeightNonneg : 0 ≤ matrixBlock j lo hi i μ - intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ := by linarith
      have hBlockSubWeightLeOne : matrixBlock j lo hi i μ - intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have hBlockZero2 : matrixBlock j lo hi i μ = 0 := by
        unfold matrixBlock
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := hWeightBounds i μ
      rw [hBlockZero2] at h1
      show (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 = 0
      rw [hBlockZero2, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, hMuUpper⟩ := hμ
      show (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : matrixBlock j lo hi i μ = 1 := by
          unfold matrixBlock
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, hWeightEqOneOnIcc i hij μ ⟨hμ1, hMuUpper⟩]
        norm_num
      · have hBlockZero2 : matrixBlock j lo hi i μ = 0 := by
          unfold matrixBlock
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := hWeightBounds i μ
        rw [hBlockZero2] at h1
        rw [hBlockZero2, le_antisymm h1 h0]
        norm_num
  refine ⟨hWeightBounds, hWeightEqOneOnIcc, fun i => (hSqDiffIntegrable i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ - matrixBlock j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (hSqDiffIntegrable i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ZeroEstimates.PrimePowerApproximation
