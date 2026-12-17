/- Reading edition
Bounds a clipped sum of three inputs and proves a logarithmic integral estimate for
bounded nonnegative functions supported near the endpoints of an interval.
-/

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
noncomputable section
namespace ZeroEstimates.PrimePowerApproximation

def clippedExcess (xH xU wHeight : ℝ) : ℝ := max (min xH 1 + min xU 1 + min wHeight 1 - 2) 0

theorem clipped_sum_nonneg (xH xU wHeight : ℝ) : 0 ≤ clippedExcess xH xU wHeight := le_max_right _ _

theorem clipped_sum_le_one (xH xU wHeight : ℝ) : clippedExcess xH xU wHeight ≤ 1 := by
  unfold clippedExcess
  refine max_le ?_ zero_le_one
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_right wHeight 1]

theorem clipped_sum_le_zero_of_first_nonpos {xH : ℝ} (h : xH ≤ 0) (xU wHeight : ℝ) : clippedExcess xH xU wHeight ≤ 0 := by
  unfold clippedExcess
  refine max_le ?_ le_rfl
  linarith [min_le_left xH 1, min_le_right xU 1, min_le_right wHeight 1]

theorem clipped_sum_le_zero_of_second_nonpos (xH : ℝ) {xU : ℝ} (h : xU ≤ 0) (wHeight : ℝ) : clippedExcess xH xU wHeight ≤ 0 := by
  unfold clippedExcess
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_left xU 1, min_le_right wHeight 1]

theorem clipped_sum_le_zero_of_third_nonpos (xH xU : ℝ) {wHeight : ℝ} (h : wHeight ≤ 0) : clippedExcess xH xU wHeight ≤ 0 := by
  unfold clippedExcess
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_left wHeight 1]

theorem clipped_sum_eq_one_of_one_le {xH xU wHeight : ℝ} (hH : 1 ≤ xH) (hU : 1 ≤ xU) (hL : 1 ≤ wHeight) : clippedExcess xH xU wHeight = 1 := by
  unfold clippedExcess
  rw [min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

theorem boundary_log_integral_le {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hPrimeFactorsEq : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (hPairZeroOne : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (hZeroOn : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi : 0 < hi := hlo.trans hlh
  have hOneSubDePos : 0 < 1 - de := by linarith
  have hB0 : 0 < hi * (1 - de) := mul_pos hhi hOneSubDePos
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ => A.indicator (fun _ => 1 / lo) μ + B.indicator (fun _ => 1 / (hi * (1 - de))) μ
    with hg
  have hgA : Integrable (A.indicator fun _ => 1 / lo) :=
    (integrableOn_const (s := A) (C := 1 / lo) (by simp [hA, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ => 1 / (hi * (1 - de))) :=
    (integrableOn_const (s := B) (C := 1 / (hi * (1 - de))) (by simp [hB, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgi : Integrable g := hgA.add hgB
  have hg0 : ∀ μ, 0 ≤ g μ := by
    intro μ
    simp only [hg]
    have := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de))) (fun _ _ => (one_div_pos.2 hB0).le) μ
    linarith
  have hRatioBounds : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨hFNonneg, hf1⟩ := hPairZeroOne μ hμ
    refine ⟨div_nonneg hFNonneg hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]
      exact hg0 μ
    have hIoo : μ ∈ Set.Ioo lo hi := by
      by_contra hc
      exact hfz (hout μ hμ hc)
    have hnot : μ ∉ Set.Icc (lo * (1 + de)) (hi * (1 - de)) := fun hc => hfz (hZeroOn μ hc)
    obtain ⟨hl, hh⟩ := hIoo
    have hIndANonneg := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have hIndBNonneg := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de)))
      (fun _ _ => (one_div_pos.2 hB0).le) μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · have hmem : μ ∈ A := ⟨hl.le, h.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / lo := by
        rw [div_le_div_iff₀ hμ hlo]
        nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := by
        by_contra hc
        exact hnot ⟨h, not_lt.1 hc⟩
      have hmem : μ ∈ B := ⟨h'.le, hh.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by
        rw [div_le_div_iff₀ hμ hB0]
        nlinarith
      linarith
  have hfm : Measurable fun μ => f μ / μ := hf.div measurable_id
  have hfi : IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
    refine Integrable.mono' hgi.restrict hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    obtain ⟨h0, h1⟩ := hRatioBounds μ hμ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hfi, ?_⟩
  have s1 : ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ ∫ μ in Set.Ioi (0 : ℝ), g μ :=
    setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ => (hRatioBounds μ hμ).2
  have s2 : ∫ μ in Set.Ioi (0 : ℝ), g μ ≤ ∫ μ, g μ :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have hIntegralG : ∫ μ, g μ = (lo * (1 + de) - lo) * (1 / lo) + (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) := by
    simp only [hg]
    rw [integral_add hgA hgB, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have hFirstTerm : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have hSecondTerm : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have hRatioLe : de / (1 - de) ≤ 2 * de := by
    rw [div_le_iff₀ hOneSubDePos]
    nlinarith
  linarith

end ZeroEstimates.PrimePowerApproximation
