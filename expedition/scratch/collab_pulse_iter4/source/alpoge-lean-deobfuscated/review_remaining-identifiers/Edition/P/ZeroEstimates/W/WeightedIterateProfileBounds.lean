/- Reading edition
P.M38359 · How large is a weighted sum of threshold iterates, and where does it vanish?

Definitions (source lines 12–24). Fix a natural number B₁ and let m = 4(B₁ + 1)
(`rectangleScale`). For each B from 2 to B₁ take
· the loss e_B = 1/(2B + 2) (`bandStep`),
· the gain γ_B(μ) = max((B + 5)/(B + 1) − 4Bμ/m, 0) (`adjustedBandGain`),
· the iterate ω_B with this gain and loss after `sampleCount B` steps (P.M34558).
The profile is W(i) = Σ_B log(1 + 1/B) · 8e_B · ω_B(i) (`weightedIterateProfile`). The factor
log(1 + 1/B) is the integral of 1/u over the band 2Bμ/m < u < (2B + 2)μ/m that P.M41275 attaches
to B, for μ > 0.

Monotonicity. W is nonincreasing in i (116–121). For each i it is nonincreasing in μ (123–128),
because γ_B is nonincreasing in μ and the iterates are nondecreasing in the gain.

Size (86–114, 130–144). If B₁ ≥ 2 and μ ≥ 0, then W(i) ≤ 6 log m for every i.
· For B ≥ 2 the gain is at most 7/3 (38–42). By P.M08064, 8e_B ω_B(i) ≤ γ_B² ≤ 49/9 < 6.
· The sum of log(1 + 1/B) for 2 ≤ B ≤ B₁ telescopes and is at most log(B₁ + 1) ≤ log m (59–84).

Zeros.
· If μ ≥ m/3, then W = 0 (146–166). Here 4Bμ/m ≥ 4B/3 ≥ (B + 5)/(B + 1) for B ≥ 2, so each gain
  is 0.
· If μ > 0 and i ≥ m/8 + 2, then W(i) = 0 (168–203). Here γ_B < (B + 5)/(B + 1), and
  m/8 + 2 = (B₁ + 5)/2. So i is at or beyond the cutoff of every ω_B.

For B₁ = 2 we have m = 12 and only B = 2 occurs, with loss 1/6 and gain max(7/3 − 2μ/3, 0). The gain
is 0 from μ = 7/2 on, which is before m/3 = 4.
-/

module
public import P.ZeroEstimates.Q.QuadraticBarrierIterateContraction

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration MeasureTheory Set
open scoped ENNReal

def rectangleScale (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def bandStep (B : ℕ) : ℝ := 1 / (2 * B + 2)

def bandGain (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def adjustedBandGain (B₁ B : ℕ) (μ : ℝ) : ℝ := max (bandGain B - 4 * B * μ / rectangleScale B₁) 0

def weightedIterateProfile (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i

def profileHeightBound (B₁ : ℕ) : ℝ := 6 * Real.log (rectangleScale B₁)

private lemma cast_rectangleScale (B₁ : ℕ) : (rectangleScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold rectangleScale; push_cast; ring

private lemma scaleBound_pos (B₁ : ℕ) : (0 : ℝ) < rectangleScale B₁ := by
  rw [cast_rectangleScale]; positivity

private lemma bandStep_pos (B : ℕ) : 0 < bandStep B := by
  unfold bandStep; positivity

private lemma bandGain_pos (B : ℕ) : 0 < bandGain B := by
  unfold bandGain; positivity

private lemma bandGain_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : bandGain B ≤ 7 / 3 := by
  have hTwoLeBReal : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold bandGain
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_mul_scale_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := bandStep_pos B
    linarith

private lemma adjustedBandGain_antitone (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    adjustedBandGain B₁ B ν ≤ adjustedBandGain B₁ B μ := by
  unfold adjustedBandGain
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / rectangleScale B₁ ≤ 4 * B * ν / rectangleScale B₁ := by gcongr
  linarith

private lemma sum_log_one_add_inv_le (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma sum_log_le_log_rectangleScale (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (rectangleScale B₁) := by
  refine (sum_log_one_add_inv_le B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [cast_rectangleScale]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma log_mul_iterate_bound_le (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
        thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := bandStep_pos B
  have hNonneg37 : 0 ≤ adjustedBandGain B₁ B μ := le_max_right _ _
  have hMeasureLe2 : adjustedBandGain B₁ B μ ≤ bandGain B := by
    unfold adjustedBandGain
    apply max_le _ (bandGain_pos B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / rectangleScale B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := bandGain_le_seven_thirds hB
  have h1 := iterateBound_le_fixedProfile hNonneg37 he (sampleCount B) i
  have h2 := scaled_fixedProfile_le_positive_part_sq hNonneg37 he i
  have hFourMulNonneg : 0 ≤ 4 * bandStep B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (adjustedBandGain B₁ B μ - 4 * bandStep B * i) 0 ≤ adjustedBandGain B₁ B μ :=
    max_le (by linarith) hNonneg37
  have h5 : (max (adjustedBandGain B₁ B μ - 4 * bandStep B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have hScaledTermLeSix : 8 * bandStep B * thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * bandStep B)
    linarith
  have hLogOneAddInvBNonneg : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hScaledTermLeSix hLogOneAddInvBNonneg

theorem weightedIterateProfile_antitone (B₁ : ℕ) (μ : ℝ) : Antitone (weightedIterateProfile B₁ μ) := by
  intro i j hij
  unfold weightedIterateProfile
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (iterateBound_antitone _ _ _ hij) (log_mul_scale_nonneg B)

theorem weightedIterateProfile_antitone_mu (B₁ i : ℕ) : Antitone fun μ : ℝ => weightedIterateProfile B₁ μ i := by
  intro μ ν hμν
  unfold weightedIterateProfile
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (iterateBound_monotone_gain _ _ (adjustedBandGain_antitone B₁ B hμν) i) (log_mul_scale_nonneg B)

theorem weightedIterateProfile_le_heightBound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    weightedIterateProfile B₁ μ i ≤ profileHeightBound B₁ := by
  unfold weightedIterateProfile profileHeightBound
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
          thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact log_mul_iterate_bound_le B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (rectangleScale B₁) := by
        have := sum_log_le_log_rectangleScale B₁
        linarith

theorem weightedIterateProfile_zero_of_mu_ge {B₁ : ℕ} {μ : ℝ} (hμ : (rectangleScale B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    weightedIterateProfile B₁ μ i = 0 := by
  unfold weightedIterateProfile
  apply Finset.sum_eq_zero
  intro B hB
  have hBLower2 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := scaleBound_pos B₁
  have hγ : adjustedBandGain B₁ B μ = 0 := by
    unfold adjustedBandGain
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / rectangleScale B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : bandGain B ≤ 4 * (B : ℝ) / 3 := by
      unfold bandGain
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, iterateBound_zero_of_gain_nonpos le_rfl (bandStep_pos B).le]
  simp

theorem weightedIterateProfile_zero_of_index_ge {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (rectangleScale B₁ : ℝ) / 8 + 2 ≤ i) : weightedIterateProfile B₁ μ i = 0 := by
  unfold weightedIterateProfile
  apply Finset.sum_eq_zero
  intro B hB
  have hBLower2 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hBLeUpperReal : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := scaleBound_pos B₁
  have he := bandStep_pos B
  have hNonneg37 : 0 ≤ adjustedBandGain B₁ B μ := le_max_right _ _
  have hτ := bandGain_pos B
  have hMeasureLe2 : adjustedBandGain B₁ B μ < bandGain B := by
    unfold adjustedBandGain
    have : 0 < 4 * (B : ℝ) * μ / rectangleScale B₁ := by positivity
    exact max_lt (by linarith) hτ
  have hDivFourFactorEq : adjustedBandGain B₁ B μ / (4 * bandStep B) = adjustedBandGain B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold bandStep
    field_simp
    ring
  have hFactorMulSuccEq : bandGain B * ((B : ℝ) + 1) = B + 5 := by
    unfold bandGain
    field_simp
  have hx : adjustedBandGain B₁ B μ / (4 * bandStep B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [hDivFourFactorEq]
    push_cast
    rw [cast_rectangleScale] at hi
    have : adjustedBandGain B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← hFactorMulSuccEq]
      exact mul_lt_mul_of_pos_right hMeasureLe2 (by positivity)
    linarith
  have hfix : profileCutoff (adjustedBandGain B₁ B μ) (bandStep B) ≤ i := by
    unfold profileCutoff
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [iterateBound_zero_of_cutoff_le hNonneg37 he _ hfix]
  simp

end ZeroEstimates.RectangleRepresentation
