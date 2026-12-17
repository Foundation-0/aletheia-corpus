/- Reading edition
P.M41275 · Why does the weighted sum of iterates follow the support envelope?

Let μ > 0 and m = 4(B₁ + 1) with a natural number B₁. W(i) is the weighted sum of threshold iterates
from P.M38359 and E(v, μ) the support envelope with this m. Both are sums over the integers B from 2
to B₁, so they can be compared term by term. For integers j ≥ 1 the result is
  E(jμ, μ) ≤ W(i) for i ≤ j + 1 (source lines 159–180),
  W(j + 5) ≤ E(jμ, μ) (182–214).
For B₁ ≥ 2, lines 216–225 restate this as E(iμ, μ) ≤ W(i) for i ≥ 1 and W(i) ≤ E((i − 5)μ, μ) for
i ≥ 6.

Envelope side. E(jμ, μ) is the sum over B of the integrals of max(L(u), 0)²/u over the bands
2Bμ/m < u < (2B + 2)μ/m, where L(u) = 1 − 2u − 4jμ/(mu) (P.M22506). Write e = 1/(2B + 2).
· On the band of B, L(u) ≤ 1 − 4Bμ/m − 4je (13–28), from the lower end for 2u and the upper end for
  1/u.
· If B ≥ 2 and 1 + 8e − 4Bμ/m − 4e(j + 5) is positive, then it is at most L(u) (30–56).
· The integral of 1/u over the band is log(1 + 1/B). So an upper bound c for L gives at most
  log(1 + 1/B) max(c, 0)² (72–96), and a lower bound a ≥ 0 for max(L, 0) gives at least log(1 + 1/B)
  a² (98–122).

Iterate side. The term of W(i) for B is log(1 + 1/B) · 8e ω(i), where ω is the iterate with loss e
and gain γ = max(1 + 8e − 4Bμ/m, 0). Note (B + 5)/(B + 1) = 1 + 8e (61–64). By P.M34558 (124–146),
  max(γ − 4e(i + 1/2) − e, 0)² ≤ 8e ω(i) ≤ max(γ − 4ei, 0)².

Comparison. For i ≤ j + 1 the left bracket is at least 1 − 4Bμ/m − 4je, since the 8e in the gain
covers the shift by one index and the 3e lost in the bracket. For i = j + 5 the right bracket is the
lower bound for L above. P.M37907 uses both inequalities to compare a count of indices with the
depth.
-/

module
public import P.ZeroEstimates.W.WeightedIterateProfileBounds
public import P.ZeroEstimates.D.DepthIntegralAndEnvelopeDecomposition

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration MeasureTheory Set
open scoped ENNReal

theorem band_expression_upper_bound {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * bandStep B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * bandStep B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold bandStep
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem band_expression_lower_bound {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * bandStep B - 4 * B * μ / m - 4 * bandStep B * (j + 5)) :
    1 + 8 * bandStep B - 4 * B * μ / m - 4 * bandStep B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have hBLower2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : bandStep B * (2 * B + 2) = 1 := by
    unfold bandStep; field_simp
  have he0 : 0 < bandStep B := by unfold bandStep; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * bandStep B * j + 12 * bandStep B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hBLower2 he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem scale_pos4 (B : ℕ) : 0 < bandStep B := by
  unfold bandStep; positivity

theorem bandGain_eq_one_add_eight_mul_step (B : ℕ) : bandGain B = 1 + 8 * bandStep B := by
  unfold bandGain bandStep
  field_simp
  ring

theorem scaleBound_eq (B₁ : ℕ) : (rectangleScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold rectangleScale; push_cast; ring

private theorem scaleBound_pos2 (B₁ : ℕ) : (0 : ℝ) < rectangleScale B₁ := by
  rw [scaleBound_eq]; positivity

theorem band_lintegral_le_log_mul_sq {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), normSqIntegrand m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), normSqIntegrand m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold normSqIntegrand
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, integral_inv_band_eq_log hm hμ hB, mul_comm]

theorem log_mul_sq_le_band_lintegral {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), normSqIntegrand m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, integral_inv_band_eq_log hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), normSqIntegrand m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold normSqIntegrand
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem band_iterate_quadratic_bounds (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (adjustedBandGain B₁ B μ - 4 * bandStep B * (i + 1 / 2) - bandStep B) 0) ^ 2 ≤
        8 * bandStep B * thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i ∧
      8 * bandStep B * thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i ≤
        (max (adjustedBandGain B₁ B μ - 4 * bandStep B * i) 0) ^ 2 := by
  have hBLower2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / rectangleScale B₁ := by
    have := scaleBound_pos2 B₁
    positivity
  have hle : adjustedBandGain B₁ B μ ≤ bandGain B := by
    unfold adjustedBandGain
    exact max_le (by linarith) (by unfold bandGain; positivity)
  have hτ : bandGain B ≤ 7 / 3 := by
    unfold bandGain
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine scaled_iterate_quadratic_bounds hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := scale_pos4 B; positivity)]
  calc adjustedBandGain B₁ B μ ≤ bandGain B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * bandStep B) := by
      unfold bandGain bandStep
      field_simp
      ring

theorem log_one_add_inv_nat_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem weighted_band_iterate_nonneg (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) *
      thresholdIterate (adjustedBandGain B₁ B μ) (bandStep B) (sampleCount B) i := by
  have := scale_pos4 B
  exact mul_nonneg (mul_nonneg (log_one_add_inv_nat_nonneg B) (by positivity))
    (iterateBound_nonneg _ _ _ i)

theorem envelope_le_profile_of_le_succ {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    supportEnvelope (rectangleScale B₁) (j * μ) μ ≤ ENNReal.ofReal (weightedIterateProfile B₁ μ i) := by
  have hm := scaleBound_pos2 B₁
  rw [supportEnvelope_eq_sum_bands (scaleBound_eq B₁) hμ hj, weightedIterateProfile,
    ENNReal.ofReal_sum_of_nonneg fun B _ => weighted_band_iterate_nonneg B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have hBLower2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (band_lintegral_le_log_mul_sq hm hμ (by omega) j
    fun u hu => band_expression_upper_bound hm hμ B j hu).trans ?_
  have he := scale_pos4 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / rectangleScale B₁ - 4 * j * bandStep B ≤
      adjustedBandGain B₁ B μ - 4 * bandStep B * (i + 1 / 2) - bandStep B := by
    have h1 : bandGain B - 4 * B * μ / rectangleScale B₁ ≤ adjustedBandGain B₁ B μ := le_max_left _ _
    rw [bandGain_eq_one_add_eight_mul_step] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * bandStep B)]
  refine mul_le_mul_of_nonneg_left ?_ (log_one_add_inv_nat_nonneg B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (band_iterate_quadratic_bounds B₁ hBLower2 hμ i).1

theorem profile_le_envelope_of_eq_add_five {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (weightedIterateProfile B₁ μ i) ≤ supportEnvelope (rectangleScale B₁) (j * μ) μ := by
  have hm := scaleBound_pos2 B₁
  rw [supportEnvelope_eq_sum_bands (scaleBound_eq B₁) hμ hj, weightedIterateProfile,
    ENNReal.ofReal_sum_of_nonneg fun B _ => weighted_band_iterate_nonneg B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have hBLower2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := scale_pos4 B
  refine le_trans ?_ (log_mul_sq_le_band_lintegral hm hμ (by omega) j
    (a := max (adjustedBandGain B₁ B μ - 4 * bandStep B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * bandStep B)]
    exact mul_le_mul_of_nonneg_left (band_iterate_quadratic_bounds B₁ hBLower2 hμ i).2 (log_one_add_inv_nat_nonneg B)
  · intro u hu
    rcases le_or_gt (adjustedBandGain B₁ B μ - 4 * bandStep B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hMuTermPos : 0 < adjustedBandGain B₁ B μ := by nlinarith
      have hx : 0 < bandGain B - 4 * B * μ / rectangleScale B₁ := by
        by_contra hc
        push_neg at hc
        have : adjustedBandGain B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : adjustedBandGain B₁ B μ = 1 + 8 * bandStep B - 4 * B * μ / rectangleScale B₁ := by
        rw [← bandGain_eq_one_add_eight_mul_step]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := band_expression_lower_bound hm hμ hBLower2 j hu (by linarith)
      linarith

theorem envelope_le_profile_same_index {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    supportEnvelope (rectangleScale B₁) (i * μ) μ ≤ ENNReal.ofReal (weightedIterateProfile B₁ μ i) :=
  envelope_le_profile_of_le_succ hμ hi (by omega)

theorem profile_le_envelope_sub_five {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (weightedIterateProfile B₁ μ i) ≤ supportEnvelope (rectangleScale B₁) (((i : ℝ) - 5) * μ) μ := by
  have := profile_le_envelope_of_eq_add_five (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end ZeroEstimates.RectangleRepresentation
