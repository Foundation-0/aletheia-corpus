/- Reading edition
Establishes support and weight bounds for wide profiles, relates capped and excess
weights, and identifies the profile remaining after threshold subtraction.
-/

module
public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.S.SmallIndexThresholdCounts
public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.P.PeakWindowOffsetEstimates
public import P.Zeta.S.ScaledEnergyAndRoundingSupport
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.G.GridWeightAndStageDegreeBounds
public import P.Zeta.T.ThresholdCountingIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.WideProfileBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.towerOutputBound

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem withinBounds_of_new_support {P : WeightSystem} {m : ℕ} {a b a' b' : ℤ} (hP : P.withinBounds m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.withinBounds m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem withinBounds_mono_interval {P : WeightSystem} {m : ℕ} {a b a' b' : ℤ} (hP : P.withinBounds m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.withinBounds m a' b' :=
  withinBounds_of_new_support hP fun j k hNonzero => ⟨ha.trans (hP.2.2.2 j k hNonzero).1, lt_of_lt_of_le (hP.2.2.2 j k hNonzero).2 hb⟩

theorem topScaleIndex_le_log_two_index (hη : 0 < η) : MatrixExpBound.topScaleIndex η ≤ logTwoIndex η := by
  unfold MatrixExpBound.topScaleIndex logTwoIndex
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem lt_topScaleIndex_of_exp_le (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < MatrixExpBound.topScaleIndex η := by
  have hEightFifthsLt : (8 / 5 : ℝ) < 1.8 := by norm_num
  have hExpLtExpLog : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 hExpLtExpLog
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold MatrixExpBound.topScaleIndex
  exact Int.lt_ceil.2 h4

theorem central_window_index_bounds (hη : 0 < η) {k : ℤ} (hk : DefectVanishesOn.insideCentralWindow η k) : 0 ≤ k ∧ k < MatrixExpBound.topScaleIndex η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, lt_topScaleIndex_of_exp_le hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have hCastKPos : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast hCastKPos.le

theorem band_index_bounds (hN : ParameterSet h η β r k₀) {k : ℤ} (hk : isPeakWindow h η β k) : 0 ≤ k ∧ k < MatrixExpBound.topScaleIndex η := by
  refine ⟨(RampProfileBounds.peakWindow_index_bounds hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hβ' := hN.beta_le_one_twentieth
  have h2 := hk.2
  unfold scaledHeight2 gridRightEndpoint at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact lt_topScaleIndex_of_exp_le hη (le_of_mul_le_mul_left e1 hh)

theorem transformed_weight_zero_of_zero (hh : 0 < h) {ω : WeightSystem} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : scaledSegmentWeights h η β r ω l j k = 0 := by
  have hμ : 0 < gridRightEndpoint h η k := mul_pos hh (Real.exp_pos _)
  unfold scaledSegmentWeights rampGridProfile rampProfileValue
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem blockVector_le_one (i j : ℕ) (k : ℤ) : DefectVanishesOn.shiftedRampWeight r i j k ≤ 1 := by
  unfold DefectVanishesOn.shiftedRampWeight
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem toNNReal_sub_of_nonneg {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end ZetaTheory.SieveParams.Sieve.WideProfileBounds

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.towerOutputBound

open Classical

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem block_stepFamily_withinBounds (hN : ParameterSet h η β r k₀)
    (hc : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (stepFamily α).withinBounds r 0 (MatrixExpBound.topScaleIndex η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.one_le_r; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · have hs := hc.scaleBound2 α j k
    have h0 : (0 : ℝ) ≤ stepFamily α (j + 1) k := (stepFamily α (j + 1) k).2
    have : ((stepFamily α (j + 1) k : ℝ)) ≤ stepFamily α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.depthBound α j k).trans (ScaledProfileEstimates.roundingExcess_le_one r η k₀ α.2 j k)
  · exact le_antisymm ((hc.depthBound α j k).trans_eq ((RampProfileBounds.withinBounds_roundingExcess hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : DefectVanishesOn.insideCentralWindow η k
    · exact WideProfileBounds.central_window_index_bounds hN.etaPos hb
    · exact absurd (hc.componentBound α j k hb) hNonzero

theorem wide_stepFamily_withinBounds (hN : ParameterSet h η β r k₀) (hω : ∀ α, (stepFamily α).withinBounds r 0 (MatrixExpBound.topScaleIndex η)) (x : GridParameters Φ β r) :
    (liftedStepFamily (β := β) h η stepFamily x).withinBounds r 0 (MatrixExpBound.topScaleIndex η) := by
  have hEst4 := withinBounds_liftedProfile hN (WideProfileBounds.withinBounds_mono_interval (hω x.1) hN.hKZeroNonpos (WideProfileBounds.topScaleIndex_le_log_two_index hN.etaPos)) (Fin.is_le x.2)
  refine WideProfileBounds.withinBounds_of_new_support hEst4 fun j k hNonzero => ?_
  by_cases h0 : stepFamily x.1 j k = 0
  · exact absurd (WideProfileBounds.transformed_weight_zero_of_zero hN.h_pos h0) hNonzero
  · exact (hω x.1).2.2.2 j k h0

theorem cappedWeights_withinBounds {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).withinBounds m k₁ k₂)
    (x : σ) : (cappedWeights θ P x).withinBounds m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => hNonzero ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem wide_unit_profile_withinBounds (hN : ParameterSet h η β r k₀) (x : GridParameters Φ β r) :
    (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x).withinBounds r 0 (MatrixExpBound.topScaleIndex η) := by
  have hEst4 := wide_unit_profile_grid_bounds (Φ := Φ) hN.h_pos hN.etaPos hN.betaPos hN.beta_le_one_twentieth hN.one_le_r hN.hKZeroNonpos x
  refine WideProfileBounds.withinBounds_of_new_support hEst4 fun j k hNonzero => ?_
  by_cases hI : isPeakWindow h η β k
  · exact WideProfileBounds.band_index_bounds hN hI
  · exact absurd (show shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold shiftedUnitFamily shiftedSegmentWeights
      rw [if_neg hI]) hNonzero

theorem oddTheta_bounds (hN : ParameterSet h η β r k₀) : 1 / 2 ≤ segmentOffset β r ∧ segmentOffset β r ≤ 1 := by
  have hβ := hN.betaPos
  have hβ' := hN.beta_le_one_twentieth
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hW : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ segmentDegree β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by
    unfold shiftedLevelCount
    push_cast
    ring
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hThreeRhoPos : (0 : ℝ) < 3 * shiftedLevelCount β r := by
    rw [hρ]
    linarith
  unfold segmentOffset
  constructor
  · rw [le_div_iff₀ hThreeRhoPos, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' hRhoNonneg]
  · rw [div_le_one hThreeRhoPos, hρ]
    nlinarith [mul_nonneg hβ.le hRhoNonneg]

theorem sum_wide_stepFamily_weight (hN : ParameterSet h η β r k₀) (stepFamily : Φ × Fin (r + 1) → WeightSystem) :
    ∑ x : GridParameters Φ β r, WeightSystem.wt (liftedStepFamily (β := β) h η stepFamily x) η r 0 (MatrixExpBound.topScaleIndex η) =
      (∑ l, (levelFraction β r l : ℝ)) * ∑ α, WeightSystem.wt (stepFamily α) η r 0 (MatrixExpBound.topScaleIndex η) := by
  unfold WeightSystem.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [liftedStepFamily]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, sum_liftedProfile_eq hN, ← Finset.sum_mul, mul_assoc]

theorem wide_stepFamily_pointwise_bound (hN : ParameterSet h η β r k₀)
    (hc : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e) (x : GridParameters Φ β r) (j : ℕ) (k : ℤ) :
    liftedStepFamily (β := β) h η stepFamily x j k - (segmentOffset β r).toNNReal = shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ segmentOffset β r := le_trans (by norm_num) (oddTheta_bounds hN).1
  have e := (liftedProfile_sub_offset_eq hN (ω := stepFamily x.1) (i := x.1.2)
    (fun j k => (hc.depthBound x.1 j k).trans (ScaledProfileEstimates.roundingExcess_le_one r η k₀ x.1.2 j k))
    (fun j k hk => hc.joinBound x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [WideProfileBounds.toNNReal_sub_of_nonneg hθ] at e
  exact e

theorem wide_upper_sub_theta_eq_unit_profile (hN : ParameterSet h η β r k₀) (x : GridParameters Φ β r) (j : ℕ) (k : ℤ) :
    excessWeightFamily (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (segmentOffset β r).toNNReal =
      shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ segmentOffset β r := le_trans (by norm_num) (oddTheta_bounds hN).1
  have e := (liftedProfile_sub_offset_eq hN (ω := DefectVanishesOn.shiftedRampWeight r x.1.2) (i := x.1.2) (fun j k => WideProfileBounds.blockVector_le_one _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [WideProfileBounds.toNNReal_sub_of_nonneg hθ] at e
  exact e

theorem sum_capped_wide_weight (hN : ParameterSet h η β r k₀)
    (hc : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : GridParameters Φ β r, WeightSystem.wt (cappedWeights (segmentOffset β r).toNNReal (liftedStepFamily (β := β) h η stepFamily) x) η r 0 (MatrixExpBound.topScaleIndex η) +
        ∑ x : GridParameters Φ β r, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x) η r 0 (MatrixExpBound.topScaleIndex η) =
      ∑ x : GridParameters Φ β r, WeightSystem.wt (liftedStepFamily (β := β) h η stepFamily x) η r 0 (MatrixExpBound.topScaleIndex η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold WeightSystem.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← wide_stepFamily_pointwise_bound hN hc x j k]
  congr 1
  have : min (liftedStepFamily (β := β) h η stepFamily x j k) (segmentOffset β r).toNNReal +
      (liftedStepFamily (β := β) h η stepFamily x j k - (segmentOffset β r).toNNReal) = liftedStepFamily (β := β) h η stepFamily x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem stepFamily_weight_eq_extended_weight (hN : ParameterSet h η β r k₀)
    (hc : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    WeightSystem.wt (stepFamily α) η r 0 (MatrixExpBound.topScaleIndex η) = WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold WeightSystem.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (MatrixExpBound.topScaleIndex η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.etaPos.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : stepFamily α j k = 0 := by
    by_contra hNonzero
    have := (block_stepFamily_withinBounds hN hc α).2.2.2 j k hNonzero
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem top_window_weight_bounds {P : WeightSystem} {m : ℕ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ WeightSystem.wt P η m 0 (MatrixExpBound.topScaleIndex η) ∧ WeightSystem.wt P η m 0 (MatrixExpBound.topScaleIndex η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact DefectVanishesOn.StageDegreeEstimates2.grid_weight_le_depth P hP hη (le_of_le_of_eq eta_le_one_div_fifty (by norm_num)) m

theorem sum_wide_coefficients_le (hN : ParameterSet h η β r k₀) : ∑ l, (levelFraction β r l : ℝ) ≤ segmentDegree β r + 1 := by
  have h1 : ∀ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (segmentDegree β r - l + r : ℕ) ≤ shiftedLevelCount β r := by
      unfold shiftedLevelCount
      omega
    have hle' : ((segmentDegree β r - l + r : ℕ) : ℝ≥0) ≤ (shiftedLevelCount β r : ℝ≥0) := by exact_mod_cast hle
    have hw : levelFraction β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (levelFraction β r l : ℝ) ≤ ∑ _l : Fin (segmentDegree β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = segmentDegree β r + 1 := by simp

theorem binary_wide_unit_profile_formula {h₀ : ℕ} (hN : ParameterSet h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (segmentDegree β r + 1))
    (lv : Fin (2 ^ h₀)) :
    binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      WeightSystem.indicatorBelow (fun k => thresholdCount η β r h₀ (l, lv) k - i) := by
  exact ThresholdCounting.threshold_unit_family_eq hN φ i l lv

end ZetaTheory.SieveParams.Sieve
